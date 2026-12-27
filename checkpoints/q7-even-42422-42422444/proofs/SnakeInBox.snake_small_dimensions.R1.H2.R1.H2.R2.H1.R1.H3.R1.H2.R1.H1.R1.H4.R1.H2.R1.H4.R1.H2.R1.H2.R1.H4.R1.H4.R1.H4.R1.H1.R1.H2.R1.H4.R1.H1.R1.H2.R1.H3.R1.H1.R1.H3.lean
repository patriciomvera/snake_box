import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s42121 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408169) (lf 8191210135125922136086) (lf 155653)) (node (lf 15100813469) (lf 123154631311456) (lf 15100813469) (lf 15100813469)) (node (lf 15503909063) (lf 954865381624414266) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397715736690848) (lf 1130514568285077542) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1400971) (lf 3440993) (lf 8560081971703559094304) (lf 1400971)) (node (lf 860169) (lf 136353133297740) (lf 860169) (lf 860169)) (node (lf 130306155323589) (lf 116555346821204) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803303) (lf 1130534363252768862) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10134659219) (lf 116558434230356) (lf 7969930279830390702118) (lf 10134659219)) (node (lf 16040452267) (lf 954848888949997596) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 136354877751398) (lf 5839151123) (lf 5839151123)) (node (lf 132507191877809) (lf 7453250292487068925960) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 16644472843) (lf 8560289168072744091736) (lf 50031738724379)) (node (lf 516143) (lf 1117018063456993324) (lf 516143) (lf 516143)) (node (lf 136903762026649) (lf 1130514567077117972) (lf 136903762026649) (lf 136903762026649)) (node (lf 2007277) (lf 8560081960708442816524) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1204363) (lf 3473723) (lf 8560262110191096102934) (lf 1204363)) (node (lf 12013854883) (lf 136354877718539) (lf 12013854883) (lf 12013854883)) (node (lf 14564237449) (lf 8412724206189379584058) (lf 14564237449) (lf 14564237449)) (node (lf 57731139018789) (lf 1130517867088445482) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3441003) (lf 8191102056431446442020) (lf 7527046280383705464964)) (node (lf 837764100167843978) (lf 126454038577242) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 136353669791828) (lf 5302214727) (lf 5302214727)) (node (lf 13355929156955920744490) (lf 7453151213295266594824) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 99516339626131) (lf 16644243463) (lf 7969903260431649685546) (lf 99516339626131)) (node (lf 483379) (lf 1117015863359963164) (lf 483379) (lf 483379)) (node (lf 9003002018649834406084) (lf 1130485978969063432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811059) (lf 8560181037701221892104) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 136351924568075) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033746499) (lf 963882482523619404) (lf 5033746499) (lf 5033746499)) (node (lf 6241869909) (lf 1130525562327777302) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 7010456383720266088468) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 7674593216869081333786) (lf 4630814725)) (node (lf 1026919682161262724) (lf 963864888458526764) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979639883) (lf 8486457149184428113996) (lf 58829979639883) (lf 58829979639883)) (node (lf 61029942616135) (lf 1130512370872401982) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 3449251) (lf 8781695104366632828964) (lf 1433735)) (node (lf 90673421238057828838834188) (lf 16644243562) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 1080981565830152278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 5903651732698609958920) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230218758660702340) (lf 94567328858156) (lf 8191327243009885143088) (lf 7822230218758660702340)) (node (lf 516119) (lf 98967590092844) (lf 516119) (lf 516119)) (node (lf 122609976631495) (lf 1130525561388253192) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 88521223348365) (lf 136353670029396) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021443) (lf 1026938374865059926) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826911) (lf 1130517866014703642) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8191264177221939052564) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122439) (lf 3490135) (lf 8560199061995336056858) (lf 1122439)) (node (lf 7046750245) (lf 918836588766134330) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162635) (lf 1035940071595622476) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407143297191) (lf 1103496271471706186) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3539327) (lf 7969849215037097885734) (lf 10805715085)) (node (lf 3288719403) (lf 98966516351004) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 1026943867457142880) (lf 15101206733) (lf 15101206733)) (node (lf 131957436235982) (lf 8560027915313891016712) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 119307817394327) (lf 117659824472075) (lf 8781587036667273412678) (lf 119307817394327)) (node (lf 11584825526706189451290) (lf 8265096202707324796972) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 189122443157588) (lf 1130507969470382092) (lf 189122443157588) (lf 189122443157588)) (node (lf 9445854497302812360920) (lf 7010483400919983849484) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228112407) (lf 136353803845643) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 1035953270701211748) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018337) (lf 1130496975964553252) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 7453232285785140805654) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 7674728322658879438870) (lf 548883)) (node (lf 15100813457) (lf 136354475016203) (lf 15100813457) (lf 15100813457)) (node (lf 15637995717) (lf 8855392020763685584954) (lf 15637995717) (lf 15637995717)) (node (lf 7181475939) (lf 1130525563401519142) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 3391845) (lf 7453376406470775062560) (lf 42334217805837)) (node (lf 58826892337187) (lf 1035944472729141332) (lf 58826892337187) (lf 58826892337187)) (node (lf 121509793800333) (lf 8486511196778003169364) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145189) (lf 5682227753418909384712) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403111059) (lf 10201653338) (lf 8191327237512327004198) (lf 10403111059)) (node (lf 1450033) (lf 1117009266290098204) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 137998105485324) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314385) (lf 7453277314084833198088) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85232590957989897477251082) (lf 963872584167505978) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819243169) (lf 136350985437228) (lf 12819243169) (lf 12819243169)) (node (lf 16711884953) (lf 1130491477466808342) (lf 16711884953) (lf 16711884953)) (node (lf 7449862207) (lf 8560172032700990390284) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8781695096670051434518) (lf 1597587)) (node (lf 1351717) (lf 16643866635) (lf 1351717) (lf 1351717)) (node (lf 15638077577) (lf 8486529196882861523002) (lf 15638077577) (lf 15638077577)) (node (lf 107598678076771388835266596) (lf 1130534359763107882) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385041) (lf 3285391) (lf 8560054952304818077732) (lf 385041)) (node (lf 33538393350187) (lf 1026943870544150624) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731143) (lf 117654858448982) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 5903633718300100444168) (lf 7315742821) (lf 7315742821))) (node (node (lf 99516339658901) (lf 98966516588572) (lf 8781650071668893925418) (lf 99516339658901)) (node (lf 12148170899) (lf 8855473069064303984668) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 747672312786239496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056437) (lf 8560199052099731406856) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 1035940071326973963) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 1035940076561678412) (lf 13356277955) (lf 13356277955)) (node (lf 6510321741) (lf 1130534358420930582) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 7010483405318030360596) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 7453250302382673575962) (lf 13221568645)) (node (lf 385063) (lf 136350985814060) (lf 385063) (lf 385063)) (node (lf 99740291233317385855918090) (lf 8265105227498765598796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61029808136231) (lf 1130525565012131902) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187857) (lf 3391869) (lf 7674611237864660615206) (lf 1187857)) (node (lf 95119232770189) (lf 7895981168451274506268) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 123152416637018) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 7969687068957837836296) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 94567328989228) (lf 7453367415764194721854) (lf 5838659603)) (node (lf 3422871575) (lf 7896044227642150830124) (lf 3422871575) (lf 3422871575)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 7453160222693544607756) (lf 958565) (lf 958565))) (node (node (lf 720662262378037388) (lf 117657073041494) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 136353804615766) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6510338135) (lf 1130494776672829472) (lf 6510338135) (lf 6510338135)) (node (lf 3326221) (lf 7674539171474529533974) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3342681) (lf 8781650062872800903194) (lf 1122313)) (node (lf 319497) (lf 1008908581313708090) (lf 319497) (lf 319497)) (node (lf 44535388872717) (lf 136353132920908) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 1130525565817438282) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456905) (lf 94568201674796) (lf 7453367402570055188518) (lf 11879456905)) (node (lf 3154468903) (lf 7896044218846057807900) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 8855473106447699329120) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080995317645164718) (lf 7010510420318724866056) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 119307280490633) (lf 123157382692875) (lf 8781695123058330501190) (lf 119307280490633)) (node (lf 105015911211163) (lf 1117009267363840044) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764505) (lf 999876090942701580) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153058410180968664) (lf 7453223273088327909388) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 53328528793629) (lf 126452897726554) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311429) (lf 126455917658214) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517664) (lf 1130512369127571492) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162395) (lf 8781397859094644441110) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 8560181045397803286550) (lf 1138821)) (node (lf 2886000675) (lf 1080989264223535204) (lf 2886000675) (lf 2886000675)) (node (lf 14027382921) (lf 8412679170193105797178) (lf 14027382921) (lf 14027382921)) (node (lf 6913024035) (lf 1071947978631921702) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000834017453136398098442) (lf 3539301) (lf 8191264183819008819232) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 117657945456726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 8486529211176512684116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030211084331) (lf 7969624018563054534664) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14161240211) (lf 123155503997024) (lf 8781695105466144456742) (lf 14161240211)) (node (lf 132503030849709) (lf 8855401011470265925660) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 138000521404464) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 8781442887394336833544) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 102265051635850) (lf 1026922978950807610) (lf 102265051635850) (lf 102265051635850)) (node (lf 12752126112) (lf 963872586918969402) (lf 12752126112) (lf 12752126112)) (node (lf 50033349713947) (lf 1130496975025029142) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014103650366) (lf 8560199054298754662412) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 7231844337501482516506) (lf 1409359877)) (node (lf 125906229436579) (lf 136355549110384) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044949476048404616) (lf 1117019163908161594) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 128108474179749) (lf 1130514568956166192) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647215) (lf 3457393) (lf 8781442902787499622436) (lf 647215)) (node (lf 33538124898317) (lf 136354475475040) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966989007) (lf 1117015867252277334) (lf 14966989007) (lf 14966989007)) (node (lf 7584194637) (lf 7231799291609604079624) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136316053) (lf 1035913683047514123) (lf 7969885249331675054128) (lf 117110136316053)) (node (lf 99517816152213) (lf 837768498280611884) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1130507969201946632) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 8191327221019652587528) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663780156267462668) (lf 136353133158476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624729795) (lf 1008922876843917396) (lf 13624729795) (lf 13624729795)) (node (lf 6241755165) (lf 765696606900404250) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 6494001592850987663380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 7453340374375221149722) (lf 11074183301)) (node (lf 95668720124038) (lf 117659825012822) (lf 95668720124038) (lf 95668720124038)) (node (lf 927853687049044106) (lf 112157300310092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13208364209916567142438) (lf 1130525565414785092) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 5435957261) (lf 3506557) (lf 7453277330577507614758) (lf 5435957261)) (node (lf 130304007577741) (lf 837768497206870044) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 136354743484506) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897071) (lf 6125039683181291503624) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83573018345606) (lf 136350985707564) (lf 8781695118660283990078) (lf 83573018345606)) (node (lf 34638710399003) (lf 918828888023990316) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 1130491476795719692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007253) (lf 6051225687487578062860) (lf 2007253) (lf 2007253))) (node (node (lf 990879889489035404) (lf 1035945571099918422) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543875) (lf 12080463962) (lf 15369543875) (lf 15369543875)) (node (lf 123710025162959) (lf 1130512368859136032) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260687) (lf 7453205264187376533526) (lf 3260687) (lf 3260687)))) (node (node (node (lf 684626317392527492) (lf 3473755) (lf 8560027928508030550048) (lf 684626317392527492)) (node (lf 3288637449) (lf 1080966175351767098) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939107644646129676) (lf 8412679184486756958292) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243941) (lf 999913474338046032) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 102264782405639) (lf 7453376409769309945894) (lf 14027202705)) (node (lf 7449468967) (lf 8855274910680699322396) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 1117024664016519264) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913457) (lf 7674593206973476683784) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972865490711134356) (lf 126455917625355) (lf 8560262138778398425162) (lf 972865490711134356)) (node (lf 1126002723126591642) (lf 1008900880974168108) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885015) (lf 1130485979774369812) (lf 16711885015) (lf 16711885015)) (node (lf 761917) (lf 7969741114352389636108) (lf 761917) (lf 761917))) (node (node (lf 1297089471455674396) (lf 131950724382810) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12027664488512300269574) (lf 16644472938) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025212065) (lf 1130534359360454692) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293467) (lf 7010555464011580047382) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 8560199059796312801302) (lf 1138823)) (node (lf 11476967587) (lf 126453166194790) (lf 11476967587) (lf 11476967587)) (node (lf 14564335813) (lf 1035930175722438714) (lf 14564335813) (lf 14564335813)) (node (lf 15504007363) (lf 1130511270018580522) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479093893) (lf 3457383) (lf 7010510435711887654948) (lf 112710479093893)) (node (lf 102816082665643) (lf 1080981568514555990) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 1035944469642133588) (lf 5436465227) (lf 5436465227)) (node (lf 58830516477995) (lf 5682263782215928414216) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10182981046450943836164) (lf 126454038577163) (lf 8781505956480817807402) (lf 10182981046450943836164)) (node (lf 132503030833297) (lf 85769021243420) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726246480931749908) (lf 138002668888144) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818463007429755056) (lf 7453367386077380771848) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 18143888236565) (lf 102263641948218) (lf 18143888236565) (lf 18143888236565)) (node (lf 17181311136) (lf 1035930180957028410) (lf 17181311136) (lf 17181311136)) (node (lf 12765561280206010400794) (lf 1130512368188047382) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105593) (lf 5903633724897170210836) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 6272640667264605274138) (lf 2483134469)) (node (lf 125906229436549) (lf 1080949682677350428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 7896161338824648720460) (lf 1663051) (lf 1663051)) (node (lf 9003056068993060733092) (lf 1130531061630828592) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1433745) (lf 3391859) (lf 7674755351953225105444) (lf 1433745)) (node (lf 33538124849165) (lf 126454038610022) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714443) (lf 1117018066275565654) (lf 16040714443) (lf 16040714443)) (node (lf 7315497005) (lf 7969669054559328321544) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283269) (lf 136349911965724) (lf 7969903263730184568880) (lf 117110136283269)) (node (lf 134152566636692) (lf 98967589961772) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110881991) (lf 1103492968507588616) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 5534689831825006821388) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682651) (lf 1008922873824018516) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235375299) (lf 1080980470881976404) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 1130511268944838682) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 8191120062033862934548) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3473749) (lf 7969885237237047148570) (lf 73735)) (node (lf 1035923583015338118) (lf 126455918035046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263322349706) (lf 8486529206778466173004) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407277777095) (lf 999907976779907142) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604689) (lf 3408255) (lf 8560081975002093977638) (lf 3288604689)) (node (lf 1062946280693907596) (lf 98966516219932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573325) (lf 131948912394330) (lf 123709085573325) (lf 123709085573325)) (node (lf 61030076833839) (lf 6125057697579801018376) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520954929301) (lf 112162266251275) (lf 8781560015069509140550) (lf 88520954929301)) (node (lf 32439015923739) (lf 8855355984270085161004) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348821) (lf 1130494775330652172) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 7231817308207136849932) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612447) (lf 117657073172566) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 1035951071677956192) (lf 14295867589) (lf 14295867589)) (node (lf 123160269340878) (lf 999887086058979360) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195157) (lf 7453223278585886048278) (lf 3195157) (lf 3195157)))) (node (node (node (lf 352267) (lf 3318163) (lf 8560036935707285307424) (lf 352267)) (node (lf 7046733833) (lf 1008918476918358092) (lf 7046733833) (lf 7046733833)) (node (lf 114912724082829) (lf 1117010369559838804) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551800420) (lf 1130534362313244752) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1812127763) (lf 112160387686476) (lf 7969903258232626429990) (lf 1812127763)) (node (lf 12819243183) (lf 8412634117704157593628) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1080989262411546724) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 8781397851398063046664) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 131953475846155) (lf 8191327260602071187536) (lf 1269787)) (node (lf 4094009373) (lf 1008900881645305900) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930389) (lf 1130496974890811412) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 7453250294686092181516) (lf 2056413) (lf 2056413))) (node (node (lf 10805813401) (lf 1026943869671735392) (lf 10805813401) (lf 10805813401)) (node (lf 14430036163) (lf 8412634134196832010298) (lf 14430036163) (lf 14430036163)) (node (lf 9445746397716005191888) (lf 1130507971215212582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211553) (lf 8781442895090918227990) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 8560145016600784257046) (lf 286725)) (node (lf 10805780625) (lf 1080987064931844192) (lf 10805780625) (lf 10805780625)) (node (lf 127008023044291) (lf 8265096210403906191418) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746396616225063072) (lf 1130517866820010022) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1663115) (lf 3490145) (lf 7453340377673756033056) (lf 1663115)) (node (lf 10920940892388130586632) (lf 116558433828948) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 114912724033677) (lf 1080980466318393428) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145191) (lf 1130534363923857512) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403094675) (lf 117657945825366) (lf 8191291208715307974694) (lf 10403094675)) (node (lf 12819226791) (lf 8265096193911231774748) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1117024664419172454) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856721) (lf 8191120055436793167880) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50031738740763) (lf 16644472971) (lf 8781650096957661364312) (lf 50031738740763)) (node (lf 516127) (lf 8855473077860397006892) (lf 516127) (lf 516127)) (node (lf 16711950553) (lf 999880488989212692) (lf 16711950553) (lf 16711950553)) (node (lf 2007261) (lf 7453340366678639755276) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1335435) (lf 3506491) (lf 8781623039076013375510) (lf 1335435)) (node (lf 15235080355) (lf 136354878021734) (lf 15235080355) (lf 15235080355)) (node (lf 15637979273) (lf 8486511182484352008250) (lf 15637979273) (lf 15637979273)) (node (lf 107598678076773038304280644) (lf 1130522265135022122) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7527046286980976582794) (lf 3457387) (lf 8560036937906308562980) (lf 7527046286980976582794)) (node (lf 837765199679471754) (lf 10201415770) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 1117024663211212884) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164155175485482) (lf 7969660047360073564168) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117108525670547) (lf 16644243591) (lf 8191264189316566958122) (lf 117108525670547)) (node (lf 417827) (lf 8486529180390187106332) (lf 417827) (lf 417827)) (node (lf 9003002018649834406036) (lf 1130488177992351752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 679987) (lf 8781541966586139164680) (lf 679987) (lf 679987))) (node (node (lf 33537051025421) (lf 136351925231674) (lf 33537051025421) (lf 33537051025421)) (node (lf 5570617411) (lf 112162266366028) (lf 5570617411) (lf 5570617411)) (node (lf 6241869901) (lf 1044917584774627350) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 7453178241490100633620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 8191102050933888303130) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1008900884732313644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 954875278302806092) (lf 58829979607107) (lf 58829979607107)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 3187075) (lf 6494019617145101828134) (lf 1695879)) (node (lf 90673421238059478307602444) (lf 136355549216880) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 136353804009558) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 7010456377123196321800) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957683957892) (lf 1008900883859898412) (lf 8560262124484747264048) (lf 7822230220957683957892)) (node (lf 319511) (lf 1080962878159061036) (lf 319511) (lf 319511)) (node (lf 122609976631447) (lf 1044909888193232904) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 5682272791614206427148) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682645) (lf 136353669611531) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 1035945574119817302) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 1130525562596212762) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 8781695095570539806740) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3178841) (lf 8191291202118238208026) (lf 1237127)) (node (lf 401447) (lf 954865385785163834) (lf 401447) (lf 401447)) (node (lf 44535388921869) (lf 8855473095452583051340) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394310) (lf 1130517869235929162) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456909) (lf 10201653259) (lf 8191210143922015158310) (lf 11879456909)) (node (lf 3288719399) (lf 1080962877085319196) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 8855464099248444571744) (lf 16174948557) (lf 16174948557)) (node (lf 131957436235950) (lf 8781388844198808289288) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 119307280507017) (lf 12080701530) (lf 8781623065464292442182) (lf 119307280507017)) (node (lf 11584834533905444192282) (lf 8412670155297269645356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509781) (lf 1130512367516958732) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153058410315284712) (lf 7231844329804901122060) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6375596055) (lf 136353804279894) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 125356406030436) (lf 15369543813) (lf 15369543813)) (node (lf 53332689952801) (lf 792723702222815268) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 7969741119849947774998) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 8781532967083465801750) (lf 548899)) (node (lf 1008894837687255184) (lf 136354475368544) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13356277897) (lf 1117009268303364154) (lf 13356277897) (lf 13356277897)) (node (lf 6778806307) (lf 1044926380867649574) (lf 6778806307) (lf 6778806307))) (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 8560181050895361425440) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 116558433960020) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 1008922871877861460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712016101) (lf 5903588682303826657288) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013723795) (lf 10201284619) (lf 8560262118987189125158) (lf 12013723795)) (node (lf 7583703085) (lf 963856088204754972) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 137999045009434) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 7969786148149640167432) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85232590957989897410068490) (lf 102263641817146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248542897) (lf 1117024660526858284) (lf 17248542897) (lf 17248542897)) (node (lf 9150593986187843240088) (lf 1130493676490096662) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 25636487262) (lf 7453376395475658784780) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 1597603) (lf 3178821) (lf 6051252716781923729434) (lf 1597603)) (node (lf 6778363941) (lf 16644137066) (lf 6778363941) (lf 6778363941)) (node (lf 15638143113) (lf 1117018064396517434) (lf 15638143113) (lf 15638143113)) (node (lf 107598678076773038304034852) (lf 1130507971886301232) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 647185) (lf 3375473) (lf 7453277329477995986980) (lf 647185)) (node (lf 26941055131661) (lf 1035951069798908000) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 136353803878486) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 6124994647185017716744) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108525703317) (lf 98966516621340) (lf 7453340386469849055280) (lf 117108525703317)) (node (lf 12550824099) (lf 1117019161894895644) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8781559980984648679432) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 1035940073810214988) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 112162266497100) (lf 13624713411) (lf 13624713411)) (node (lf 6510321693) (lf 1130491477735243802) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 7453205263087864905748) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 8191120065332397817882) (lf 10000375941)) (node (lf 843815) (lf 102266662223930) (lf 843815) (lf 843815)) (node (lf 99740291233317385788735498) (lf 1117010369022967884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208364209916567371846) (lf 1130531062570352702) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 1140957193) (lf 3416479) (lf 8560054953404329705510) (lf 1140957193)) (node (lf 130303739125925) (lf 8264916049926136627228) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 1080987063388209242) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856929895) (lf 8191047997842755108872) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5838725143) (lf 1080958477897957420) (lf 7674755366246876266558) (lf 5838725143)) (node (lf 4228177943) (lf 8264979109117012951084) (lf 4228177943) (lf 4228177943)) (node (lf 9076798002144061571270) (lf 1130484879725854732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958549) (lf 7674521151578461880332) (lf 958549) (lf 958549))) (node (node (lf 990879889489084564) (lf 1008923973335646294) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 123157382692954) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338127) (lf 1130496975696117792) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 7969687076654419230742) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188959098322862084) (lf 3359067) (lf 6125057710773940551712) (lf 1188959098322862084)) (node (lf 860199) (lf 1026922979823222842) (lf 860199) (lf 860199)) (node (lf 51132727140365) (lf 1117024662674341964) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266164902) (lf 1103509465611436106) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940553) (lf 12080840711) (lf 7674728331454972461094) (lf 14026940553)) (node (lf 4228243499) (lf 8264979100320919928860) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 1117019166458298464) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407076245678) (lf 7231871349203642138632) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 119307817394313) (lf 125356406268004) (lf 8191291228506517274698) (lf 119307817394313)) (node (lf 1126004372998078634) (lf 8412679162496524402732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272279) (lf 1130525561656688652) (lf 15101272279) (lf 15101272279)) (node (lf 2056379) (lf 8560027917512914272268) (lf 2056379) (lf 2056379))) (node (node (lf 53328528777233) (lf 126450683035659) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 1080990366486626406) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600452128) (lf 1130514568150859812) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195163) (lf 7010528442413815775254) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 8781541974282720559126) (lf 1204357)) (node (lf 3422904355) (lf 136354743484427) (lf 3422904355) (lf 3422904355)) (node (lf 15638143175) (lf 8486466146488078221370) (lf 15638143175) (lf 15638143175)) (node (lf 15504023779) (lf 1130534359494672422) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 3359079) (lf 8560199065293870940192) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 1008923974476496982) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854107422429315212) (lf 1026937270387376212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 59930564976683) (lf 8190984947447971807240) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7748434236364146507923) (lf 125354527219812) (lf 7453277332776530870314) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 1117010365801742364) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 138001460928574) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 7453340364479616499720) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 837755303000948874) (lf 1035930175722176523) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 17181425840) (lf 102266661716026) (lf 17181425840) (lf 17181425840)) (node (lf 12765570287955625001034) (lf 1130500273559961622) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 210014103650366) (lf 8191291194421656813580) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 7453205266386399789082) (lf 2483101701)) (node (lf 99517413499013) (lf 98966516727836) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874094915720) (lf 1080966172667363386) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 130307497435301) (lf 1130517867491098672) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044590002182) (lf 3482023) (lf 7453340379872779288612) (lf 81605370723245044590002182)) (node (lf 59926403964941) (lf 1035953268822163556) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040730831) (lf 8486529212276024311894) (lf 16040730831) (lf 16040730831)) (node (lf 7584194605) (lf 7305586267904576503816) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516339626117) (lf 85771235967004) (lf 8191246178216592326704) (lf 99516339626117)) (node (lf 134152566751396) (lf 918833291573428268) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232641372183) (lf 1130511267736879112) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 8560289124092278980616) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736230924) (lf 136353132675083) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161600707) (lf 1026937275353432148) (lf 14161600707) (lf 14161600707)) (node (lf 15101305045) (lf 1130496975293464602) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 7453232284685629177876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 8191210137324945391642) (lf 13221666949)) (node (lf 1035923583015338118) (lf 12080840794) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 136353132789836) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608643271) (lf 1130534361507938372) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731785) (lf 3539325) (lf 7674638259462424887334) (lf 2214731785)) (node (lf 130303739076749) (lf 918833290499686428) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771728) (lf 126450951569498) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 7453205256490795139080) (lf 7584211023) (lf 7584211023))) (node (node (lf 963853893275631750) (lf 102266662084666) (lf 8191264203610218119236) (lf 963853893275631750)) (node (lf 33539064487963) (lf 8265060173910305767468) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061472918) (lf 738667312554737676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 6125012663782550487052) (lf 2007221) (lf 2007221))) (node (node (lf 2214846491) (lf 1035945568885194763) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 131953475846234) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269340878) (lf 1103492970118201376) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293455) (lf 8560009908611962896406) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138699) (lf 3490139) (lf 6494001599448057430048) (lf 1138699)) (node (lf 7046832165) (lf 136351925338170) (lf 7046832165) (lf 7046832165)) (node (lf 100344827939109294114897932) (lf 8486466160781729382484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274597) (lf 1130525566220091472) (lf 7047274597) (lf 7047274597))) (node (node (lf 1204243) (lf 102264783036474) (lf 8191246172719034187814) (lf 1204243)) (node (lf 7449600047) (lf 1116994972638724124) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 1035953265735155812) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 7969741112153366380552) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972861642219094152) (lf 12080701546) (lf 8560289160376162697290) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 1035922479141044268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384921) (lf 1130488178797658132) (lf 14564384921) (lf 14564384921)) (node (lf 1711431637323710524) (lf 8191102043237306908684) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10625756950164884652048) (lf 16644104282) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106338197510) (lf 136355549446256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025179345) (lf 1130496976098770982) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 7453277321781414592534) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 8191291199919214952470) (lf 1204359)) (node (lf 12013838499) (lf 1080990361923141643) (lf 12013838499) (lf 12013838499)) (node (lf 15638077637) (lf 102261695660090) (lf 15638077637) (lf 15638077637)) (node (lf 15504007331) (lf 1130512369530224682) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 3211625) (lf 7453232293481722200100) (lf 112711552966797)) (node (lf 102815948431523) (lf 136353804386390) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 8855473099850629562452) (lf 5436465223) (lf 5436465223)) (node (lf 13355938164705535475786) (lf 5903624711100845686792) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 86321931657363) (lf 126454038880358) (lf 7453367404769078444074) (lf 86321931657363)) (node (lf 16174686353) (lf 136349911564316) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 138003608412254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958563) (lf 7453376393276635529224) (lf 958563) (lf 958563))) (node (node (lf 18143888236557) (lf 102263910383674) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 102266661847098) (lf 1597507) (lf 1597507)) (node (lf 12765570287405265141786) (lf 1103492969447112726) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248952545) (lf 7453160227091591118868) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 6494001596149522546714) (lf 4630618117)) (node (lf 810742502000967812) (lf 136349912072220) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033081294923) (lf 954875277229064268) (lf 50033081294923) (lf 50033081294923)) (node (lf 9003074083391570215076) (lf 1071953476190060592) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 3424627) (lf 8191264186018032074788) (lf 1695889)) (node (lf 90673421238059478307651620) (lf 1080990364607578214) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972615) (lf 1035945569153761366) (lf 14966972615) (lf 14966972615)) (node (lf 16175177957) (lf 8191029983444245594120) (lf 16175177957) (lf 16175177957))) (node (node (lf 6641530511650192507012) (lf 98967589584907) (lf 8560199074089963962416) (lf 6641530511650192507012)) (node (lf 516147) (lf 1008905284121002028) (lf 516147) (lf 516147)) (node (lf 122610110881943) (lf 1130514566271811592) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403))) (node (node (lf 86322065875085) (lf 1035944471588290644) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 136353670398036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832803997) (lf 1130512368456482842) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 8560081965106489327636) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3490133) (lf 7674755346455666966554) (lf 188423)) (node (lf 3288653861) (lf 12080840810) (lf 3288653861) (lf 3288653861)) (node (lf 1679437) (lf 1026932872340865100) (lf 1679437) (lf 1679437)) (node (lf 131407277777063) (lf 1130525565549002822) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088337) (lf 3441023) (lf 8781442903887011250214) (lf 5436088337)) (node (lf 1062944631225090188) (lf 1008905283047260188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595533) (lf 16643866714) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449960527) (lf 6493992579054663139336) (lf 7449960527) (lf 7449960527))) (node (node (lf 84122774184073) (lf 116560313245780) (lf 7969930297422576746566) (lf 84122774184073)) (node (lf 11584834534455804051498) (lf 1117004869317263404) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1549291054346977364) (lf 1130496974353940492) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136356019618006) (lf 7453178237092054122508) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 2080595991) (lf 1080981567373705302) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 123157382774880) (lf 15369609413) (lf 15369609413)) (node (lf 14967029966) (lf 1130525562998865952) (lf 14967029966) (lf 14967029966)) (node (lf 3227925) (lf 8560027923010472411158) (lf 3227925) (lf 3227925)))) (node (node (node (lf 614411) (lf 3342687) (lf 8781397864592202580000) (lf 614411)) (node (lf 401417) (lf 1026932875427872844) (lf 401417) (lf 401417)) (node (lf 121509793849541) (lf 1008922871206723668) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404901) (lf 1130534362850115672) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5570224147) (lf 112160387719244) (lf 8191264187117543702566) (lf 5570224147)) (node (lf 16040468655) (lf 8486421093999130017820) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 136354743533668) (lf 6107603027) (lf 6107603027)) (node (lf 13577312604388730732592) (lf 6494019600652427411464) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 32437673631771) (lf 131953476067440) (lf 8560289163674697580624) (lf 32437673631771)) (node (lf 1564735) (lf 1117015864433705004) (lf 1564735) (lf 1564735)) (node (lf 123709622493337) (lf 1130500273425743892) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105589) (lf 8191120057635816423436) (lf 2105589) (lf 2105589))) (node (node (lf 123705863938201) (lf 1035951068658057312) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503777987) (lf 8486421110491804434490) (lf 15503777987) (lf 15503777987)) (node (lf 8302034753247350751392) (lf 1130511269750145062) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244321) (lf 7453340372176197894166) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 8781505945485701529622) (lf 548869)) (node (lf 123705863905425) (lf 1080987065200279648) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486466157489704943750) (lf 8412670162993851039802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 1130522264866586662) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3514795) (lf 8560145022098342395936) (lf 1155085)) (node (lf 1400875) (lf 1008922874964869204) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 136353669660756) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016103) (lf 5460866824533992112136) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013707411) (lf 117657945423883) (lf 8560226090190170095654) (lf 12013707411)) (node (lf 16040452263) (lf 8412670146501176623132) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 136355548889194) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 8560054936911655288840) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85231410240267290920763402) (lf 918836587893719098) (lf 8781695132953935151192) (lf 85231410240267290920763402)) (node (lf 12819325103) (lf 1117019162968637484) (lf 12819325103) (lf 12819325103)) (node (lf 15101272217) (lf 1130534358286712852) (lf 15101272217) (lf 15101272217)) (node (lf 1941725) (lf 8560145011103226118156) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1597579) (lf 3522875) (lf 8560289131788860375062) (lf 1597579)) (node (lf 12013887651) (lf 131950724382826) (lf 12013887651) (lf 12013887651)) (node (lf 15638143185) (lf 8855446063959214129210) (lf 15638143185) (lf 15638143185)) (node (lf 107598678076773038304280612) (lf 1130525563669954602) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7527046286980775231620) (lf 3506539) (lf 8781397866791225835556) (lf 7527046286980775231620)) (node (lf 1417261) (lf 131951596798042) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1026938369496268886) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 8559955857719852957704) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 16644243467) (lf 8560199070791429079082) (lf 117110136283283)) (node (lf 12550840499) (lf 1117018062383251484) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 1130491476527284232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1666395640378834994) (lf 7674755336560062316552) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 51129237069837) (lf 112159514902604) (lf 51129237069837) (lf 51129237069837)) (node (lf 5570650179) (lf 1008918478797406284) (lf 5570650179) (lf 5570650179)) (node (lf 6241869853) (lf 1103509462121775126) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 6051252713483388846100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 8560036932408750424090) (lf 10000343173)) (node (lf 1026919682631049348) (lf 1026915283241828396) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99739700883462732043010058) (lf 1117009269511323724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273252903) (lf 1130517868430622782) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3219847) (lf 7010528451209908797478) (lf 1695919)) (node (lf 97318390292645) (lf 810742501396021276) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 1117024663345430614) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 7305604282303086018568) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957885309060) (lf 1035922479140667403) (lf 8560289146082511536176) (lf 7822230220957885309060)) (node (lf 4228276263) (lf 136351522848812) (lf 4228276263) (lf 4228276263)) (node (lf 122609976533143) (lf 1103509461182251016) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 6124994649384040972300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682637) (lf 136353670062164) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505150469) (lf 117659824635990) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332690034767) (lf 1130531060154433562) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 7010456384819777716246) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3227993) (lf 8191327230915257237530) (lf 1368199)) (node (lf 3288653833) (lf 963872585039921210) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 1117019165116121164) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394278) (lf 999910175803162698) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940557) (lf 126452897726475) (lf 8560145025396877279270) (lf 14026940557)) (node (lf 4228259887) (lf 136351522717724) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 1117018066946654304) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317645164718) (lf 6272640657369000624136) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 88520954912905) (lf 12080332811) (lf 8560289158177139441734) (lf 88520954912905)) (node (lf 105015911276715) (lf 8486457131592242069548) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384981) (lf 1130514566540247052) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315284696) (lf 7453205258689818394636) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6375858207) (lf 123154631229530) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1080989266974998628) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287299617) (lf 1130500274499485732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 8191102048734865047574) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 7453376400973216923670) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 963872580879171642) (lf 14564335815) (lf 14564335815)) (node (lf 7181492323) (lf 1103509463195516966) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 3457381) (lf 7674755349754201849888) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 1080980469002928212) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 8855446078252865290324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712081641) (lf 6124949611188743929864) (lf 16712081641) (lf 16712081641))) (node (node (lf 14161207443) (lf 123155503964256) (lf 8560289140584953397286) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 8412679153700431380508) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 137999716098084) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 8191147077034557440008) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 102814874558611) (lf 102263910252602) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248542881) (lf 918836590645182522) (lf 17248542881) (lf 17248542881)) (node (lf 51133398212635) (lf 1103473178237517846) (lf 51133398212635) (lf 51133398212635)) (node (lf 25636487230) (lf 7674755338759085572108) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 6125039693076896153626) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 136355549077616) (lf 99517413499043) (lf 99517413499043)) (node (lf 1044953874766020804) (lf 1035930175990972474) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 128108474425509) (lf 1130511270421233712) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 253963) (lf 3408241) (lf 8191147092427720228900) (lf 253963)) (node (lf 33538124898341) (lf 123155503726688) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448523) (lf 8412724221582542372950) (lf 14027448523) (lf 14027448523)) (node (lf 7315742765) (lf 6493929528659879837704) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516071190661) (lf 837755301926486044) (lf 8560145030894435418160) (lf 99516071190661)) (node (lf 12550824083) (lf 136349911695388) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1130496974085505032) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 8191291192222633558024) (lf 2007251) (lf 2007251))) (node (node (lf 85837127537679366701088780) (lf 112159515033676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14161584323) (lf 136353133527116) (lf 14161584323) (lf 14161584323)) (node (lf 6241820749) (lf 1130493676758532122) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 7453277323980437848090) (lf 11074117765)) (node (lf 6912598055) (lf 112162266873932) (lf 6912598055) (lf 6912598055)) (node (lf 113813212455107) (lf 1008918473160212556) (lf 113813212455107) (lf 113813212455107)) (node (lf 13208364209916567371814) (lf 1130534361105285182) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 2214731789) (lf 3441021) (lf 7010555472807673069606) (lf 2214731789)) (node (lf 97318390243469) (lf 8486276978811053899804) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 136354475016282) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584211051) (lf 8559982879317617229832) (lf 7584211051) (lf 7584211051))) (node (node (lf 10256777031044682629126) (lf 136350985674796) (lf 8560199081786545356862) (lf 10256777031044682629126)) (node (lf 1396149972701069334) (lf 8486340038001930223660) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 8191327264458147414166) (lf 1130485979237498892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040053) (lf 8191029985643268849676) (lf 2040053) (lf 2040053))) (node (node (lf 990879889489084556) (lf 1008923970718318603) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931139) (lf 125356405981274) (lf 13758931139) (lf 13758931139)) (node (lf 6376087639) (lf 1130500274231050272) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 8191048005539336503318) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10268778629) (lf 3391835) (lf 7453223284083444187168) (lf 10268778629)) (node (lf 7046750217) (lf 1035930179077980218) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939109294114947140) (lf 963886874530332756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 1130531063375659082) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 12080840839) (lf 8191237165519779430438) (lf 11879587985)) (node (lf 7449468971) (lf 8486340029205837201436) (lf 7449468971) (lf 7449468971)) (node (lf 16175079633) (lf 1080987063388291168) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 7305658325498614562824) (lf 1974385) (lf 1974385))) (node (node (lf 720660063086346376) (lf 125356405981195) (lf 8560226109981379395658) (lf 720660063086346376)) (node (lf 1126004372998078618) (lf 8486466138791496826924) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136904298930391) (lf 1044912087216488460) (lf 136904298930391) (lf 136904298930391)) (node (lf 958525) (lf 6494001588452941152268) (lf 958525) (lf 958525))) (node (node (lf 1297054836638056464) (lf 126453166162010) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8412670172895966150788) (lf 136354878357606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738332016672) (lf 1130517866685792292) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244315) (lf 7453250300183650320406) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 7674755344256643710998) (lf 1335429)) (node (lf 6644129827) (lf 136354743804004) (lf 6644129827) (lf 6644129827)) (node (lf 14564253833) (lf 8855401027962940342330) (lf 14564253833) (lf 14564253833)) (node (lf 15369789635) (lf 1130500274902138922) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479126669) (lf 3408231) (lf 8781695102167609573408) (lf 112710479126669)) (node (lf 90068884532266470469812234) (lf 1026938372986011734) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854109071898083468) (lf 8855464092651374805076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076801067) (lf 8559919828922833928200) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1220629) (lf 125354527252580) (lf 8560081977201117233194) (lf 1220629)) (node (lf 11879686289) (lf 1008892084881145884) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 138001997799494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107209818288) (lf 8560145008904202862600) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102264984453258) (lf 1035930178205564986) (lf 102264984453258) (lf 102264984453258)) (node (lf 17181425824) (lf 1008908583192756282) (lf 17181425824) (lf 17181425824)) (node (lf 12765570287955625000986) (lf 1103486372377247766) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018097) (lf 8781695091172493295628) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 7453223280784909303834) (lf 4630585349)) (node (lf 125906229502117) (lf 963856092365504540) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874766020744) (lf 136351924961338) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9003074085041039229124) (lf 999895882152001584) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187979) (lf 3506545) (lf 8560145024297365651492) (lf 1187979)) (node (lf 33538393350181) (lf 1080989265095950436) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198023) (lf 1026938369899003990) (lf 13893198023) (lf 13893198023)) (node (lf 7315693645) (lf 7453160220494521352200) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670533) (lf 136349911932956) (lf 8781541988576371720240) (lf 117108525670533)) (node (lf 134152566751380) (lf 954862088592457772) (lf 134152566751380) (lf 134152566751380)) (node (lf 12617996333166656897094) (lf 1130512367248523272) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2023635) (lf 8781650052977196253192) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 136353133191244) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 1035944474608189524) (lf 15235342531) (lf 15235342531)) (node (lf 15101305037) (lf 1130500273828397082) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 8560036929110215540756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 7453367395972985421850) (lf 13221798021)) (node (lf 126455045701766) (lf 123157383151712) (lf 126455045701766) (lf 126455045701766)) (node (lf 113263389532298) (lf 1008918473831350348) (lf 113263389532298) (lf 113263389532298)) (node (lf 128108608643239) (lf 1130514570432561222) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473609) (lf 3359103) (lf 7969786164642314584102) (lf 3288473609)) (node (lf 792728653582860428) (lf 954862087518715932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078755344) (lf 1080990361923141722) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584210991) (lf 7969714090555602108424) (lf 7584210991) (lf 7584210991))) (node (node (lf 117657945956486) (lf 102266662117434) (lf 7969903275824812474438) (lf 117657945956486)) (node (lf 33539064422427) (lf 8412634126500250615852) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 1130493675819008012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846487) (lf 1035945571368353878) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 16644472922) (lf 125907840311491) (lf 125907840311491)) (node (lf 15034212566) (lf 1130514567882424352) (lf 15034212566) (lf 15034212566)) (node (lf 3326223) (lf 6125057705276382412822) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106507) (lf 3539291) (lf 7453232291282698944544) (lf 106507)) (node (lf 303113) (lf 954875281389813836) (lf 303113) (lf 303113)) (node (lf 114912724082885) (lf 963886875604074580) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161895) (lf 1130531063778312272) (lf 7584161895) (lf 7584161895))) (node (node (lf 1543675923) (lf 102264782405643) (lf 8781541983078813581350) (lf 1543675923)) (node (lf 11879702699) (lf 918820091930968092) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 8855473108646722584676) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 8191102041038283653128) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 972865490711134344) (lf 12080463883) (lf 8781650089261079969866) (lf 972865490711134344)) (node (lf 4094124077) (lf 94565114265644) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043033) (lf 1130491477332590612) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105595) (lf 8560036924712169029644) (lf 2105595) (lf 2105595))) (node (node (lf 1297089471455674384) (lf 16643735563) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736550504854511622) (lf 918836584605384762) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025179297) (lf 1130500274633703462) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 8191147084731138834454) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 8781587010278994346006) (lf 1335431)) (node (lf 15235063971) (lf 1080990363735162982) (lf 15235063971) (lf 15235063971)) (node (lf 14027366537) (lf 1080966172667232314) (lf 14027366537) (lf 14027366537)) (node (lf 1035953273856082082) (lf 1103492970789290026) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 6346382602072256233604) (lf 3359083) (lf 7674593222366639472676) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 123155503644762) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1117019165652992084) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164705535475754) (lf 6124985639985762959368) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 99516071190675) (lf 10201686122) (lf 7453376411968333201450) (lf 99516071190675)) (node (lf 1080961229026328720) (lf 8412724189696705167388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 138004682154094) (lf 119311307415701) (lf 119311307415701)) (node (lf 958547) (lf 7674737322161552801800) (lf 958547) (lf 958547))) (node (node (lf 33537319477275) (lf 1080966174479351866) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 1080966177230815290) (lf 4765294659) (lf 4765294659)) (node (lf 1810525) (lf 1130514567211335702) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 6051225691885624573972) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 7010510430214329516058) (lf 2483200005)) (node (lf 1026919682631049378) (lf 98967590469676) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 50032947060803) (lf 8265096220299510841420) (lf 50032947060803) (lf 50032947060803)) (node (lf 9003074085041038983332) (lf 1130534360165761072) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1433739) (lf 3473779) (lf 8560199067492894195748) (lf 1433739)) (node (lf 90673421184014633310388236) (lf 136354878128230) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040714439) (lf 8855473100950141190230) (lf 16040714439) (lf 16040714439)) (node (lf 16175177933) (lf 8559964864919107715080) (lf 16175177933) (lf 16175177933))) (node (node (lf 7822122132367603810436) (lf 837764098019508268) (lf 8191291214212866113584) (lf 7822122132367603810436)) (node (lf 417815) (lf 1026919682630516780) (lf 417815) (lf 417815)) (node (lf 119311441649815) (lf 1130517864806744072) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 6124985642184786214924) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230805) (lf 1035944469373550603) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 117659824504918) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 1103492969715548186) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 7453340371076686266388) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3359063) (lf 7969903251635556663322) (lf 319495)) (node (lf 319525) (lf 131953476173936) (lf 319525) (lf 319525)) (node (lf 44535388921925) (lf 8855464088253328293964) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 1130531063107223622) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3473791) (lf 7305766428382346068006) (lf 5436219409)) (node (lf 1062946280693858444) (lf 1026919681556774940) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206735) (lf 136355548889178) (lf 15101206735) (lf 15101206735)) (node (lf 132507192058063) (lf 7453223270889304653832) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307280507029) (lf 116560312827915) (lf 8191291226307494019142) (lf 119307280507029)) (node (lf 11584834534455804051482) (lf 7896161321232462676012) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1549291054346977364) (lf 792710508083281932) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775456473) (lf 6051252709085342334988) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228112411) (lf 1080981567642140758) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 1080987067951743072) (lf 13758931077) (lf 13758931077)) (node (lf 1843297) (lf 1130534359092019232) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 6494001593950499291158) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155211) (lf 3375457) (lf 7453250305681208459296) (lf 1155211)) (node (lf 860209) (lf 1035940074682630220) (lf 860209) (lf 860209)) (node (lf 112713566560397) (lf 1026937269984641108) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835916005) (lf 1130531064717836382) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3422773267) (lf 116558434197588) (lf 8560199068592405823526) (lf 3422773267)) (node (lf 11745452199) (lf 1117004868243521564) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 1117024664284954724) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074449) (lf 7010528434717234380808) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50029859676187) (lf 16644472839) (lf 8781650092559614853200) (lf 50029859676187)) (node (lf 516155) (lf 1026915280154820652) (lf 516155) (lf 516155)) (node (lf 16711885013) (lf 1130507970007253012) (lf 16711885013) (lf 16711885013)) (node (lf 2105581) (lf 8560054939110678544396) (lf 2105581) (lf 2105581))) (node (node (lf 10805813393) (lf 1035951066443415563) (lf 10805813393) (lf 10805813393)) (node (lf 14430101703) (lf 918836585679126586) (lf 14430101703) (lf 14430101703)) (node (lf 9445746397716005191840) (lf 1130512369261789222) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277089) (lf 7674701301061115166742) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286739) (lf 3244331) (lf 7453367393773962166294) (lf 286739)) (node (lf 15100813465) (lf 136354475335776) (lf 15100813465) (lf 15100813465)) (node (lf 14027382981) (lf 8486457139288823463994) (lf 14027382981) (lf 14027382981)) (node (lf 6913040483) (lf 1103503965637296166) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217674757) (lf 3375461) (lf 7453367399271520305184) (lf 42334217674757)) (node (lf 58827026571307) (lf 1026937273474383956) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323533) (lf 8412724220483030745172) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803301) (lf 5534653800828964536328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 117657945858134) (lf 8781587019075087368230) (lf 14161191059)) (node (lf 16040583343) (lf 8486457122796149047324) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 137997837049864) (lf 14295916739) (lf 14295916739)) (node (lf 132507057660081) (lf 7231916385199915925512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85232590831888008332066826) (lf 954865384912748602) (lf 8781695136252470034526) (lf 85232590831888008332066826)) (node (lf 12819316910) (lf 1080958476085968940) (lf 12819316910) (lf 12819316910)) (node (lf 136904298930329) (lf 1130488178931875862) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058959936815324) (lf 7453367388276404027404) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 1335443) (lf 3350935) (lf 8781650060673777647638) (lf 1335443)) (node (lf 15235113123) (lf 16644104298) (lf 15235113123) (lf 15235113123)) (node (lf 14564335753) (lf 1117015865373229114) (lf 14564335753) (lf 14564335753)) (node (lf 107598678058756990325784612) (lf 1130531061228175402) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 253969) (lf 3539307) (lf 7453250307880231714852) (lf 253969)) (node (lf 26941055131685) (lf 16644243546) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1035945568885227606) (lf 6375989319) (lf 6375989319)) (node (lf 7584194667) (lf 5682272789415183171592) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321931657349) (lf 16644243595) (lf 8781559999676346351658) (lf 86321931657349)) (node (lf 12148170915) (lf 1035913683316555804) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 1130493675550572552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 8191264170624869285896) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 1026932874555457612) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 1026932877306921036) (lf 6644392003) (lf 6644392003)) (node (lf 6510321749) (lf 1130531059885998102) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 6125039689778361270292) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 7010528444612839030810) (lf 11074084997)) (node (lf 1368103) (lf 1080958478770372652) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 963882476483821644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 56631493189671) (lf 1130522266477199422) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 927837190414745734) (lf 3375485) (lf 7453250308979743342630) (lf 927837190414745734)) (node (lf 97318390292621) (lf 7822194192156302082076) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 1026943867054456922) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994217999302828) (lf 7453178234893030866952) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1237015) (lf 1035922481624170540) (lf 8781695110963702595632) (lf 1237015)) (node (lf 4228276247) (lf 7822257251347178405932) (lf 4228276247) (lf 4228276247)) (node (lf 135804653068439) (lf 1130531058946473992) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 7231799293808627335180) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 117656804606038) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021381) (lf 1080981570393604182) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510338139) (lf 1130534358689366042) (lf 6510338139) (lf 6510338139)) (node (lf 3293453) (lf 7453178242589612261398) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3277145) (lf 8560262112390119358490) (lf 1630343)) (node (lf 7046832167) (lf 102264782667834) (lf 7046832167) (lf 7046832167)) (node (lf 51132727140421) (lf 1080976068272013388) (lf 51132727140421) (lf 51132727140421)) (node (lf 8781695141208057757862) (lf 1103503968053215306) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715081) (lf 94568201642028) (lf 8781505954281794551846) (lf 10805715081)) (node (lf 7449485359) (lf 7822257242551085383708) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 1035951066711900256) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436039342) (lf 6494001586253917896712) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 119307817394325) (lf 123157383012448) (lf 8781650087062056714310) (lf 119307817394325)) (node (lf 105015911276699) (lf 954857686116761644) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043093) (lf 1130517865075179532) (lf 136903762043093) (lf 136903762043093)) (node (lf 1121531563521933528) (lf 6125057699778824273932) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1318945) (lf 125353654517850) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 136354744139876) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 1130507971080994852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 8560036930209727168534) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 7969885235038023893014) (lf 1106053)) (node (lf 2885984291) (lf 125353654567012) (lf 2885984291) (lf 2885984291)) (node (lf 15638077639) (lf 8265105217603160948794) (lf 15638077639) (lf 15638077639)) (node (lf 6913024067) (lf 1130531060959739942) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 7969903254934091546656) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 136353670168660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 1117015867118059604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117024664621465828) (lf 7453115184498247565320) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013756563) (lf 123155503644683) (lf 8781650069469870669862) (lf 12013756563)) (node (lf 11879702701) (lf 8486466129995403804700) (lf 11879702701) (lf 11879702701)) (node (lf 963886882651390098) (lf 137999850315814) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9445818464107210014928) (lf 8560081958509419560968) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85772310036618) (lf 1008908580441292858) (lf 85772310036618) (lf 85772310036618)) (node (lf 17248428193) (lf 954865387664212026) (lf 17248428193) (lf 17248428193)) (node (lf 52232909840411) (lf 1130494776001740822) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636356158) (lf 8191264172823892541452) (lf 25636356158) (lf 25636356158)))) (node (node (node (lf 872488965) (lf 3227973) (lf 7010483408616565243930) (lf 872488965)) (node (lf 125905692565667) (lf 136355548889099) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882010476680) (lf 8855473085556978401338) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 130307766132901) (lf 1130512369932877872) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 647199) (lf 3441009) (lf 8560081973902582349860) (lf 647199)) (node (lf 24741897609229) (lf 1080987066072694880) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 8855446079352376918102) (lf 14027448519) (lf 14027448519)) (node (lf 7584194661) (lf 7010438362724686807048) (lf 7584194661) (lf 7584194661))) (node (node (lf 117108257235077) (lf 963856091493089308) (lf 7453376415266868084784) (lf 117108257235077)) (node (lf 837768498751226002) (lf 1117024659453116444) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775720983) (lf 1130500272620437512) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 8560226073697495678984) (lf 2007219) (lf 2007219))) (node (node (lf 85837127663781805736280076) (lf 1080976070084001868) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235326147) (lf 116560312877140) (lf 15235326147) (lf 15235326147)) (node (lf 6241820701) (lf 1130494776270176282) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 8560081968405024210970) (lf 13221601413)) (node (lf 127005338427555) (lf 116560313385044) (lf 127005338427555) (lf 127005338427555)) (node (lf 113263389532354) (lf 1026932871938129996) (lf 113263389532354) (lf 113263389532354)) (node (lf 13208337187768711561254) (lf 1130512371275055172) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 3288473613) (lf 3473789) (lf 7231916401692590342182) (lf 3288473613)) (node (lf 130304007577765) (lf 1116987276057215004) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716465226540220432) (lf 1035953265466703962) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211047) (lf 6051252706886319079432) (lf 7584211047) (lf 7584211047))) (node (node (lf 118207768879251) (lf 136350984929291) (lf 8191327250706466537534) (lf 118207768879251)) (node (lf 1531963) (lf 1116994973712465964) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1130488178260787212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 8559964867118130970636) (lf 2007269) (lf 2007269))) (node (node (lf 990878240020267148) (lf 1008923973604081750) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295802051) (lf 126455917625434) (lf 14295802051) (lf 14295802051)) (node (lf 105784551419033653416149022) (lf 1130507970812559392) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 8781343815899115896854) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10268844169) (lf 3440987) (lf 8191093047033168429088) (lf 10268844169)) (node (lf 401445) (lf 102264782798906) (lf 401445) (lf 401445)) (node (lf 100344827939109294114947084) (lf 8265105231896812109908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 1130534361910591562) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 12080840715) (lf 8560172046994641551398) (lf 14027071633)) (node (lf 4228243495) (lf 837755299711893532) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 136354475098208) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913489) (lf 7453232278088559411208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969714099905612644488) (lf 126455917895782) (lf 8191327257303536304202) (lf 7969714099905612644488)) (node (lf 1126004372998013082) (lf 1117010366875484204) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709622509721) (lf 1130534357749841932) (lf 123709622509721) (lf 123709622509721)) (node (lf 892989) (lf 7453232280287582666764) (lf 892989) (lf 892989))) (node (node (lf 10625756950164884652048) (lf 9329000538) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 131953475846250) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 1130525563267301412) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 7674611229068567592982) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 8191264178321450680342) (lf 1597573)) (node (lf 11208532131) (lf 126450951569419) (lf 11208532131) (lf 11208532131)) (node (lf 15637995657) (lf 1008908577555562554) (lf 15637995657) (lf 15637995657)) (node (lf 15369789603) (lf 1130507971483648042) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 3424615) (lf 6494001601647080685604) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 1035945572240769110) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1117018066141347924) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 5534689829625983565832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1243008891726479364) (lf 126454038847590) (lf 7453340383171314171946) (lf 1243008891726479364)) (node (lf 16174686381) (lf 1026906483659063324) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632852) (lf 138002266234954) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464106941382832) (lf 8781505937789120135176) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1286173) (lf 102261695397895) (lf 1286173) (lf 1286173)) (node (lf 140750240481440) (lf 1026922981702271034) (lf 140750240481440) (lf 140750240481440)) (node (lf 12765570287955624935450) (lf 1130507970141470742) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018081) (lf 5682272796012252938260) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 8560027925209495666714) (lf 1409392645)) (node (lf 125905692565637) (lf 1008892088639291420) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874766004360) (lf 1117024661466382394) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9003074085041039229092) (lf 1130525564072607792) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1187975) (lf 3359091) (lf 8191237164420267802660) (lf 1187975)) (node (lf 26941055082509) (lf 136354743910500) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 8855464093750886432854) (lf 14966972619) (lf 14966972619)) (node (lf 7315693613) (lf 7674521149379438624776) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136348821) (lf 136349911056395) (lf 7674755358550294872112) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 963869287847215148) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12617996333166656897046) (lf 909801899371872264) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2023603) (lf 8781695088973470040072) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397517) (lf 116557292978260) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 116560313008212) (lf 14161633475) (lf 14161633475)) (node (lf 15101304989) (lf 1130507970409906202) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 7453250299084138692628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3424597) (lf 7453376403172240179226) (lf 1105927)) (node (lf 126455515504774) (lf 125356406407268) (lf 126455515504774) (lf 126455515504774)) (node (lf 112163810721930) (lf 1117015866581188684) (lf 112163810721930) (lf 112163810721930)) (node (lf 135805726957799) (lf 1130517868967493702) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957257) (lf 3383707) (lf 8191147093527231856678) (lf 5435957257)) (node (lf 1062946280693907620) (lf 963869286773473308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448525) (lf 136354877718618) (lf 14027448525) (lf 14027448525)) (node (lf 7449960551) (lf 8560009900915381501960) (lf 7449960551) (lf 7449960551))) (node (node (lf 117657878806662) (lf 112162266734668) (lf 8560199086184591867974) (lf 117657878806662)) (node (lf 34638576050203) (lf 918828889097732140) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 747674511809495052) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 7010456379322219577356) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128799) (lf 117656804737110) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1026943872423198816) (lf 125908377182403) (lf 125908377182403)) (node (lf 15034212558) (lf 1130517866417356832) (lf 15034212558) (lf 15034212558)) (node (lf 3178773) (lf 7010501420816051503126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 221195) (lf 3211615) (lf 8191102054232423186464) (lf 221195)) (node (lf 860197) (lf 112160387317836) (lf 860197) (lf 860197)) (node (lf 121510062301387) (lf 8855401042256591503444) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584161893) (lf 1071971068376105040) (lf 7584161893) (lf 7584161893))) (node (node (lf 1812111379) (lf 102264783069242) (lf 7674755353052736733222) (lf 1812111379)) (node (lf 11879702695) (lf 8265060165114212745244) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1117019166726733924) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 8560036922513145774088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 972865490711117960) (lf 12080734314) (lf 8781695125257353756746) (lf 972865490711117960)) (node (lf 4094124061) (lf 136350985306156) (lf 4094124061) (lf 4094124061)) (node (lf 15101272277) (lf 1130494775867523092) (lf 15101272277) (lf 15101272277)) (node (lf 2056429) (lf 8781397853597086302220) (lf 2056429) (lf 2056429))) (node (node (lf 1297089471455658000) (lf 16644137050) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98531217821735768159698950) (lf 8265060181606887161914) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025113761) (lf 1103486373450989606) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 8560081966206000955414) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 8191327228716233981974) (lf 1597575)) (node (lf 11476983971) (lf 136354877988966) (lf 11476983971) (lf 11476983971)) (node (lf 15638143173) (lf 136351924830266) (lf 15638143173) (lf 15638143173)) (node (lf 1876069) (lf 1130514568553513002) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3391851) (lf 7969741127546529169444) (lf 7526974222789667537028)) (node (lf 837765199746654346) (lf 125354526933082) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 1080980466318524500) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164705535279146) (lf 7305577260705321746440) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 117108257235091) (lf 131951596986480) (lf 7674755355251759988778) (lf 117108257235091)) (node (lf 1466419) (lf 8486511165991677591580) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 8191246156226359771144) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 136351925198906) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 136351925567546) (lf 5033730115) (lf 5033730115)) (node (lf 6510321755) (lf 1130517865746268182) (lf 6510321755) (lf 6510321755)) (node (lf 2105569) (lf 6125012668180596998164) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 7453232287984164061210) (lf 4630683653)) (node (lf 1026915284114751620) (lf 954857689203769388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 8412670172889455689804) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 1130511271360757822) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 3252619) (lf 8191327236412815376420) (lf 1695883)) (node (lf 90673421238059478307651596) (lf 131951596798058) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 1117019165787209814) (lf 16040845519) (lf 16040845519)) (node (lf 16175177901) (lf 8781325793804024987656) (lf 16175177901) (lf 16175177901))) (node (node (lf 7822230220957885309074) (lf 918828891312324652) (lf 8560226095687728234544) (lf 7822230220957885309074)) (node (lf 516135) (lf 1035926881885274156) (lf 516135) (lf 516135)) (node (lf 135804250415255) (lf 999873891919446024) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230797) (lf 1080980468130512980) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505150531) (lf 1008923976355545174) (lf 55530505150531) (lf 55530505150531)) (node (lf 1008927826794610844) (lf 1130514567479771162) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178765) (lf 8560145015501272629268) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3424599) (lf 8191264180520473935898) (lf 581639)) (node (lf 2617548809) (lf 16644472984) (lf 2617548809) (lf 2617548809)) (node (lf 51132727140427) (lf 1117018065604477004) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407143526567) (lf 1130534361642156102) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 3506559) (lf 7453340380972290916390) (lf 9731940489)) (node (lf 1433647) (lf 1035926880811532316) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 8486529217773582450784) (lf 16174948559) (lf 16174948559)) (node (lf 132507192058031) (lf 8191093033839028895752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520954929289) (lf 117659824873558) (lf 8560226107782356140102) (lf 88520954929289)) (node (lf 11584834534455803985946) (lf 954857685043019820) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 189121973370964) (lf 1130500272888872972) (lf 189121973370964) (lf 189121973370964)) (node (lf 141303956185305) (lf 6125039685380314759180) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6375596059) (lf 136353804247126) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 136354475704416) (lf 15369674949) (lf 15369674949)) (node (lf 53332690018385) (lf 1130494776941264932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 7010510428015306260502) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1269899) (lf 3408225) (lf 7453277327278972731424) (lf 1269899)) (node (lf 7046832137) (lf 1080976070956417100) (lf 7046832137) (lf 7046832137)) (node (lf 121509793849485) (lf 1035944469373599828) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257893) (lf 1071978764957499486) (lf 15638257893) (lf 15638257893))) (node (node (lf 5570256915) (lf 116558433779723) (lf 8781559997477323096102) (lf 5570256915)) (node (lf 12819226795) (lf 7896161312436369653788) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1080990361923174502) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 7305676339897124077576) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50029725442067) (lf 16644472967) (lf 8781695128555888640080) (lf 50029725442067)) (node (lf 4228341807) (lf 8855464070661142249516) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 1130512368053829652) (lf 14564368537) (lf 14564368537)) (node (lf 2105565) (lf 7453277316283856453644) (lf 2105565) (lf 2105565))) (node (node (lf 123705863938193) (lf 1035951068926492768) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 7896161328929044070458) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005126304) (lf 1103492970520854566) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326241) (lf 7969849206241004863510) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p42121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec0c9532b86420df41ae526181c24982994c30709661bf437353279b661a5c6df4b8386124c9440a92430e721cc43ba877704c609f413d8e0f1a5610a438a8e03082e1bcc3368b82a53f039c94f53258ed64c8e1838386a643098c6d751bda37a348a98fc4b3018d4c7617082e31be54c6e25f85d6a63309c46ef4d7581be4b5a6b9c1032491352e6ba8d731a9606646a74d73834e066c6b94d759aea36ac0cf8d50a62f1bac37393158d061c623d6c6e30dd61bb424b87aca627372c0e981d51b66499c6c8531185224c26059928f1009200e4618802a5ef4c2497b8d5aa61f037c038530d9c3e47ec70d530b88aa4be422d802f01194c2615b82ab1bc14c1e3fd9305917e1ee2981cd3b23f634d2980c6971c014bfe25284a91c0247ec6fe52fd8a5614cc2ed8e089037235c40d52fb8c86192472e52f9810647ec22a8d6308f2395a97bc2a71aa94bd670086491ca94bce46287c0a5e336bc6df864923f636ea8d4c7250ee646a445b52ef8f1e23563b991a911a91ece3d988d50f1d4bb68cb8886a5d7395c9708e72a5d3189493cc72524f2221a973c04d01394b964628804a5c708041cc52e189764aea96fd1b707314b760e9819b0166023496dc7cb11861efa96cc04f01414b5e03e804301394b563b586cd18594b4e3b58cd5185e060459452d18ef2010c02281cea4eb12b493a52cf894a12a472a47af907202cc3d787d48f531ea4966c7cf01654b2e05983f30f9e4b2645f8834a58f017402f8dfca58b0e841f9527580fa49d2961c3a10a660fda960c64907e54afe01382a2a57b4a846e652bb8a8a176a95cc4a509524ade71891fb1c5d499e03f926697072e0c36b8b86a56b47ec72d47ad8f5a02ca959c1f900e14ac604192af895a031a956c8bf0fc54aae3f188bf0f9d4a6613d827d1a8d205618192988f5b1f4c186c30d0f5a2052954c07700f236ca953c0dd01aa34f2952cdb503b6364a930c07d03824982932d2650f694a8e45487eea54306dc942529f82be01c294ec06100e14a6e17c92998ed60e1a94bc7770ed60b6416e808105fe4a4a94ac2dd2527086415151c588b647ec23e84791cbe394c73c805f09360e743d18e81096e175c2ed85dd0a564712948c8c310611e8e24d805f03be02cc3e587cf0f461ea44248835099a170c1f8528f918a1f32946c0c72517125c944c1ed01664a1e93287f6a50b1dac0c8c07f0321498e931819b00fa35ba941c7750ed64a061c382f9073149fe0808150a4fb07b408b927b8ff21f6646287d8a4871dac9218386a4f3235c45b52778ed609160408244a4eb11e422a51e581064792939c69b24e3236444fc8cb113d49be06d81eca4cf1dac933424585fe0a7a11ec23d002a0912936c7c324d71ea43ed8116a4d301fc933c1090329499646187caa4c7065c0cc819b1b0a35bc930c04b0139497e25384a324bb397c8fd8e6ea4b71dac0608386a4b31dac92bc0b9070d4956032830324a7085c12848b191ba1bdc3d8c7b1116149461348e12a49f1ddc39c8729008e012431d524d81d20c72925c7790e761ca41ef8520a4931dac923c07f0329491625d85daa4870c0c17c8e3d04c6384a920c75107b216e4290523f8ea2159c3b2523d8442088c3a2523b8e9a15f43428760a473025424a522f8ee617ac91788c8a46348c42f4521d8e9a1e5490e5237a3ce00b2440c5e90e9613e444088570a2d48d6094874d064a0cd2919c68d0e1d48c642a922f919621fa916c12b039548ae3a885050ad216ec0958522a4531d4419281310669489e3ab8571244b1e64911c74d0ec922ee45d872490af230442b52218e9a1a043aa8762904721cc4428822a43f214c435c8d710d548763408760a4371d343468760a433080430152178a6a214c42ec8d710b948563b5836d06de0cac14e521386360c4c063461d804e00a430e52118e721cac8d7520f85fa0a72906c5b90d820f94245520b8f161bd4904c8d511ae22aa903c74f0c6a1e142905205843608641b8520386da0dc4040821905fe0a72900c06101d201c28ffc5b3041547f61988105027511461d88450a3f7020c25a83b108b147e63a98332a3ef0564080813a8ed31e5c3b451f58276009c12043718ed60dc28f9c4bb0a8a174a8f8c8a90fc947be1928332a3db02fc061802ca3d71d2431591e98ee6222c46088cca3cf086c10e8744a3cb12dc22c51e38eae17528f0c0670ec21d543ab8404a3bf1c3c38c82fb23bb12fc06351db8b6a12428ecc7990ed1475e3aa8766a3ab126426851d380520eb41d7814306621d128e8c5c70bd5473e073815f041547360ac81010279472e2da8494a393160c3b451c78e9a1da28e2c3f1099a470e41891c1918621228dfc11d045a00b22a9c2fb0dd1114604184b508a115362a987350a9946f669d858f1a8146ee105879f0be21e1a8dcc4070a9946ce04183ab236546de2fb91b58962175a8d9c475095a1142396c50b0a1a1d0c3968333236308e4118802ca35f16f43c351ad8b4610fc35591ab8b261dcc43591a991ae231a8d3c6ab087e1a7a444c8cb1111469615d91a38ee6204445988cea3431cec39686c5233f16d43c3519d8b4610fc2cc519b8b3e16528ccc4dd09de031a8cbc8d711a94656088818ea3270c1412851918a0e1424016518f843e0bf412c518d8b3e170c8c5c4ff0b25462635885a908d9) (ReplayFast.packedGroup 6 0xb7c18393d90f465052a2fc777289a020c25c84550ef211641d58495003e518aa26d3e70b1e517a9f3c58f0ed60d5ca26801d0032007c06080c305464f9aa33c76b06ae3894040935706024f2e15193cb1c115196736826d1c01518e3ba86e7018e1baca30c0e32629517e3b593231c85517627580c6a8ab09a4700544d8b1e1dac1ab944d282602049ab830105460864a2c9454a8b7039416e54598ed6515e0408301054600ac25c8458a8ab5124700544d86ae163c0c0818300ee01641f784a728aa513426180ef0966514c70f943d01061154065802f018e116c04682df271951362c787790eee512c04184b908aa116422d802b07360eac24a944d01c2513c06383011c41515625383ef0b1e01dc02c9451098612cca298e1f1b9650f4041845501a600bc22d92dd05be0b94a1d86e6a8a712cc39c873101024d5c18086e70dd61bf433454518b1e1de43bb876b2896020c25c845508b2116c015839b07561254042944d289e50f418082a2a89f01dc3d1c0d70f4551363b582df05ca031c15180e31c29512e3b58e1f01024d5c18082a31c020864a24c25f1bd5511e9be9428a88b1b9c9d98e2f0e02395aa21ce810a6636a2a08c73b0e620fbc2aa8e491b2e39347228d610a6649d4a088ca8a88335ac93a8e72a87f35bc93a8e78a7ef4fdc73753d99c9239146b0858f27b150f67128d5b1c42163c93a8e1ea87738543808e20a873366470d8e4101f250de1ab818aa86b397c6e892cf093e066c97c54339b2e3674a18d3e127e550be02c942d800a01aa9d8c789276150ae6ee8e4d24c60d5c152818b000e0a3aa14d4091c2d509e3c48e28a7ef1e247344d1b8b4a0d5c34b858f0b224f841498297088e346c1bc93f6a84b36842c78d9ca8473a042c7925ca843397c3c48e5aa83f36a42528d9ca83b4df470d93b3282d506ea0d82eb05da39049d98e4ca8374df470b8e1b27664eb2a0cc8bf0f4d505e98684a51c51502e9d6940aa7534ea46c854159c8239248fd858f1c85504e986858f1c49504634b8e42a81f1a0c331540d800201aaa05ce1705da39329f7c53302994d4e95493ef031603e49a953efa72a0d5c9f75409a7de38a29f6d3ed08b1501e22d8454a80b372c0cc8d78a807116c266540180b205329ffc05901661f3c45f8835073a4ff61f993fb8c7e095a9fcc01504a54fde10a82130d7246a29facd73264e371a9f9c69708954fc63c48e6ea7df1e2471253ad85d64eb29f6c7cf117e20d41cd802b00b24e9c1f953eb88b20eac21853e9909a214445f8827106a1f541f980b307360e8417593e788b2387a9f2c5e327094f8e1bc91a8a7c30bac1ab80090016062c2218296a7bf1e2471b4e5d84fe39729eed1fb1cd14b3e9678e5f094239ba9edc7cb01654f6693a8e42a7af4ed41728e16a7ab38e432c8e2ea7a70d5c60b53d18946129c72193cfa3f639029e6d3cd05e20bcc6fc53cd9c260bbc72652b5a56a39a29e5c21904be37ba9e4d37904be36b29e3c7891c2d4f1634b8c1aa7871a5c70b53c1919622e645c8724a77f08441ab82a5051d377e13a8ddea77b14ac2ee85d4a77718fc37553b99c524de46f853b780b201aa4e6c7790e621dd439d807900ea01ec6e58d5b1c3e4c348fd92750a6615542ff8e210bc627329dac2eb05c238aa9d9c6610dd54ec634b8e68a65b00bc0188d59265a35da9d7c03500d54eb61798e28a7570d0472153a98682385a9d3c63f04a5497e2f184d2895712ac92f53a5859a4e8e385831ca50f02cc94381f4a74338ac1a58d92a73f0be41c3539d873a126c947c00d01664a3c3d2539b90f2202a949c6ff0dc537963b58de51c2a0204949539985f61baa9cad3951b8d4de610c9378a72f20d41f8539586ae38a2417c8bf105d4e4e10c82d8a723209c41c538f80fa1dac163829ea71b4b6c059538b843208ea9c4c8c5270f1f34059538381664e0c26653858166134c9c1d1c10f954e0617d870ea6ff38541ab8e2aa6fb02049ab537b87a246c29bcc76b01020b14150537780b2032c045806b26eb4c143e1537386ae0a3a9b8c59f09fe170c2ca536f80ca494a9b6c079051d4da636e87390e621dd43bb9368a6d7492408181d0a6d3198c257870ea6cf0bd415153578ed64d5a40ec8cb10394d9695687faa6c722a44045361906a0fca9afc85126bb209c3e4535b901621e43e352e780fa038c16692e6a6b307e40e55357843e0bf4151535583ce0e529a9cda10f1236a29a8c2f704a14c86956814c9ae735cc1be9320a69f1cc439d855502c2152a9a6c0b324cb499403553458eea05941ca534387420fc26b9d32106f61dac4cc93431ae6361c9a2810102a24d2e3ba815907294d2617d84b3268f1c043734d739ae64d163b587290e7a0cd45cd534386824c82929c2f724a54c869a287290e7a1dac9908db700fe4d0c0ca810306694c863b5928307120e1c1819347264236d29a3c3890e521cf46b9924925420cd40138013252e08ea9a2c7290e7a0ccc9a1c7290e621dd452d8bd117e21d942ba8587178a2f6c27f85cd2672466c9a0c8d910db232c43647d38fa602ca99fcdb724ce365a99ec37b07292186430888511bd21564658854a6771dd41ca53398b921e3a99bce43094a393299ac07f0ed60a84999c02724914cc63ba8392a65b01fc3b5932ca65f01fc3b5802f006235846be932d8206)) (q (ReplayFast.packedGroup 6 0x13ae9e5946309d6034c06a80cb01ae4f64a469361a89e0e246eb44eb89a21e8ca318e4d05da4f2c8fd84ab03be01dc02c80b30f961f3c46188bf10925254a3488350106171c6f8948b095a13ac22a8459003e0e6c063936109d21b5c3678ceca92b1e8c255807703be1344a318e4d05da016405987cf117e20d43e588c310921fdc9e5944f2916524e8fd85c71be239041c481f51ba152466fc838903da3722a27c083289d522e3b59485870e3912a31c7a3279613440ef80770f12518a275c4ad09d5520e1d580e30929518ea3180cb01ae50faa31c2eb0956016405987cb0f9e230c45f8849106a52248fd8e5f010612ac6f88e79289f12b4078943da8c611626f8c059010617342e383f1099a0e6c22d845689a31dac6f884d126fa385c969c303070d13466f892f709a20bfc17a91c59bf2377e1328e2a89a34bdc3d18df11c9a4f2c041876b29060a8c10c84d105e2377a268c0830ed60a8c015845708b611642568219053e0a9439891fb0e7219b425581df00ee01643ba877701661f2c46187bf10924f448e2938f01361c542e3941325a6134470186491cad504e36686cf25aa06045934e4da486393297bc2691be537c69e580830f4612ac0ef807700b21ddc6f880c505be115422c845b0056005c1cd83ab290a4df417b94131c323854a27803501aa50f405980850f960b6446187bf1056023c1e592f70c3e08faa42cdf1290a0bd4a45548f81aa035ca46cd5f24ea38caa45c7a30f125226709948784ca38f2a42c7a3284d37c69e587a3290637c49be9426a907020c3b580c901aa032c06b943d0546007406384ad1c664e3c6b34df18f460dec9e693cb0956077c03b805901661f2c46187bf0f1237c29e8c02f011d47166ac825f1aa937c604180770ed638a414f82a3054a00ac10c84571be2116c8e28033011e35ba9e5c58f27964f44721830305f24f9a9e8c58f0f464fc29e5c7a30b1e1dac9f8944c9acb0cfc70047a39aca1e8c04191fb0972115422c8e5b08b60e6c9e88e73279651fe04184b908b2007ca35d46b0dcd4f469e5849b01ae1b9c37586ed0c7e133c8e1947a8f4735949e587a30966359437387010dfa38dc13f8e7c8f4735943d193cb85f60c14a4047a39aca39cc3b587a327963894a3f81dd27a1520671b82651c1151fe6b28e690ed651f49e852c589320164962547d8dd618fc24c80d700ee016417580b30f9a1f3c46288bf0fd6201441a93e128f6396c9d986591c1209b473e547b80b20fca9e5cd650ed602049e547a39aca39a4739876b0f464f4296cc2811cf91e8e6b284bd1cb60e8405d80bf0932035c3d1807700b20774a2d8e2505d602cc3e587cd0f9e230c46288bf1092201441a83f30c7e1b8c37684cf08b610fc22e8463052639446b582a525b1516e3b593cba6ae4f2a6b2d45b1aca0c1417d82df018a02f42c781df00ee51d48fd845524ea11641cd8d5f09c61b8431f94690f53016425387a926c1357e06a80cb1abd4d8602c9360a8f33854a3bc2651be551d618282fb27cd51ce15491a8a8b7359418282fb05be031405e858f27ce47ec22a845908b60e6ca2d547181661f2c461946f9092133aa2dd45b28c3380ca2fc2651c65516ea279468a7cf51b47184d658b1e4f9c3bc87750eee516c37386eb1aca020c22a8459003e0eac063946109293596a2d86eb0dce1e8c6b2858f0ef21dd43b58e431cc651bc1c4945f0bfe37542f1898ea8df1dd43bb87191c62196ca36c2651c01517e92d9212a8b735942c7876b097251361c38e429acb163c6b293e789661b9c27593a789661b9c38086fd289937b63b5808105460074a2d4d658ef21dd43bb93e705d6359404191fb0972115422c86e70dd6116c015801f002e0e6c1d58ded018d35969f382eb1aca163c0ef87a300ee0164a128e6301f2035c24e80b30f961f343e788c3118a22fc42487eb100a20d40c293a70dce1bac376863f28ce39549d99451869638029d3ce63093a035c05f80c3017612f472a93a728a20a3a9f3c58f28964f9c04184b9003e11626b2c58f0f461ddc3b5806328be12cc373870128b651ac70f8e3128da031c03e8d6505b20aac49e546d86f61dd40778396a8d7020ca2e8454a8b71ddc3b58081053e0a8c063821928b5517e03187a30ef21dd43bb93e705d6517c04191fb0972115422c80c70dce1bac22d802b002e0e6c1d58ded892a025c07187190cb619ec11f8ded28d337f4a32c2651c5d37b6a278ded04be380aa2fc58f03be01dc02c8e6301ae127405987cb0f9e230c45f8849106a517c37386eb0dda18fca338e5527661964a325467893a035c02c84d30b860fd2a2fc0770b1e398c06b81df00b2127405987cf117e20d43e688c5100a1fac3e588c310921ed403180bf017612f472a93a7051e5144a068184a74f0164106800b04220fcc9d38e00a8a3065c3bc8777054a514404e80a3009e122aa28ce63093a359404485c709994f9e2c7944b28b2514498647a38f464f9c18394671c914f9e3b5946727a30e1c72447a38302060c03b805927ce1e8c261945f05be0bec183830127b2385c9e88e2b019600bc155938d0115517e3d184b30dce517c275c08308aa11642759463803e031aa2fc7a309661b9c37e87010b1e5136718827f1cd91e8e9f380770ef21ddca2680830972115422c845b07360eac24a808528be) (q (ReplayFast.packedGroup 6 0x2cc3e788bf106a1f3446288050fd61f2c461884906ae13449f0945f00b24ef41f8843f0a560a5c2ed8211097e384aa2fc0592932505e25884bf1cf14ef602c83f1277a1332986c1dd09a201dc3b59417010647ec25b84590056517c986935728b20a8c17a946909525222986c083096e175c22a8439261a126c2708e20a8bf12dc2ed852b010611641cd802b23f60dec02c876b28be4d5ca2c82a3279a0bd405987cf117e20d4a34948780b20fc2a2fc4b70bae177404184590736115422d843900b24c34a538831106a230c45f88490f9e13340598e2105be51fc9d6541789a24b04a43945f09524b3c252941700ce02049ab92ff04ca38c417a8deaa8bf521c17981dd09a201dc02c80b30f961f3c46188bf109220d43f1945f26fa387ca528e1b25c212eca508d90a94b0e84a5294a780b25262a52c3a126fa01642588e21293b4b141f8852b0baa177436784d2a8bf521c17981dd09a21e8c275945f09a20774179807700b202cc3e788bf0fc65274a51c0591bfa4b8425d8d8f2943176c07c949f8a560532a4ec37b28ca4b8413293a0a8bf0bcc0ee87a9a7ce01dc02c80b30f9e22fc41a83a10f5237d4a2f949b818a52662ed852b07e1517e040876b0546086498c47a98742016405987cf117e20d432492c507ee14ac2ed84b128bd13ae040807700b202cc268876b05ea4de49c7829f05460a9400e820d09d637ac3d48e549bd71de43ba84bb0bb6175c063853901e2355607686028f531f3446287a50f96230c3df807700b237a46b180330f5113ae03b805901661f3446287a50f96230c3df8d550066097c7008d59074213aa6aac7cd118a1e943e588c30f7e01dc02c8deb1aaa0e8401784eb89d6022a3d1c2f300ee077402c80b30f9e22fc41a8e1f1be6525470d92e10f45525602c83a10c920fdc962852b1c42524e25885daa90f13449608e2901024d5c7099487268738a404093571c26097c9dc52c183ba01dc02c84bf0bae17749a1937d060a4ecc3738e1b28821bb49608831106a230c45f88490f9e134c05982e528754d0e25f8df127964d0ca208ded28f15106a208e551c361264a298e56a8830fbc250849b1c3e514c73153cb85ca0bbc6fa53439be2077403b805901661f3c45f8835258251a425f92e11a3637b63ba877706021b9c37586591bda1c62960c4bf0bb614ac02c9343289537c625f85db0bae1de439c87310eea0bec37386eb0e021bfc334806725c214e430180ed018e020468dcdf30f470d2c6c844d18f46134468d93cb1ca239243b58df09ca34b0403b81dd06ae3942960c0cb01ae5102728ce8105da47ec72d84a90106016405987cb0f9e230c45f87bf0f6a20d4a4994951c6e3944a4b8e7324ea12b49608d6aa92f1dd43bb876b09861bcc38a86d71865394602c80b30f9e22fc41a87cd118a20141f9827f04e2002c1ce8e7d1bde0a3c72882170c620154152823ea92b47ec7408e5b09520bb402c80b30f96230c3da87cf117e20d4a4980650f9a2314402884905ee513c739949528f618fc129820d0dae0a5aa4ac2ed01060e6c0058457052e116c36684cea9273a0472d84a900b23824324942da85a0fca9e5c4d11a36389404193571c124f2c04182f528b5346e3d184d11d021ce4398876b1cd2346c06480d301aa032c06b8ddb1c6e35ac739838900fa39249c78e250d2e0d5c4cc949305ee031c2578e5b292a198c73e86411859525617b870b063a09d41668deea9271dac06a8e3701ae39cc7408e09291e524c367864318661c2c73e54938e721cc43b58c2d081e1992a47ce091d021ce4398876b1cb6522e33694638c9230b29c7c2f5271d346e2688e690ed6346c7248df184d24b4c7044d1b8f46134474084a500ee01640ee82f301661f3446287eb100a20ec6f8937d1c4a1a5c1ab8d1b27b30a5c00381849be31e8c2688e81094a01dc0ee805905e602cc3e688c5100a38246f88e250d2e0d5c10882969be3134470487a31d02129403b81dd00b20bcc0598df12797099471b4df181021f3446287a50f96230c3df84d100ee01643b582f5271e0a7c1518d6b054a083401787a9a7a2022c21e84eb82fe0032268c7a32796134427587a91be2032c06b881527b137c626887a3279613ac3d48e4d05da020c25581df00ee016405987cb0f9e230c45f87bf109220d4a4588151c5650546f88e4528c64f62960c2ab2581522e3d184ab00ee077c26893cb09d61ea472682ed00b202cc3e788bf106a1f2c46188490fee1dac17b944f29265212a1fc08300b2500c365943ea807020c02c9402a87f134c26785c308b60fc41cd84568f53077c03b87a905ee523c3d482f7287d1ea6a4582eb0f5250fe3c4943ea91b13940635403a8f60fd41cd85c32806115aa1fc4ab05d6016405987cf117e20d43e588c310921efc8fd8e5f1c7a37c4041943f1cf2518e15584ad2583501c9e847a98f12513c255805901661f3c45f88350f96230c42491fb1cbe37c473c44eba7961e8c27594630f52035406580d727b20be4a4647a98f464f2c27594631c9a020c062845907360b7c8fd84ab03be01dc02c80b30f9e22fc41a92c105f251a43d4864904f637d2960c7a31c9a0164a0a92c11bf1518e04180c508b20e6c16f91fb0956077c03b805928c602cca45c0cb01ae1e24a1f54638f121f3c45f88350956016472f85cd07e1) (ReplayFast.packedGroup 6 0x513424b807702fe134425f8e4d09d60bb402c818301661f3c45f88350f96230c42483a1293913ae0bf84eb26fa205470b44eb89a212fc25887750eee13ac38a817f1c9a12dc25d84970e721cc433694790f52060c6178d518c92525c6fa4c2f8ed64b5461747a98f522ff617382f11be913ae062817f0ed613ac9be884b870e385a275c17f09a212fc72684b7097612c424b80c5017e01dc02c87390e6219b44258bfd15e213ac9c78e171be60e24178949526261eba275c17f1ac213ac1c481d31aa12bc63bc8777010a118c2488af097fb1dac70f92f5053e4b5418b8c2e95e31dac5fe86d717f5212e0bf84d1097e393424b80bb018a030c05f807700b2060c0c0884b0f8213ac9c78e171be60e24178928d1b9513ae0bf84d1097e393425b84971ab613ac6ac484b82fe134425f8e4d096e125c70f8e0109d70bc427547c1805e0e84231808d0f861f0445f88c5106a212c9de417f89a205fc06480d301aa032c06b8dcd290e01f4578949b291652a48db8dd11b924b841a58d88a9531704975834b1c05526e25884bb1cad2bc6268817f01a6032c06b948700fa03546e6943506ae032403483ef15e2175ca45946524ea11546eb847d0bea10baa45c06505ee031a578c4d1096e2bc2a43cd67236e3542a32c3ef0e721cc43b58d0f0cda51448db8dd51bba372434b9462a8a3398c73c8697042937366e691b71c6550d6a0991b71b964e3c6a854139ace4e3c710530d9c524e3c6b74d0f8e721cc4a554af182fe035c06580d50156134402c80c3018a12c425f94171cc638cc6b383a1271e38841ab8697042a084c462883327f9084e3f588051076084a10ac3ef0e721cc43b5948b1c0505fe268930d06ae085421c91fb096e175c0bf8d0f15e22664a54930b8eea1ddc261849f24ba4be6182945095e3020c26884b708b247ec2eb801f1bfa2bc49d3946495e3020c25b845523f610e40bc87790e721cc43b5925d0cda127c97c8e57010a46dc2739435039a504c5784d0f82fe134410a84b70bae1dd43bb84a90936343c9858305133251fca28d49b0dcd4c2e04184b708b2007c2eb8455274e1384a304d0f8106134425b85d708aa138473c417f89a2085425b85d70bba176c295808308b20eac1cd845508b647ec98682eb03ba01dc02c80b30f961f3c46188bf0f7e212441a87e3290e393c01a817f2946266471784cd25f20aac0474999810611641d5801f08aa1ddc17b944f018e038c8e5417f842a020c26884b708b20eac8fd85d708aa116c1cd85db0a564c34175807703ba016405987cb118621243e788bf106a521c72780350f9a23143d287bf0bba0844006817f099a4c2a10ac1dd09a2016410a84970bb6175c29585dd1a1e266472a92e11b3a03e40a687df11861fdc9fd93b31cde127c73191b703ea37529d9c30527654feea288d9c9333134498682151a1e125c2eb85dd06ae07743b584a5093210ec2208bfd13324feca3ad4ad1cf21f7c8db88c31bba1fdc0fa53fb860a5114184947493331dac4cd8999092e175ca5893a727f652ce1a58e12a9630dec3ba876b072e081c53754a986f61dd472b94a1a36e0e5aa3ac7750eee1b9c37584e71cae196438c53a78e721cc417d86e70dd637aca544d0f87de128424d92cf1cc651d49d34215a61a0bac0ee84d100ee016405987cd0f9e231445f87eb100a20ec3f182151a1e084c72a92e1097652846ce4d0f842a4c34175807703ba016405987cf117e1f8c3e588c31092134468694ad1cba528c687834b1caa4b846ce4e5d8bae177418293b30dd64754717865b1cb952b668685db0a5601649fd949981f205328eac2f70612511437386ed09a5343e2688d0d0bae177498682eb00ee077402c80b30f9e22fc3f187cd118a20143e588c310920d5c2e094a304220a5c21f834b27f6343ca2f86e10dda475427692eba5d6367aa2fc26504da4f52687c2fb1a1d4fee72f92e11b51343e686805901661f2c46188491a1e345c72f92e123570d2c6d44d178dce1c0437f826d1ce9343e68685d70bba1332686c4bb097e397a10ad30d05d601dc0ee805901661f3c45f88350f9a231441d88050fd60d5c26885c128be084c68b82150bb614ac1f888050fd601dc004800b0746061414b828f0b4a0de434891aa842b4c341758d0f018a019403b81dd00b202cc3e788bf106a1f2c46187b5285e4feca3d421386ae0bac0ee80770ed616442c693e10d2e111c14b899b0526116c35c8007041e085410982a5030a065c1bc808923523424686804d0149343ea2f930d05d601dc0ee805901661f34462883b100a1faca2a835705d6077403b85910b1a4f8434b8447052e0a4c35c80070422085410981851a1e4f8aa2fc4d10eea1ddca56949928be39bc25f83050dce4e9ca4dc6eb0cb61c62a2fd30d05d601dc0ee805901661f3c45f88350f9a231440287eb09a24f84a4d945ea93352b4a4c93e6a95b4c34175807703ba016405987cb1186212426894ad05ee517c73784bf0dce4e9c2eb86ed1cc652be2ee84d2a8bf019498682eb00ee077402c80b30f9e22fc41a87cd118a20143f587cb118621241ab84d10ed64f84a2f92c5277a0fc431f845b087e118c29593f913360a4c2ed82a5017612fc0508d6ea95b0fbc26887390e62526473784bf29570bec37386eb29531bfc3345499a61a0bac03b81dd00b2)))) (q (q (ReplayFast.packedGroup 6 0x1dc02c87790eea1ddc2ff84eb01660bac177944b1c1237cc6e4938f0bc612446ac8463189913ae25c80c50186126c0bf80590f9a1f3c46288bf0fd620d410a83f128f614ac31f86e30dfe1104268c4d10c8a38242998d8e89a339f42998da68883055c0ee80c5017e01dc3b5802701e60404151818b030e0d5ca02421583ba05fc03b80090742062c1ab944a82ff13440bf82150192034c06a80cb01ae35546e6948705f20e2403e8dd70962496a10ac441102a1bf4220937d042a13ac0bf8e411c5647ec9d993d7266e4f5237ec4410ed60bdc1c3830909d6085422086fd05ee511426885d7133205fc99b94a688831bf426884410fbe5182946c0f92801110694d84410d9208540bf8e4128ca47ec99b44418dfa085426884eb0bae176c0bf8e4d251a11048e287df8eea4b7a220c4d102fe13ac2ed85d70dfa4a3410a85dd0a5601dc6fc8e411c5635548fd92e11bda4c740e98e431b2e385c9ea844101f20844a0087df0fca230c45487f7101207bc0c08296a51b1de43ba8d0f05f62bbc29c86e70e02180a37ec21509d605fc37e928d1c9a127ca5588151c560b9c9ea54ab8dfa1dac17b838702fe13ac10a86fd251a393424f94a7a8364f52946c76b060a4ecc94653858ad6154237ec21509a213ac2eb85dd02fe1bf4726849f28ca4a6c5fe946925c2529c9c281db04ca363a9c2c6f3093e01dc02c9384a953212426954a79bea0d0c6c95465a79a4f5610a84d109d6176c295817f00ee01649cbce4125c2365c07c81db255702cc955814c8dfb1344275844f0986085437e91c58eea1ddc18386e70dd6470e38c866f0cb252149ea46fd82fe4712227c5db1a1e0bec20086ea842b134427585db0a5605fc03b8059042a113c37e91c31c9a20542548e2b1aaa0b9c0e980b30f961f3c46188bf0f6a20d4992c06b000a0fc28e1c17f060a1bac32d93251c5609fc72546fd889e0854275817f09a201dc02c86fd1c9a12a4a4a8bfd106a22fc3e780b303a6060c6e691c3236e09946e451c38e620fbc39c866d0eea1ddc70187150c9230ba37ec4eb07de085422793972386128426885d702fe1bf405e83071c8a390ca26c4e108a91bf61f787390e621b9c37586690dfa51829cbc7390e620b7c37386eb0cd21bf470182e31c654b561cd83a1293a398a8e1c44f042a0fbc26884eb0bb614ac03b8059238602cc3e788bf106a0fc41cd83a1293a4f9a8e1c17f09a2074c3ea83071aab39148db8dce8fab1ce439886e70dd61a0c334444f842a134427585d70bba176c295817f00ee016424d844f26fa354472688151c2e38ac17686f309a6213442888bf104e20d43ea83f50166060ca4b4d51860a470a227c49b042a134427585d70bba176c295817f00ee01644258e4d17fa35440c180b32626113a6a8c73107de1ce43368d5125a9212e02c91c3060e471210ac3ef09a213ac2eb85db02fe01dc02c876b042a266417b8d5515de519472692cf10960bb4a4880b3272e5132a48c76b03a60e1c6e75397874214ac02c87cf117e4e5a425d37d0ed6212aa32c2f70ef21dd4373870126c315ac3014d55842a0bdc26884eb0bae26640bf876b289a05fc02c84eb09a2176c29585d70bba085417b91c31c9a126c26180770ef21dd43b583a107e220c441a88c3117e21243e784d3099a10fc36a80b30306266ca45856b1aa9470e24d86e70dd61bb4178c63f238508561f784eb02fe134403b80591a1e3934254949105e2525441a88bf0f9e02cc0e9821515de37546e782f926c12bbe8db83891c8908560bf83ef09d6343c72684a900ee5244178805909a2525441a88bf0f9e02cc0be818303a620c446187bf02f21de43b5843928ca50d4042802f011a10fc10a8aef236e0732a4ac4a907de176c2958059292a0e6c1d0949d25ea0fd2a4ec08308b10bc616f82ed05e24f346f98e03010203c492dd25b018d525625494a6a92305fc1f784eb1a1e393425484d10bae17742ed852b00ee0164a4a844f29221924a4e8df905da0e2405981d31b91524602c84eb09a2176c29585d70bba05fc1f78d0f1c9a525422784a90e621ce4336807707ea4b5441881830302230c05987f7292152761f7876b25ea192404184591be600ac9b352d589524b548e1c3f52386134a227c4a907de1f2c3e788c3117e212441a84cd07e20fd422d839b089e4bd2a4ac17f07de13ac6878e4d09521cc439c866d09a2175c2ee85db0a5601dc02c83a107e220c441a88c3117e1fdc42487cf09a652540c18181016652461789490a92b1bb43678c2ea90b09946fe44eb818a1dac0bf84d1097613ac946c3871c8130ce1328e0289d703143b5817f09a212c4a42817f09a212fc72684b70962125c2e0807700b21dd43bb876b09d60bb49468715292a20547218d131c56163434b86f31866060c1aa80b30f96230c42484cf08c24bbaa4ac4d1097e12c43ba8777251a1c540bf8e4d09d60bb425b84bb092e01dc02c87390e621dac33693e70d2e4c4c0598183185e1b3c61953138f9e22fc41a87cb1186212402c83a1258a0fc4324852b1bea175437994aea51b05fc26884b7018a1daca26928d02fe134425f8e4d09d60bb425d84b10176031403b87750eee1dac34b9313185a1b3c619870f0d1a30d2989c7390e6218fc33192c50d0620cc18e88c5054a2014149528d89a212dc062817f0ed6) (q (ReplayFast.packedGroup 6 0x1e247398e2501e250ba323c1dd00ee016405987cd118a20ec40287eb02fe1dac73c934324ba03c41ab821127c211144c68189051e116c0448197054a028c6b741a5a79a00140bf87390e621dac3369421034a19244f48cd318320d5c3c486cd1c4a500466a41a58f9a231440287eb03ba05fc03b876b1a3a39e49a180f106ae084460d818903160a3c60c942b01ee03fc07e82a506f21ab432391a91b0a06949308d6e9a2f0bec37387011a2e380a9cbc005272e4f34a259421095e516e73987891cf1512e39c873107de19b49ae817f0ed6512c324837d1831512e0ee807700b202cc3e688c5107620143f5817f0ed63a0468e8e79268612b49f88357289308449f08c1b0312062c1479433888a1a4c34c85b101fe03f49f15397818a0774002807700b212e425984bd1cc6380c72b83a105de02cc3e788bf106a11041f9444f82c20552220c63f0c8a1b8c37f8e74800b001422084970936127c24c844f24b911062208df9000a05fc03b80592866176c2eb844f0a5617749e68e4d272e1ce439883ef264a1924336883119a6230c36694a8a86705fc03b84bb097e12dc7208e4d1c8619241d092c527a638164198539918a20ea220c00502fe110424b849b093e12646f8925c8883077400284c302fe01dc02c87790eea11042ed85d70a5637c49e680b30f9a1f3c46288bf0fd6201441d88350fc64c9470294ad2946019c8fd92e10a720d2ca1986030f4603b4a17c08105ea031a702c5db0a5605fc6f8807703ba016405987cf117e20d499287cd118a20ec40287eb0f96230c42485d70bba37f472f84cd08b6381472a93bd81061152702c17f00ee381423193f31ac64e3c70d532580b220e26f8c76b1a1e0bec0338deb1be2393e1ab898c88830774002817f00ee016425d84bf096e4f3405987cb0f9a1f3c46188c5117e212441d8835088237f47008e1307424c949de444180ee077402c80b30f9a231441d88050fd612fc25d84b702fe110472a8e4f1c0a1112220c07703ba016405987cd118a1fac3e588c30f6a05fc220940d86ae4f56a06818a888301dc0ee805901661f3c45f883526861e8c3249379258a5122002c441277e00141348df8a77f127424c92b4800b00149ea93bea80b03b4063540185ea0c629eac1dd02fe01dc02c876b1a1e0bec37386eb00ce1bb418c82691c1237cc175835701661f2c20088c3181a212473dc5c909a50c663b58081053e0c64063400b81da082a002c44102fe01dc02c80bf018a125c73d8e491a2639040ef91fb097a390c9e68e4d01661f2c3e688c3118a1efc3f5880510764f4c002800900160e941d3818b030e0ddc9ea8e1706b21a5c14884490d72117c8d453d58ed64e3c14f8d61054a118c04753d3a7e6111470b8463271e358273dc44102fe016473d93bf84d24d7292dc7cd118a20143f581dd00ee49749a193e124b54d7670493538f12384a92dc7cd118a20ec3f581dd092e02ec05f817f00ee49749a1844506ae116c22e84630312394c6b78197009e027a73dc1dd092e031405f80770ed612e425e8e551bfa0bbc05987cb0f9a230c46287bf0fd6201441d8e4f088a00149f08e1b271e0a7c6b182a5011d393e17780bb017e01dc22d845d08c6393c6b1938f009e386c9df80a09c0b077403b93e11c36097c9bc8de8888305fc03b80590e721cc41f7849b0882343c9e6866d1c0a39246fc8e4d03be19240598cd30f961f3c36688c3117e212441a84d30b9220e2702c3ef0882343c9e6849b02fe01dc0bc805903ba02cc3e687cf118a22fc3f58835107214ac70280ed1cf6020c22c801f0052031c17a815726a539ee3e788bf106a1f34462883b07de126c0bf807724b651ec73d92f50c921114992d3f308c64b7e6f9938f1ab139ee3e788bf106a126c0bf925b28f61f34462883b00ee3a047378e130a5a11143228e7b08ba3a0c20f8e52a4b70e849fb4e0589360fbc68787cf117e20d43e688c510761f2c46188490f6a362c702808308aa116422d839b099e1b3ca3d4e0589360fbc0bf8077285e51ec97a8649089638246e486cb24bd362e26187750ef217fc0bf876b1d0237749a185e327a520e61f783f107ea0e6c1d0949d25ea39ba220c49b07de05fc03b80590e721cc42208e491bf2077c41c8e4d279a19b432480b319a61f2c3e786cd118622fc424883509a617241fa4839818a126c0bf807700b212e472183a110724b1431f86450dc61bfc7254839906620d446288bf10761f3c22280b308c60ba4275cd61271e385a220c49b00ee01640ee84eb279a02cc3e587cd0f9e230c46288bf0f6a1fac41a8e050a56362c220883902b201ac002803128f636143248d768883030c0bf84409b1701dc0ee805901661f3446287eb018a02fc0bf817926a6516c9bc85331b16097c6c74e058f9e22fc41a87cb11861ed424d87df80b24c92275c1dd018a030c05f849b00ee01643b584eb0fbe14ac92d80b305d60bbc7048df30a6614b41518d8f1c0a009c0b08152a4b71f7c29584eb0972031424d83ef098601a43e687cf118a22fc3f58835042a51ec31f86e30dfe134441c8161086920e606181548fbf12e40ee80c5017e126c03b80590ed61bf405982eb05de512c6f983a1271e0a7c1f88d59054a20e4231935d27a11bf602c87cd0f9e231445f87eb106a08541f844eb8972077424d84c302fe) (ReplayFast.packedGroup 6 0x39e48d9828f27e20de435686991a2e111210ac0770ed612e42598e631c8a346471083a105d60d5c0598c1b0f9a1a4c34c88c50fd6201441d818b251a06220bdc00505ee01940bf80770ed60e9c10a81dd03b652441c480ed1be2365c06385db0a8a01f4041898d1c823584721817b0f81085600282f70ed60e1c10a428d8bb64e142eb4215874e001417b806502fe01dc02c8215283602cc3e587cf118622fc42487e3051a0e9472e8e4d1c9239048fd8deb16e72dcc7214e5d85ee4df4032817f0ed635f42ed85d7295a266472883571836263434b8deb1ca9394629580591c361514a4c8d909afb1dac72d8e251d0247ec1ab93c51cd10e969d98e5d1cb50a3603b8059074e001417b8215283602cc3e688c510761f2c461884926fa05fc3b58d7d051a0e926bec3a7000a0bdc9be806502fe1dac9d991d51c82386c2f183571ba22634a024215874e00149be817f00ee016410a8d7d281602cc3e688c5107637a470b8e4d1c921ee42eb89991c8537a63e788bf106a1f34462883b0fd600149be817f00ee01646c585db0bae14ac4cc83f126860024a1b4d8b82fe01dc7408e251ca21ee47344d7d87de001417b937d0dce1bfc6a88d7d1c91354602c85db0bae14ac2ee8d509afb130c0bf80690ed63894a3e83571bd239a210ac3a7000a0bdc9be806502fe01dc02c8215281602cc3e688c510760a3470b8e4d0f72390c04193ec851b0e9c00282f726fa01940bf81790ed60a3407680c7131a1e249ca428d8b821e246c54215874e130c00282f726fa01940bf807700b21de43bb86e70dda0a3410a8dcf01da031c03e80831ac21244721837f88c6269210ac5c1042a4f92146c00505ee0e9c375863f0dce1bfc376937d00ca05fc03b80590ed60a3407680c7010626340d2837f01650a362e083ef098605fc03b805900d21de43ba876b0bfe35f41468dcb01660d5c0d28de9931a4faa6bec5e324be27949f443a7800a0bdc3b58387074d1ee61d093f288c31dac60b85c91819112618b80a0874f1ee41d381dd1be212ec72043a78f7200149be8de9281605fc03b80590ed602cc3e688c5107635f41d2cd131c2e390472691fb1c861a5c9e98c1b08920e941d3835906aa117c23091a89afb00149be8de9281601dc02c80b30f72130c0bf87750eee1dac92d878916320d5c60d86970d9a1b5c60e8c190e1e197472d84b71ca92c6671284bb1c351ee66f4800505ee4df40bf807700b21dac9a381dd292237c470b8e4d096e390c1d0869727a6306c41e817b117e1f0458c87b91ac207046be93c3806201aa9a3c00526fa37a4a05817f00ee016405993470f9a231441d93c31c92393425b8e4307424f4a9e1c00526fa37a4a05807700b202cc3e788bf106a1f3446287eb268e0bdc032817f272e0d5c0c5800927f94e5e9be8e25096e4d0e3e788bf106a1f2c461884926fa4d0ca528e1ea68f37a400282f700ca01dc9a393970c7e094c10b82751bcd4e5e02c80b30f9e22fc41a87cb11861ed4a16534780ee016405987cd118a1fac3e588c30f6a05fca0692d98f124d0a6f4c00526fa05fc03b80590ed612fc25c84bd1be237a47208d151c3639541ab82eb183602cc34986990f9a23143f58805107606240c593e1251b11142d8800701fe03f49f1828e9be307740ef8e489bd301dc02c8de90166001417b8df105d64b6437186ff25194b66175865b251b0a047254df1800a4df417b928d0dc61bfc6f8421589861de43ba81e70bc617fc10a528da6fa196c6f8c2811c4d37a625c84bf000a0bdc3e581a5118618fc42486e30dda1bfc26992d909721f3c45f883500b21e8c72183a11ac717241f847a38b921bf2146cdcf05d6372a10ac76b182e3324146837f1c2d06963e788bf106a1f3446287eb258a51ec10a8e42800b1dac9cf817f000a069472280f10f46125c41c933706224f3a3d1c005034a3914078817f00ee01643d18e491aaa12c40e988390bb64f34188852b016639043e792e1117e365c3f1928c8f4700140d28e4501e2344c6fc817f00ee01643b581df0f4620e49e68e4d01661f3446287eb100a20ec1888e4100ce47ec7218b73018e0bd470b82110d2e4fcc60d8291089200241d283a706b20d5435c81871a2f16c48d44b7381024f0c4f743119c9a37e439c87310ed60fbc324866d13d227b46698c19018e1b3417a8cd51c2e0c441458b7290730bec9a347a3800a06947228df900ee016425684af0966390c72093cd0c8f39341d0864925950696002817f03ba069424b86470bae37c42ee87a30e0247ec970941f28ea0d2c97f4701892e175c96787011cad1e8e24b85d707de12a49678e790e03020ca2646478c8e12ac74084a9094a4f74a104647892e343c17d86e723f61c0473984a31cc506960ee800502fe01dc02c81a50c8e37c49e680b30f9e22fc41a87e30f465254a5181a5000a191c0ee807700b205fc6f893cd01661f3c45f88350fc61e8ca4a87cb11861fdc2eb85dd0b820d2c97591b710724b840fa8d88907337440f7825f032e066c6f492e71ac51e8e2ed852b00b220e4a56464782fe1ce4398876b017e031425884bb097e12dca0b949b1c06398c336864919a61a5c36687a319aa0c5c14f41a5800a4e5c68b935d03ba01dc02c8005272e345c9e680b302fe1dac0d283ef23f6191ca2583572762306aa25c0672803))) (q (ReplayFast.packedGroup 6 0x2417883a305c607740ed8df11c8222e695d8d9685c7002426182f10d2a130c00482f100ee016417280b30f961f3446188c50f6a1fac45c835705c522e600284c300120bc41d194771bda51a21d1c4bd29090bc6364800502fe01dc02c87750eee1dac7158e2f1a2207748fd84bd1bda38c49d98e1526fe37d49e58c1b28be02cc34c86e118321f3438c88c50cde192c3f588950316232c07f80fd11710026261800502fe1ce439887750eee0fbc004871505e22054921866d13322ff46fa86490d9a334a178c4c3000a1dd43bb80090e2a0e8c0bf805919b24df45778d1303ba37c472685db0bae1bcc4cc852b0bba0bc2689c00919b24df4a05817f000a130c3ba87770e2a2bbc1d1807700b202cc3e587cd11862314424883b1a26393470b86f30f7227c426794071c85344e0048cd926fa502c03b805901661f3446288050fd61f2c461884902fe001426187750eee1c5457783a31a260d5c66a4d139c521bcc26987890bba175c7124cd9898600143ba877700121c541d183ef02fe01dc02c87390e624f343368cd90166077472689991c5533661f787310e7219b426187750eee1c543e788bf106a4c9429585db1096362c4ccc6f317f9212e7158701a7be38f2004c3a3098600143ba877700120c1c98b4009800a130c1d186fd001207746f885db0bae14ac2ee884a8dfb1dd43bb92f88013001403b805900124ed405987cb0f9a230c46287b50fd6069417183570d2b09946fc42e382fe01dc02c93d4834b01dc02c8005276a02cc3e688c50fd61f2c46187b5050a05fc9bf93d48013001400481a527960b8c6fc41a580120e8c03b8059016651dca2c830127760692004c0051c563854a2c83012582002471b43a3898600140bf87750eee1c049be86fd102a1c5457783a303ba37c47268e17096e1bcc348ce430d2e33621d1c17f000a1c049be86fd102a130c3ba87770e2a2bbca05807700b202cc3e587cd0f9e230c46288bf10921fac4028835133233541ab835906aa393468986f319b2134c26786950d221b5c2d4947b074646a266ac17f00ee1dac0c58c1d000e0c2c1474aef8ed64dfc71e8c1b0d9a30724ccc4c30eea1ddc38a8e171c2a38a43798cd90f121b5c71292c5096e387a37ec0c50ed612fc37e83871be11bf6062876b070e1bf23d1ce370a66364a37ec4b9097e1c0405d80c5018602fc261800502fe01dc02c87750eee1bf49da80b30f961f340d288c3118a18fc42487eb0dc64fe4376871909a6133c22d87a31cd2392423183571ad606240cb809e8f47177c3d18e471c86117420f8e3e8dfb12e425f870126fa0314261800502fe01dc02c87750eee385c7128e151c3e0b941d080b30f9a069437e88c50c7e14b441d86e31c46111438c845d083e3862380c3ef098600140bf87390e621dd43bb8aef0e2a19b438081dd03be39345fe86f31bea38dc4cc8649096e334c34b93e697fb336436b8cd48e0303143b58387000a2bbc3d48701050a01dc02c80b307de1cc439c866d09861dd43bb871502fe2ff468e82651c1237e470984b706ae4c4c97a8c2e9a3b0fbc39887390cda1dac6fa937f1c7a192460c4bfd800a2ff413293531bf12ff671587891c791ea69e68bfd24851c0600280c5017e1dac2618aef28f20a8c01583ef00ee016405987cb118621243808d1d09821ea46c5c2651c25347622b845b099e1bcca444aef800a12fc57781df29012bbe25f80052902001457782851a3a4c741748df49a3b2bbc06284b9000a345ca2a807700b202cc3e788bf106a1f34462883b0f96230c424817f07424b1422583f10c7e14ac37187ad0dda0a2c26985dd08c1345e1348df495df1dac06280bf000a01dca3c82a304322bbc68b82e32631345e06280050e012bbe06280bf0ed651e414f82a50972016405987cf117e20d44cc87ad0c7e09949628e0093330314380cdf50db7097c6f24009800a01dc02c93cb01661f2c0d286fd118618fc42486e30dda39ea002c17f06120014032937d05ee002424b817b13325074a2284ab0e02393425283a701e2031c36d89ee8e0312ac0bf876b1afa0d5c380898d1bd526660bd849705ee0fbc25084a7074e513c41c92ce874f39cc73189990bad05ee24b849b093e12649df925d0bae4ecc4cc8e548013001417b817b00120774a48838915de37c2004c00505ee1dac1c3800902f6001417b937d00ca0c240bf807700b20e94a22941b01661f3c45f87e316e6397468b83a696e7391472680f1289e2dcc0634d178ed6345a1d3d3c71c510e96a4d83a5074e34643c48d7c9a3339142578e40874f0e9473c84af1cbd0e9625984bd1cad002600282f70ed60e1c0bd800505ee4df40bf807700b200241d3940b01661f34462883b074a37a403b800526fa0bdc0bd8009074e01940bf876b25b2345e1ab898d0f12031c0788e78874f0c2402c86e70dd620e4a1d863f1c8a4b5417592ca801305ec002937d00ee01640048215281602cc1d38e45096239221d3c7cd118a20ec0bd8215000a4df40bf8077272e362c25884b7282e1ee47314215897e12cc739400982f6001417b937d02fe01dc02c8215281602cc3e688c5107600241d2ce171c8a3934a2787b91c85002603b805901661f34462883b100a1fac0bd800505ee01940bf876b25b20d5c60d93ff031606243c48e530012001c07f80fd1a3a) (q (ReplayFast.packedGroup 6 0x3702220c005097e0bc425e84b9092e030c05f817b05d601e49a482fb00b21dac05987cf117e1f8c2208a671172370410a9267032a110c6cf4a67800a1dac6dd8999832a009c9a848b9800a01643b583a31b7e39a493381951b3a110e07993ee888305ec03c82eb000a12fc178849700b202cc3e688c50f4a12f425c80bf26920bec22187b91c061104731444380f200146b980590ed636ec6fe8e55032a084422180f3020600340188d7e8f73001425f82f10972125c1d182e39b7e380493382e282f74d2417d80050ef21dac45c87b926fa38846d9817b00fe4a140ca81031332522c4f4c0e301da07424ccc0051b66499c6c8876b00fe06540818d79006235cc02c84b9097e12f436d8e251072262e221806b8a6601ac1f892910f690e9e002876b1b6e385c03f83a68f730bec3dc8d0f0dce019c18c92f68f7322e417d8005017e12e425f84bd0f7220e436d82f105de110245cc0cb01ae504a220c07b092e0bec002805901661f3c45f88350746370410a844124ce4b0c6cf4839800a1dac6dd83a71c351ee6002876b1b5e0e9c6f946db800a1dac6df8e1f074f4afc0ca43a3800a35cc21f81a485e307840f28da124ce370a0d2c07b00b205fc059863f0f961b8c46186ed28dd05fe02c807b0f5e4b12002c00501aa05fc178929b02ff001406b80d501a6069436d807702fe001405583a7034a22e472680d710720bdc0328b731a32035406583a3289e390c3dc883d117e20d40698d5528220e8434b8e491b9e016455183f102c214b472348b982fe001406a80cb01ae06941d1883905ee513c1d380c90ed60d5c60d898d291612c49d8817f000a035406580d7034a0e8c06488390ed62634a4584b101a6377474084af096205fc3b58a67269e13742304839874e05fc00280d50196035c0d283a3107235847268df924ea390c34b884b034a05fc00280d50196035c1d1826d081e392a425cdf91c9a1ce4398866d1c8219246694839874e0a140bf800501aa032c06b81a50746034c3b58357183620e41f791fb10961e2434b8d7d236e3752425c839034a384c0bf800501aa032c06b81a5074609b42078e8290731dac0bf83a706ae069439c87310cda30640d2817f0ed6306c36b9250874f001406a80d7034a034c1d386db9b9a212a1d3c0050196035c0d280d3286a13aca23800501964b7c06980d7286a0694986817f074e1b6ca2594208db71ce439883ef0c9219b44f49400874f05fc00280d50196035c0d283a30e721cc4257866d2842192466986cd09be2ff21d1c7390e621dac7198e451cf2504c1ab8789183639cc34b86d71cc630648fd84b7074e19b20d2c1a5096620e499841a5800a035c06580d5019205fc3b58e331c8a359ca0982fb06ae01f44c580c7097e12f410a800501ae034c6eb817f0ef21dd43b58a67269e11842c285f88013391419f8e02800b00140d283a30012490c40a86db04ca4bfa004c3a3034a00140348775060e0024994947f073246dc94c8e31094638da004c0050012069424b8e330dfa30ca3d4c77529423a0236dd2b91c79069613d81a48d2b09fc7074691a602384a22fc1dd03a635546f843a3800a4cc20d2c005034a0bc640a8d16834b00240028e3302fe01dc02c8e2b03ba0bc471e82f301661f3446287eb100a20ec0d28e2f256e0e8c9be94311c290e8e2578e2b1c7a0e8c6fa41a5800a38ac0ee807700b20bc471e82f301661f3c45f88350012069471e8e33109612c4a4a42f1800a38ac0ee82f1034b4df40d242f18012001471984b31c560774688817f00ee01643b593cb1bea02cc3e688c50fd6201441d82f11c5e4adc6f68e1526fe5122178c0051c5607740048e3307de514c0d2c1a51c29002600284c30012125c24d849f09324efc92e930b238a4adc17891fb25c24fec72142f189365212171c34b1b39002613d8009000a0b8c1788815248651a43d4807702f201646fa845f0166077c95292e11c6d117e3e688c51076117c70a82ff0db5117e8fd8e3102fe01dc9f9839f04da38b42048e3885e3130c00287750eee0b8c38a800902fe01dc02c876b05e2266422f937d28161a440ee80b30f9e22fc3f186950de61e2460e8d7d06ae39442ed469585c6117c9be940b00ee01640bf8009098600143ba87770e2a0bc434881dd01661f3446288050fd605e466a445f93320bc426180050eea1ddc1718715001205fc22f869503ba076c45c8df08d2b0bc434a82e3279a01dc02c80b30f9e22fc3f182f100122bbc3c4826529463822577c2e31b160bc24ccc2f1098600143ba877705c61c54004817f13324df4a05869103ba2bba348ce4d1c82385c37991fb0d212bbe03b805901661f3446288050fd64df426180050eea1ddc1718715001205fc0bc8aef097635f43c48cd59c524e5466a4aef8ed6397c70d86f306ae30724ccc2f10d2a05fc00482e3098600143ba87770e2a117c25d826526b9117e39c87311cbe19b44cc42f1898600143ba877705c61c54004817f1c5638bc71e8aef01024d5c6fa82f107474f7c2ed854527410bc600284bb27bd0b8e00484c3000a0b8c13d8e2f097a4ecc8e242e38012130c002817f00ee01643b582f105c64df437e93d7097e12e425e8df11a2a39547208e1b01660d5c3e68c1b118a1a4c34c87eb100a20ec9f0818b088a001c07f80fd08be51cc14742e38986) (ReplayFast.packedGroup 6 0xb8e00282599b6a09946d7417f87de1f52035c0330ed602fc06180c5097a01ac0ca802702fe38bc13282511bf905fe019876b018a02fc0358195004e0a8c1728103000a12fc17884b3018605fc12c863f0cb60b8a172d3b527ae3852171c6db1cea09fc7194215888601640d2d3c31af105fe01984b328c24f9c1d0849700664f2c00284bf05e212cc22180590ed6031405f806b032a009c15192670206346c03c80b30f9e22fc41a87310e7612f42aa92851ae61dd436d87b9034a0fc431f84630f461eb41cb828b254208042308d6a80d7001425f82f10966110c25e84970176031405f80591b6a36fc6e08dbb05ca01ec0d2817f08b61174231863f1b72353c02780a1054a1eb2019c0051ae601643b5806b006636dc99f8e4d00fe06549978029042a01e417686971c86116424b84ad096e110c72481e32699085601983a705ea385a019c06b0ef21ddc019821526fa0bdc45c8cd902f6130c041845508b2520ca454215806600143b582e3042a020c8fd84591b7600a40ca421585c601ac01980051ae6085493388b905ea1344619837f1c3d0e8e3c492b486ff499c0028d730d2e346a10ac0051b76371c0bd806701020bd46f5821485c701ac019800500b21dac17185db0a560dfc21c808308aa116422d802b00520e6c1d592491b72371c6d792f1006a12a41fb88311066230c462882b0f4a0f2c1e49367000a35cc35486091a1601649548db304220034136825f068a13f4974437f80660b8c2ed85d707de01ac398873b0746499c9c242e380d600cc002837f01061164014924905c50dfe0358033000a35cc1bf88b905ea50249d88ca7a4ce134245cc7790ed622e20bdc00527e900ce0198ca7018a030c035937d02f633660028d731b82371ca279326994f00cc6538cd5818a02fc0028d730ed612c4a0b84b71b82398c0ca8697004e0a8c7104ca780d600cc0628ca7289e516a653c06b018a02fc3b583a324ce065401388398546329a1d1c0051ae6371c6d793c9264d00ce06180bf00d600143b583a310720bc466a937d275a26640194cd5800a0e8c41c82f100d64f3466a4839818a030c05f80051ae634346f584b710721a5c72a4cd5818a02fc3b5803324ce065401382a3194e47ec6fe834b1b31329e0028d731a361344619c69727f500ce06b8497018a02fc0028d7300b21dac6dd8dc723f64c9c6df9379271e0a7c03d8dad1a9e0a94059803308c64b6c04746db81ae125c06280bf00b205fc36d8c1d9b022dce03c803126990e8e03583a30122030c0bdc76b017e2662048c76b018a02fc0ca80270546499c0028d73012212dc0bd8a6783c236a46ce86918d2e36420bdd3ad000a35cc0bd84490d2219248d5417b81ae125c0bf93fa8123499c39883ef0e7219b43b580c5017e065401382a3275a00a4942819701ae130c24b80051ae6016439d82f10982155422b845b13d205eca14807901661f2c46187bf1092133c26685dd0bc61184145809114ce1b2c577cddd254235ba533c5c9194d27a6704834b1b4105ee9d680d7000a35cc02c817b089201e405987cb0f9e230c45f8849106a50fc268d4b31b51112671486491be505ee9d680d700b2509c03c817a874700146b98dc707464df422443a3800a371c6b98daf074611269938441896e08521d1c00527910dfe00282e39b8e08563c48dc282f702cc3e587cf118622fc4248835280501ae00287790ed60bec9a4844302f636dc03f9285032a006c08183a3000a4cfc6db932f00b2125c25c84bf097a390c7248e41074201aa0bdd34905f600143bc876b042a27a410a817b269200141bf844105f60b8c373444185f608543738d0f00ce484a1bfc7790eee01fc03e80831a9e12441bf8dbe85c70194909421582f64d2400287310ed61cec25f84bd08920b8c6e0821524ce11046cf4449800a12f406180bf1b76499c6cc8a67069637f2171c005097e12f425c817b0e621dac39d82e31b7e39a49338d9d08831554299837d18190b8e171937d000a12fc1788497018602fc9a4844305f601643b5844124ce065401380f304b218fc962817f106e0bac4548e251b221f949f7444185c64df400284bf05e2125c05d80bf2692110c17d8db305d606940bf845b08ba118c31f8db91a9e1b8c027844885c7001425c82e3000a12fc1788497017e0bec3b5844124ce065401382a309a20bac4c5c2ef1be513461d0807b2692110c17d805902fe02cc31f87cf0dc622fc37f883509a20fc2220c005097e0bc424b934908860bec6d782ef02fe18fc32286e30dfe37120bdd34908860bec00287790ed605ec6db807f250a065400d81030746001499f8db7265e35cc02c8497097212fc25e8e431c92262c720417ba692110c17d80050ef21dac220817b13d3370445cc07f250a065400d8103074727a4063417ba692110c22080050ef21dac1d1817b276636ec03f9285032a522c08189e882f70bec9a4844308821b9c37f800502f601fc6d7826d1b8905ee9a484430882343c8fd806707460bec373817b05d601e40028059274e0bc49df80b30f96230c42494550dda4d2422180051ae610fc26743a385f64d2422184410dce1bb4375863f02f60bac03c800500b20fbc24d8d0f1aa20bc405983a30f961f3c46188bf109220d4a3384cf1b8639a422d807f08a9110e00280d30196035c6eb8d672542))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee03180d5255200146968e1f1be601740bd8e29094a09640af8215034a0a3470f4215800a34b40af8e1f1c5212946f9805d00c6035410a81a5816650a48db81a51c41096670f817b1c5212946f9805d000a34b4074806301aa4aa43bc8dcb04b20a3405980cd01b6356c710807d00864f1c71285d709c2027c172c1cb05c7056c038428d9c5212946f9805d0f9e22fc41a942925c2176c70d852b074211241fb42599b96387c71484a51be6017406a82150166036c71084b1278e389210ace29094a37cc02e87cf117e20d49e38b19074211241f9417b800a34b4074806305f64cec0af817b1a1e1bac06380210802054a0bdce1f2692388424c8df300ba001469680d5255212fc25e817b016606960688d5b02ff010c987417b9c3e386c1d08db31c4a163c24c80051a5a4aa43e688c51076111422e84631c32356c024930e81ab035417582e91bf103564c58e16815b0a3c0038211031638042c78e08812303141c3406b91521f72019c4bf1a1d00160198815000a020c3b58091032a00a422c80c501590016019876b25a600146b9806b006602b417f830702fe490ca3c869728d902b63b5838700650246171806ba53600ce00280590ed600cc0358db71c564cfc03f9267032a1b6c013802901e6024472191fb08b2115c72080c5092e12e425684b708b60e9c151940b1c9a392403c81e304b202ca048c00500d636dc3b5807f032a006c0138d73012237e49be8e170d2e464c72640918066377c035c033000a0164035808323f602449be82e5015a035405380af03ae0bc425b85db0bae527422a87a30a560e6c22d92671b6a36ec6e38dab0bee0fc46e088312382085206ad1fb010610e4002876b01aa49746dd81950052116425b83a281ab020c02c876b034a03540ca86db005203cc081845908ae125c25684b708b61c040bd8259016601e403a8d911c4a356c95089cc84b301643e587cf118622fc42487e3042a367c9f78e72842b1bcc267417b80b238a45b98d8481ab001402c8db51b0e4aa46e380d5095202cc3e788bf106a05eca4e839b07e214ac29985db1b850696002805924ce36d49548dc701aa12a405987cb11861ed40bd949d07564ebc6dc417b800a11046e340ad80ca12e4182946b0df90246019806b23f610e40489485256d0246019806b015a020c3b582e3032a00a422c8091095a12dca2d40ad800a12e4a4e802924920962035c0051ae601ac10a937d02f6499c533806b042a4df40bd876b00fe065408180330db64eb405680590eea06946c08e1f006201e414680b3092e4c2c2558e63294239a2146c05924c90696035821526fa05ec3b5807f032a040c01986db275a01643ba807b034a02cc25184a509323a04a508e78834b00146b9937d00b21f2c46187b5051a1a5c0d2428d8f96230c3da80592786361210ac0ad00d600cc00287790eea1ddc1719267250a08540f081d705e2364c6d48d991b3a362425d85d7236e4a840fd87151b3e12446a686f308c629fa10ac033015a0854a3692b6842b01ac9e6803305c6085414684a3094a12643d48e78851b4cd4152807b250a065c36d926700b202cc3e588c30f7e0a34132932d011635641649318851b364c1a58df4842b0dfc65340ad80d600cc0028d73015a4df40bd92670db6299c0bd876b00fe065408193ad07de4b3c02c828d042a307470f42158ed601fc0ca80f324ce4eb40028d7300b201ec22180b30f9e22fc3f18215293e176a10ad3ad00b201ec05987cb11861fdc3da80051ae61dac03f819502064a140cb84b119aa08543e0869703da2bba146c17b0ed601fc0ca80f324ce0fbc96780051ae60164146807b01661f3c45f87e30886134434b94430299134602c93ef1c49110e3488da8851b016470f8d9d1cd201e429992aa82ff38c470a86971c7902b61f7806b006600141719267015a0bc43d1809119a902b6019806b05c61dac03f8195004e1cc493383ef0e7602b4146806b279a00cc171807f24ce1b6c3b58195004e03cc05683ef259e01640bf80b30f9e22fc3f187ad09f905fe39d873107de155439c866d00f639bc6ce8e6925ea14cc4e940ad8ed6031441c406b806600143b5806b02fe02b403286fd060a4ecc6dd807f250a06540638103088502b60bf806b00661dac171807f24ce4a140ca81970036040c26883010d2a02b40f081d71b2635c46c88d8900624a846a682ab26ed1a56019806b02fe0b8c03f9267250a1b6c3b581950036040c268830101e64f2c02c86950bb614ac3d68df31b1e380403c814d0fca22a43e880b300661dd424c94a128c11a56019806b02fe0b8c03f92670ed6065400d80290f5a37d46fe87b90cb21a523d6c03305c6499c13287ac8f731b8439887750eee1cec202854f0826103438c47ad80664e82268c7750eee1bac37380c72386110e3bc84d082ff01ac01987790ed6110c03f9285032a006c081817f0dfa0c1406384d181de03940e8417f80d60fbc22192670f4600cc36d817f060213449f347a3800a1cc439d81e103ae0bc46c485db0bae17d42a846db81a6035495e8d5e89a30e84250807b27961dac03f819501e6499c02c80b30f9a1f3c46288bf0f4a1f8ca3c84d109fb363c97e814c89a31dac03f8195020603cc02c8211001a00c41328d7a888701ac01980051b6a110c18286eb0cb609fc6e244438066) (q (ReplayFast.packedGroup 6 0x1bbc5fe40d580120a1404784eb26f2379c01c8df900ba00cc99b8e4d1c8601dc9e6876b01020bd4151820d1c820e8432480d51b2e03e40ed800d0f4a23143e6883301664b0c06880cd1aaa392206acdf90066393472086490e621ce433680051a62002414284eb1c861dac04082f50546009c00e938f0ef21ddc146831102a21244722815b02be118c0e78d4b15f5023e03b80330ed6002404082f50546007414f82a5271e4de40ee808f07de37ac0bd80f301d2055406383ff082e03541d18e6e81ab1dd43bb870f05ca52cc06a834b17fa380c3778e0e81e700140798d3a82f703c425780c682ab0024040876b05ea0a8c00e80270eea0c62079c0051a921294695805d0425023e0ee807700661dac004808105ea0a8c00e817b01e60c449fd938f01020bd43b5829f054a0a8c39887390cda4b1c1068285011e062c1a58d9f1a9a0df4578408f80ee36a473c930d2772397c07c808e81e700cc9fb876b0012020417a82a3003a4de49c7829f054a00cc03b81dd02aa03a439880c709821cec0bd855501aa46641be80f282ab4b3c96380051a76084c188815482f700cc96792c70ed6002404082f50546009c00e829f054a4e3c9bc877502f60c44147831982a2057c1ca431181e20bc625880c682f700cc3b5800901020bd4151828d02ab00146a487891a8100ce3b5800901020bd4151800502aa12fc25e80331b6e348c6d7828d02f500ce0048155097a12fc3bb8779271e4d24248876b01020bd41518285000a1cc439d80331a62390c72284eb1c92390414684630b1e365c2aa8533188d05563b5808105ea0a8c00e83190dcd00ce03b81552692002404082f50ed60a7c15282a3271e4de414292c700665104147828d27f600cc3988d0f01764b1c03b87770ef24e3c9a484910ed6020417a82a3041a007400a829f054a4de4142873905ca03e4178858f062e1b8c0388669268a108c1a581cf1aee37ec96f8e03033e11a457a42f19ce6396c6f78d6b011f0e8401c846301a2023c00694190f850b963bb877909221daca128d9f1a9a118c1be8bf4851f00141098d3a851b009c00e87310e7605440ab81630a95084e0028d2b1a7a349c68f82ef0072118c0688183a71a023a004c7390e621dac004815527ea07740ed8df11c8637e470b8e4d1b2e4b8434b866d1c82212c3248183185905561098db703c20bc40aa8d86842707740ed8df11b2e05569708032801300240aa833f03170d046c7417f800a34ac1a58d2082f70d2c6c341559bf20d0c6cb40f388c227a206ac58f284a0d2c704400982f600249fa818b015a05ec00493f501e605fc97083ef031603540aa8e43282a393434b84111c92373c3bc87750bfe39142f18cc882ab4b841f793f5255205541d1835725c20fbc0a3876b094a1a5c4cb8c1b0b1e084c6ed88c50f9a02cc06d841125d5055697083ef2846104474087790eea05520bfc18b02fe02b60af8063015905fe39887390cda062c07480630ef21dac0bf8e431bf2390472683110c921a5c6168181164e4b44172417f8e621ce433687790eea0d5c0bf8e011caa39bc3248789185e39a42eb85db0a760856276860282ff0d5c39887390cda1de43ba876b02fe175c2ed853b0c0610a410a8697185a4bec6fe86411c1d085639887390cda1dac7098e5f1d06191460c8c2d087e13845fd417f86ae05fc34b8789291d05fe39887390cda1de43ba8e5f1d02163c146842902ab17fc1fb8e7881e700240bd818b01e605541fe818b02aa018c1bf85d102fd03ce0798d651c8503ce00492a902f6062c1d292e1258e12c42e0849701aa03cc6fc8e41042a191a079d2c7092e02ec0a3876b06ae0a3c0798c1b0d2e377406d80b30f9a23143f5880528560622147d45125d503ce1ab87310e7219b496384970ed603cc34b8213185a23143e680b301b637243248dd081e7125c05d80631c26377410880db01661f3446287eb100a0a3c1529263030a03cc07b8d8502b605421d2c37f07de12bc1d387750ef217fc24b80d5074a39247048e811bb639cc6be805d01b64e2410943a58b1e0e941fb8dcf1c9a178c34b8cc887ef1dac1ab8789182e178c6ee437f8982130c214837f074f4fdc721437f86fe392474083570d2e523a1bfc7310e7219b42c783a5051a212c34b8e4c851b1dac1ab87891832384c3228e828317001439c87310ed634ac6988d3b1a920d5c34b8c1b237a4b8433694631a6900260bd8063000a0bec99d80ed0012343c37580c725c20a340c58d22851b10040aa418b800a1dac8de8e4f1a61002699d8063000a00240c58d22801312fc99d828d0012392419f8e08851b018c0028d3b0317057c056c15100264a7a004c497267605ec03180d52552163c00488c5106621dc05681550a56173c2ee817fa39e4b4494f415582be03f60318154815b163c25e92c7097e125c9a48063000a1de43ba876b1a6234d41ab83a11ac6305c2e785f90a56113a004c58f097a12fc24b934900c620ec146815f0012391472083a1088a118c0bf8d608013125c25f828d107620143f5858f01da4d243b5835727c200240568c1b0316062422282a50d5a1a6407f80fd032e16c41bc846325ae34248d4428d907620143f5858f000a34ac6988d0704220d5c9f08297015a062ca19818884b3398c06d8dd4842b391406d8dce834b001469280db1a79) (ReplayFast.packedGroup 6 0x19c0bd489780ea4f42449c74d2391189e3a486268c531d24314418580ee061214ac07905290a4603c8290830f01dc0c343f380be0fca045c0750115111e03d844687e3017c1f843f580be0fd20c4c0770311053602d814c888b01ec222408d80ea0232446c4c92311146e3a5851a8a331d2c28c45178e96145a14bc079052d112e03d844a8a2b1d2c28a462b8e9218aa311c7490c4518963a4862489331d3424c421380c6084a445c8c111752216460889690bf230442f481991822062441c8c1111520d64658834901f232c40747a7917e1e9a432c8bf10c91f6e45f87da9053230c9ed47a191861e82412c8291049204e41488128feb20a43fa487b910a220a439c88510e5216e442885a908f221442347f3910a1fca43cc8b3114521de4598898908b22cc4224869916622323d5c8d70f55219e46b889c90a3235c4494827904e21ea425c82710d121264138850907722a443347fd91521ff2416c8c510591dce4698772907323443b9483591921dca418c8c70ee520464678772901723343b94725917a1c923d5c8b70e4900363d5800c8f4f1e9c00647a18f420032402c06526a11fc6030929e8fdf1d5491d47eb8eae48fa3f4c081241d1f963ca921a8ed31d343b447e38e9a475a3eec05123f91f563a691d8814b01f405240a180fa028231bc74f0c6d0cde3a9833684a3019412844538106114a22bc08308ad0956032825484a70194129425780ca095a151c08105450a76040829c85430204150436d8ed60db23b0c74d0ec1148e3a8852282a3018c0a8415780c6055a04fc07d013d027603e809c814701f4051415380c6054a31ac74f0c6918f63a7863c8c731d3c31c463b8e9e18ea294c7510a5114963a885248a431d4429045278ea2149a19ac75306690ce63a983388ec71d343b147678e9a1d9a1b9c76b06e50dbe3b5836e86d71dac1b547d180fe46520c7c07f031d064e03f819285cb10e4172417f810205fa3e7c00526051f363aa921c8f971d4c8f747c780ca463a3e0c0051a911ee60028d408f5b001469e47a9800a34ea3d2c0051a691e8e0028d328ecb00146974729800a34b2380c0051a551bf60028d248db700146904699800a347a34ac0051a451a460028d308c8f00146a340b38892037c03e903f01f2076c02d90d1218e0b8403c840502d643e413e90fd0886105c05990f10f9e14c4990444380c2125c063830721fe127c25484428c43018c021929e8b233a840cf8e8e89a3018c0ac927e88931124268833321a113f6459881089d7113c0f644d188920ccc22483a289571e7c8cf446180c6057c0a8444988c21122252c6c505ad12662b887570ec11186056839088b311640cd81991e8111667b2819f1f55115603c8357052e202c43c87c7074e000404543a780f207741ab83a70309113e03c87fd0ff222a446288090fd64f62224c31921be098c8954443a1ee104487844418d8a122a202c04300c24c3a1fbc06708090e9e14b83a5a6c61fba1d1c27b1ddd0cce131833286ff1dfc1c9433384d23c2218cc33f06823f82172d29b00110b8e0028d21068634aa147c0472401084e02282e2841b1efc038c8c30fd100263ba839300e20194004807f0ed626620cac02907d905fe3b5936680e31dac004807f26760654009801b250a03b40028071256634c2038c76b00fe0654009801b250a03b493392b302fd0026998807100124df49fa83a31b8a4dbc13b8dac80e30834004933b26620014698936f00ca039c3bb937d06320b6c021807105ee1cf4398929f04ae1ca4199877502d61d947238d9700fa1ceca4583ff1c8215442988bc8841b4cc4004937d04264cec172837f063201949b7877705b6010c94f828f0012019499d821326fa0b941bf936f0eee0c6416d8043253e03b40389351041a0bdc12b807d03f2027ca45845b092e0ffc1fb431981da0bdc18c437f86ae001469d80051a921a5c3b580650e521cf4929833317350b9699d800926fa01940028d2d06fe010c172437f80124df499d80ed05ee1ddc9b782db06330c7407682f700ca4d4412b80230d064da4a454213a67600240328005042634ec1d38043253e0a3e9d58d9c842700241099349267603b4032828f06320dfc1d38043253e01c41d2845b26a208341fbc7310e764cec0b5855105d60774004937d2552081c0fc85d525ae0a949b9880b10f21fc441f83f728720e8422243f7868250921d3d3490ef21ddc2488065074a00549a843a58e721ca41d1877726de18dc109934901da01943bc873b00e205ac0b293510a4610b401583ec86ff0d5c1bf835700fa0e8c00280ed0e521cc43ba876b0ec6522c25f91bd183d0e8e17b865b25250dfe00293491a7a03b43bc87770ed6347c2488463130a2fd48de84bf29150c669a4800905ee4cec9be8065000a1de43bb8d2d1c420c6400a8045008e010c968924f0092094c6bc8de10922356c70c865b08c6067c713862115f10c66002937d1a5a0194172d29f27510a7e10b823e852710042a8428f8942126472b428da6120a4a109c4bd2765062e18086ea82ab16442c691a881e712ec33640d581021ddc3b59295053d023e3e880b28013002499840338b0a180a004c0091b5e0cfc6db400980661dac004808105ea0a8c00e80050eea1ddc0478d311c9a03a406380d507de37ac0bd841707fe505468c870f1c96))) (q (ReplayFast.packedGroup 6 0x3e6a0c2c00305d2084403c805d01661c340c2829511ae3c4c7478ed306ae0d2c03e844f052e3ad40f7880925ca018c2ee92a3270e062424b85c51e4e47cc0638f1b05f612a479548d791ae3e0c2758f6491af000c6968213052a349c841804305d2084446b89991011235e46b82909a5b349c4e64d2b885605c2693c211074e0d2c07b8d23042634962758faa9a4713ac7e841858e1a000c10881851e260e9c07b880381623a820c2c70d000608440c28f83074e0d2c07b8f4904263d020c2c70d0006010c0c28d2310050616021870d00060614691c1c11a333464690c7f11399346610883a7069603dc3f88f9a8e1b000c174821100f201743868d21052a348c7898e8f06ae3462691c33f210606647de821313993486386819700060ba4108807900ba200c7898e8f06ae077468cc07d052e4b949c3834b092e3ad468bc063018d200e00182e9042201e402e806110063e0c1ab81dd052e4b949c3834b092e3d240af80c706de23da401c2e9042201e402e8d75054a0a449728802939b0d0c7fd4803808601f403087f1018e125c9c381dd03b63fea386c197030a000a14ac1dd03a6420a0c2c0b3061e061419f8f82830b4b9c6ba803984ba3b72001c0b3207e000c77780391ede0614386907503a60a54065802f0fdb07b43ebc7fb260a4eda386c0b307120612383c70d0e0e1e1a221c0cb05d700bc9db429583360e2483a420f85da4b320c2c0031dde00e47b780cb005e431c81f90df030a00343da93b6830b40fc01c8f6f033641d40cf8fb321be02c626883188073000c7778e011bfe02cc071803905f209d484d92e7009a0a52038c6bd0f0d00e681f90c700e241d486f803900063bbc06984ea80e300e405980031dde431c81f807103823ecc018820f01ee00343eb8116807302cc0018eef032e00e2038c0031dde02cc01cd2e704ea426a006c35705d601c4401800d000e0a5a006c35703ba0612001d0c7207e02cc03080e9001a3dbc058907503a6066c06684eb21be0be401c909b008e0a3c3f6815b02d23f8487c80f91a0e43ec00182ed21fe12fc687802308860c7411d86ff02521f5449c444385f20c5c3734003819a03a40e9819b09d6437c17c803921360a3c0ad8fe101f205a487c89cd008e000c152831d0f3a07b43fd8d19255a125c221814d00460094298823f047643c43448129115224e2001c08b000600ec40390e9255a102c0a6853121e11fb6059800d1ede40fc058907503a6066c7d980f71f6600dc066927c8073033401c44eb85d60d5c27540b19ede431c4658fb30162083e1c490de8163067c01b80f706ae07740c2926b0fd90036059903f00ee38048638dff080a003483a81d31a2e173c84d820f04ee43f421584170852108c87c90f121ee43a402f80db0bca0e7402080b103de1fec3d380f701f23ecc0ad8fe09a2f40fc863800d20ea101486f82eb06ae345c27580db21ee109c21487d506de30d2006c0b30086101481f8077218e232c3f8816b1f663f8487c80f703b6003484d803d83f24b9a006c05b041e09dc01e90fd082e108c878800d21d1347e19a8240807300e415788278f8a022a3f0c2f90621173e02182f901d24b9c14ac2cd063a02841c586bd235d02c603e82f903a603a40308077032e06646ba92e71f660a9484d815b02d2083c7f090f91a3e02c417690ff052a343c87d429581f2074c29785e1029a1f843f392e5104e0a540c085ce9a3f016c14892e5270e125c0634d1d87161e1a68dc5650a0a490268cc1d300ee016c9444d1783323ecc0ad831889d7074c2754d11873a0fc2059c0b321a234441994d158202055a689c7b10e49344605990d122260844174805d209a344483f826b227610a489b80db03a601dc20b842b225e44e424d85e5270e20a497287f7052207bc1528197033635d47bf4d118166434412e90ab008e1fc41a18ff29a1f0c1c8ee40b384c602ca45ec03b08d2126c45e498b855e262a686c469011930b621184171f0e4e747c547098a2630b2059d03f0166431a006c531073a05348f8800c890b1c24381878685a70b4c3c341c781ca071c242809e9a17206c4184d09a3ce08fa683c5e10a5e07bc9b2814c99b30c1c3744cd58efa0e62653d205047530ce3fb81ec985b0e7408c806b80d6003260ec3a907ed306e2148f9097fb009c0098bfc874b06141d2829697fb042c19a823a96e745c43229154963312bc1fb4487890e0282578c10102a12bbe276871894cf138c38c49e98d5e20d2224d1e90c510e8e1ed86c1242218d2059c449016641d41d1827d21fa10a487b80d903a60b8403c89e91ede066c0f687f925e64b9415580038116000c14849e980fa037c221842b082e43e487885e500be4a1a4e6c1d30f8b1f144ccc7fd03d9265e43585c50b25262e01c820f01164d6c14848d7854a234e6ba88d1814216f40e540b381663dbc15580cf0746232c7d983af833e03dc01b926d01150eb61d783ad0e8902ce1d1804304fa1fc487e8fe1085202cc06e90f6919f1e548e348cd871a1e1a465c0e702ca2326022929c918f067c45f48c5907221ec2f348c3908e20e2460c047253922fe07b83a688ab0bac22a418380ea060a45ec0cd25b922ee02991d2917304b48df43a785d60e9a45bc309292d22ce3ce922091531d348f048a38b7647fa44ec05123e922663b5920282f7) (q (ReplayFast.packedGroup 6 0x27ac1d289bc8c430c941b546018afa1f922fdc219053917163608a170b222832275c07b00ea13aa2c8c07b00f20f22279c137067113ae264846e890f21fc9aa85e888b312c427980c6889f01ec03c86bb141a285c1e4c6090d410e9e3cf8786874b13ec2cc431985fe0da41c342f1802608ea177c64d10ee1c92159c04f013d07969de949d0756472a0f0c1e103b60aca0f0c1e11f8a078c82941e183c207740f28fcc8567077c0ee9000852f4bcc419429581de0bc2045c1a7011509663a9874f048107c62db81d0838b16d40c78013013d0626021809e830b04240c9417b8d8a124a07fc0bb01721b9a059c585016318043bf85fa80e30be418e838b00e102a60a881570a7605da053c103036a064a047c23d047e0c9c19a403d8686405201cc5bb0f0d000e2de80a0800302cc0018001019200e401e8f0101a6035c065907d223e3de470f8e1d04be429c973804d038a02c4006403d80720004001803d20fa036c047403d80720004001803d1ef20344047d11f04d610a4892403d8166000c01c825d080a00f48534039889e000400180b300723b1c19f9051014e3d6c066808e814f0cfc0bd90508073000400180b30072029c0c280ff119602a20c2c0a702f634e43d4804b01920e2476980db1e4a071c0588d1c82f70e240c4842904ba09ac7358e6d0b9e42f2058c2d1090d029e05380b101ff3a3c06683891da502c61c480a9815202c4066826b183502c61358429212502a605480cd01b63e32054cf6501a24232053c2f90192029c1c48ed301b63c9412e826b1dba4e9479440a780fa0be410880ab014e02a4064806107120a5406d818503121f841d2817b01fe10a414b80b1054a03dc0cc8291100e202496492a30ffa061c0f885c30bc245545b983f483130a5406d82591cc209742e790b8830b109c215826b22d903fe02188d28073061401c8003000203fc159908301b60622159c0c904260c620c2c0390006232c07fc33f1e2500e60018211000203240598039056603fc177833f030a0e9602192e7059a2342177c2ef01ee0e9c7c180cd21050bbe7d580cd1e8103fe00182110166000401c82b305de03fc0af828f016203dc1d3818584ba42ca07fc18501fe03440c4d14b04d60622177c0431a310ace78988bf1d410626214914c81ff08441a582b28073065c01c845925ce02c40cc8188816309747d64039832e084405880ff00723a3c7c187f104ba011c1d24039a5ce188401c40ff830a4b9c4e6834b01fd06167c1834b1e91000622780012092387c70e800301663c040c2826b04ba449485384230852173c88d911f082e10ac7bc803b08d2447489082ef011a126c1ce87c30f924b24417884907e20f242ac84cc85df067c0cd8fb7119641f20c2c0b300023c0482480770006017488b82ef03ba09ac89284230852446c88f841708564474890839d09364b3496483f107e614b431f86492246449c25f818488ab4dd404640018002113e1348002874b3da44638fac85673d244638f9a801b0e3c3c34001800602cc000800d1b7e36f476380e905663f1c135825d0426418481a8fa3084610a402385cf20aa416c21584170fe23d6c01d846920ba415c81981a7011a144c1ce87c3105e0f22159c2b31b7a36fc174807900ba0e24819826b04ba418481a84230852173c82a905b082e10ac7ad846920ae417424d85e527050ace0ea808f871240ca006c00d01d2038c0768e8f1da6066c0e980e901e23c940768ed301760ba403c805d063607b43fb826b10523ca424f849b1e563c6c32c8552801b0be4174821100f2017400683431d6a018c1c48ed303a609741358edd1e520acc747819b03da01e43fc87f725ca023c41442b380fa4b9c06381972515023e14882a5063a1bfc3858f2b093e3c92006c2f905d2084403c805d001a02141c4808f0566262c10981c9074a074c7d5906d01ee00dc135828f2126058c2118417211e421c3849088874b0ba4030805d074a30cc03c8829092e24cc06343a585d2084403c805d1f5603dc01b826b2126108c2148417210e42349ce9088856702141098458811f0e2402e82e900f20d0c7e8826b2032108c2148417200e405445e900c801b0ba4108807900ba0e24159800d1eca074c1098f4101ee09ac7c8842308523e1c7c6803f1859003603082f905d2084403c805d00fa031c24b829503a60034047819713310ace15983431e910ace1a18d9b1b3a173c07f42979cd2399c12e85cf21750a566e98dd50b9e062612e906c81ff09747ec400d80c201e403e8d75018e0a9424b93108003000c174821100f2017405980ff01d2038c07680f11d8e3c4c7698e8f052a3c941ab819b089e0e9414b800d03de000497287bf270e131404640ff800603fc19f9050830b1bfc2a940ff80060ba4108807900ba02cc0c28591052a17142758d371e263b4c1ab83a708aa00342278297000203fc15882b30f7e07bc40492e5011a16a495193871062265c0c444eb852a13ac84189cd04263ef401b87c504d602348a6842308524524234914a89d70ba44c58211118e0d2c6918d2502b60a3c275906c8b8b02140cd84591da6420c1a582131fa1164610880b10b223c4c46388028b230ba44c585912166011c69045918422231c1a585c502be0a3c4658fac816302140cf870d1e2602c42c8470d867e232c7de45c59196) (ReplayFast.packedGroup 6 0x10fc5704b0f8992482a585c76f0e4e1cc439a87870a421b0c1de8ae115ba18343114ae7840e16cc6b14a218fc2180a50dc33b0f320ddc08a87570ee225c456b8ad506fa264c4988ada91031dc42ac888086771cdc8fc813111a604543ab87710f32286c1bc837706762b9c5108b49090f264c2ac85c915d20dec42a848695d7079c2f44a218eae234c098873723f21e6450d837906ee0cec5738229022a1d543b8822d046a095451083990726059c1bd87d50cde264c3ab876f18222bfc44391970f1e171c6064a21822a1dbc184831716162884608867315d62bfa585c799022a1dbc1bd839502b2059c3ea866f15d62bfc608855904962c161a08fe295ff181c3124aeb8ee21dbc447888910b622b45748c150d9e1bda574c4f90ab2145a573c2290ede2ffc5a382350b92301433986070c4a221c8cb93390f160dec3678393062e302219dca1b06ee0de43cc873723f208a409888d30ede2ba411a833b180a300c3398607040e18941ca8399110e0dec18b9197142e302219dc8d30e6e47e450d837706f22ba43ab833b181e25161038944942f1b3c3c6433b89f208d4114811515ce25141038c210ce60cec50b4ae98f3224c45a54ae789f208a43b8876f046a25141038c21049619cc3038625110e223c8cb885110b61e3c327852d0a2d286e3cc8a1b12312b2e12586cf221d2b263268ac790a2221a510c771132713e44c94a1b82621cdc47288d3022a1d5c3b881e7040e059c3ea866f14362ba45738aeb09f215642e492310a2d286e39b91f9045204c447287570ede0dd450d8aff158e2c0c1be823526722c1446c86071112189250dc3750e6e47e411488e50eae286c5648321046a2c3450b84fb1615286e27c837504520df419089bd142e2b2c11a8b1c942f1dbc3b689d38c0e4ba24dec771142d234e3ab87550ee21cdc469837706ea26f4472813123f22b345878b0706fa0c843cc84f913a6079c1038b1f142f1564506c5c9267227f62f489eb90f6237a4e9c23516461dbc3b6839906120c5c5948677164e1b343048d130ded26f61bb897115bd26a60fc89189327156499c851710ae236a469c75517321d544698131180d25c60fc89458f322462469c737066a234c3ab8c1309f21dc408a851710a621548cb887f128a1e3c1bd8a6d0f320e543b881e7040e17a461149458eae304c2e68c1891a730c43cc8a6d11a6308c498c20712334a041ca48e582520cd2469cc310eae304c2ac8c07117e04c45cc48bf92322e62417c13106691fd62d987868cb316cc1d3444f8b6614820d7c7950ec505160818192827f0514009813e835b01d403b8a21089e24c4472882f114e21e43fa88dd035e0de41bb894512e2264c3cc8325066a04540d681e7072a0e641bd83171436285c0d8c6cd0f1906be41788a511a620bc4528d55035e229c3fa807700ea113c49888e503620454439884710f222fc4fe86591ade20443a589bc905f288441789d313521e5c45f89fc93a71dbc4f549a9905e274c0d7c8e50fe601d4227893100ee06bc0f3887311a622fc4fe8659042a180c50d84e10d6226a2469c8e511a5274e4178873108e1fcc472844f126201dc03d8075035e079c4e988bf13fa196430184c309c211bc4d448bf80ee2394439807b117d274e472882f11a701dc03d887311a622fc4fe48d391a62882417c8e5105e26f43a589d313d620e24e9ca2100f601e46b58a0d13a62dca6b2c3db0c692dce8e38a20941b2884345868d141a1abc50d49198e6e0cd2469c587123120be510882f0b022462417c82f16e616e446989a896e72dcc6b88a0c905f23944f5883900f601e438d882e93d7113c498837906ee25144b88993142e0c942c891f9046a2832472c44f126216944f545c58206063a227c44f13fa16dc51087971ad623940398d64889f35ac4f58a2100ee01ec03c859f117a21bc4388857108a21e46be89bd09f6113c6bd8a0d0b8a274e3ca8a1b139a285a2e2ca210d1612643b089d30e66156431a83bd0a29113e352844f0b8a286c27589a89af735c403d807713d6167c45e887110f235ea6bec07b00ee27ac2cf88bd10e221e46b585bb16e628346b88d7b8b22285a5b9ca2116e60f7c3458d798a4235de39f86349ae31aa450b4d6f80f601d42948d2d077a0f6450689a90d6a11c26b5ca210b1224626b3c7990f0d35961008d638c0617f41cc87e1072935863118d5f910622826adc7950f0d356635d87189aab1e645104d5190221ec437d4d4f8e8218ea6a6c85b1071352e3ab92229a93167c2f44d47840e1e7c3014d418d52164269ec32506e1273635389cc96e701ec03c86a50d762dcc50d4d3b846a0cda69cc6890c6934de19283369a6b0c9419a4d338d5a34c641888670d3d34be28285249a5b0f7c2944d278f3e17e210ac79b042934964088d2390f21a82690c5050a452036433880c9a3315dc2904c3387ca18ea616c79f18371d4c3c34b73942e2736366869e93331e6c3c349978f3e08041ca498b90ce210246bc87f0bcd234e3558a1691a30f7c90348c78c2e00b245fc9eb117b171c2cb483390ae145a417c6a1142d20263ce8786900f1ac42374803826a149a3e4c6170c2a00b23e2c86710611f0e3938786874b16841d241ff83fe031a3dfc137066d113e352844e8e1b15dc2fc465980ee01ec2ce85b30cb11c2618b83988cb3)))) (q (q (ReplayFast.packedGroup 6 0xcfc823494186fa25044a1c28b13dd25066ff8d8b017a02041c3893fa18a0d0c7f5492f8002370c05f80bd0102254449c892f1b9e28c41c386e7135228aa497cd8b017a01f403f89b50112250c4fb400180020c84497894113ee254403e807f129624e42dd893e929726d46c580bd00fa01fc044894383023d0c1a083871ead25065058a2b13ee167c4a886ad051616e44fb837500fa01fc6858181127224fe0e78137130524be00089511416271401e8a2a920f19fc31a403d8b4e1d2c6f540018f3237d470d80010f3202f471089068003386c3cc80011bea24ba000c0011c361e646ff8d8b1bea02fc03f89c90ba63812000ce1b139e37e46ff8d8b017e02d40408e230b3a16f471284f51b6a000401e894113ca27c44d2828b09923fbc1a190c8807b02fc05a84f5010626b44a1894b127e132421f803d21ed26b6190808301020a2c4d68fed0686431a4d6c28b06ea163c6854001817e02d427a8083010201fc50089ef000228944d6858f09923f241a190409c4b1e6470d89cf0d1a1d8a711c7991c36273c3b1874d1b961e1c71180bd0e0a0e1c1c949cf8eae27242e389ce9c471e6405e80b5070e0c741c94e1b9c2a386a710c1f9070e0e5270fc5892445387670e8f4b08ba3d1a70ec46308ca402270dc52b1bfe362c05f80bd070e176470cc37d1c2f40041a190e29c2b17342e489e49c271e641ca4e058302380e7e68343208538067a683431ee537fe05e8dfd804609426fdc4c9118937e63cc92230ec602f405a85890d1a082c18e839897332e642f44df58ae2352a6f9c583244537c62b68d4a9b9f16d46e74def840e05c26f6c207073137ae1908d8186fa36026f4d1970f1926a61be89a89bcf1c7c19c81150a31379642d85149bc31aec3c34ddf887e46326eec5bd0921376e364878c9baf1d048fc4dcf8d7a373a6dec07d01020c5c6de4985899226126e1c07d00fe370a6eac7590525374e2d985631a4137467d2819b1e75373e041807d09ce12426e6c6090c49372e05e80831b930e1c0044dc38b6e08040e64dc1887e164a6d8c4fb0a2d36767cb8f3903363e626c9c43f0d41362e05e8d931b3a36c41c3802102a2055c0a3807f1b2224e41bb83211b820d7440f88191b16056c6e14d8b80fe00840a38d8b08c2370e7618269069937060c089f69b630df46c94d0b810201fc1b08db11a1536f635f82d8904321e44104db9902221a43114db790f21a726c0c3751b0136d66da8a250d6625226dac6a70d5a252a6d5c77f1b5536b6011823e9b1f363c35786a91449363e50786a71421362e03e807f1b1e362c7d4819f1ec1363e6c7902e9b5713441ca4da98a2e214c4358da18b8e165244bc02f276e4dd444b4d9f83f20e526cec02102a207e401081511b3a055c03e807f03920734094877f1a96260a6cec07d00fe05740b081c89b37222c46d4d99817a02d418e4d978f622042419c833101535366a685149b2700840ab8151134636463ab85752449363e7d081a71ead362e0cc819b1e7d35be17b8d6e9b13013c0504d878d5a1b5c6c2c83511b21e326c0c6ad051620c440d835a9aff089411387449afb1dec3ba832b1af71d1411383709ae321b443f85e88fa701e417087d29adf085c129444b9c0a112a2fac5f50bb135ae07884f49ac708cc09683389aab177c2f290909a27038c16380a086b30d649e04c15982a3c3c13490d89833039c4604c1584fa098c13d8ef698271abc57f4c0780c6301a606c6090c5130269a085949097212c3de4c0780ce1532602c58f08892ffe0288140973321ec41c4b9181020bfc0634b8d821e491a5b9c63b0d821b0c0524b4b8212055a5a4c69d168f0dec142836a966321cc46f8b298d9a1e2a593c2d11617038c05049a985161b3488c49718b7a026c0e848bf97e619dc5f3433b8e6e0cec19a88bf06ee26a44a2897115b526a619d8737066a22fc3ab87550e6a0dd41bb8799161626a45624b0b8f320ddc3b8897115be2b5c2e4837d2672237446f87b110f62c2c1cc839303ce080c4de85e9070e2b542ab82ff0a4a148c3c285b9168d2c2e3b78309062e2c9c57148bf8676251439b8335117e2e52510ca21073124ae25f8552917f1e643aa833b117e1cdc19a87570e6a2e442e4892b0f0a2c2c568837916622d241c9831716522e7445586cf12512d265688379166217243b8837b2672237446f87b110f62ca41cc81e7040617a44de83870aae2e3c17f852524822d1e16c83e1013d2ca63b78309062e2e74593c6cf163f19d437b4b0b8b9207e41ca837b2672236446f885510da21ec585492b8e6e0cec19a8757172217243cc8755117e1dbc39387310f0e24ac598837913522b42585c7710b7616f45c78b8d16162e4a495c6bf0d8a1b0c5ce8b8d172e19c44954b1d8ab24422585c4f90ab214548c6845d0bcd24a68cb878a91a716243ea433b92e21e64494833b022a1d5c5c88ad106f22cc44698b8f110224c45ca4a1b8b0e1da2440c7710b92264c440895386f64d52469c33b12521d5c5c8895512a61e64469876f0e4e1cc42c087d515ce19bc5ca85c914361e1c35f86c5173a24ac5c64a1b8eae2e445ca85c90cde16e45c6892b0d1a2e72495c6cf161d24a619d88d30eae0ddc1ba8799143604ac2c08ac512562b5c49487d506fa19bc5738adb26722364444886d161616e456c8ad3231a) (q (ReplayFast.packedGroup 6 0x21a43628c130456239a018c66f041a155c0328061006215c42c4868d0d161a14481890d11fa245c48f891309f2169c30386af0a2e21644348c130c46010402b8dcb1d3900c61068e250062162402bc26911fa243410685ed0b4e238c06b866f0aae015c2b8868d0d161a149db8903123e244c48b87b509f209d426386071826221c447885d10a221ec29b864d0bd21b440ea88289c4b0834061806500c215c42c486851b96176477a4e238b3e4bba14bc29701193886031806106863aea702c2411bff1b0c3c349d18eae24ca4ddc68b04810836484820c928313e428a420d841a157e03280611e6209a4884420d80ce01943cc92231a9624243aa820d1206372c6ff8e050a6243ca106c20d0f32488c3aa87371212352c032806300c205d4417855f1dea3f9413d90d7071225022afc9d11c0615644dd420d921217b4033806500c6018400d800f11da1f540ba817303f2050c288855f1dea43cc7f280d7093608322afc061001e0074345826904ba090476f420d8a62157c41d820c9c3f1d5c70dc06700c614142a849bb849626ea4e8c24b13a1385606187570bb1381603280631fca372c13686852049380e12589fa9bff019c03180611e623aec2988f1e9bf31b9c33545ed80ca018c03089090bda276e75d83431de917b62f692250bda24243ea875500c6019c2a680c30182019434686e904d244248798fe5221e14c44e886cf13b5242606185d691e723cc88690f30c82443a479c8f322ca190c8b348f38c8a19248c345ed818603042f688f30c7e1a342b884250b121ba448f85d90d9e45f2479c5ed0b121a1448b45ed8b12155c061890d0f3224cc39b8757120617642f6837b0f1e237c43d85e70b3e24222f6c90d00ca018c70b837d11e60db41ca817903ce17b443f890910da4dc26f5c25b1e1d372e12589169b6b1b0c11a8d8f9a9e47e26b0c06700ca3436309866890fb019443e827b04ea425a43ec06500c23b9c1378ed88fbf217443e420d8f7620dc3ef418781a2077c0cf858f1a1a08340c34d0b828204ec2dd85209633005c00f8025005646442924a11817602e43754a0183ae4a220c3c0f7033e061a173c2e7019e4b324f2d23d04a11c5e02983ed0a3a10d2389c7130efa1c5a4eec3eb00a218ea4ecc20909d217fa4e7c81110f21a6a4e4c87910e126fe3b58786935b1ae4236499d88662c6421b49938afa49024c8c6090c45261e2db85fe92ab1a9c2e389550e3e261634d92710f1525ee92183070dc525562e38b31118525162d38992922b0de448a492d839a072c02580a0920f184c483491d908e223a48ac6b901122044422847292031abc36686091ac21a6a47dc329024a0cda461c59f0b8e164a446c5a91186223247bc6c501360b62372c3d107c600b20cac0130329013e02780a4865f0e4c18486f685df0bbc48d892d017a008c12888f71b1602fc6c889d5128a261a177c8f7064200044aa892d12f61d3405e802304a236f46e580bf00fa0084040824b11f61b0c4d486e512020b6c19789330c5a1d1427b89770d96183470882ee91f7092c0008955125a25ec05e802304a2240447d86070c1a283a480c0011b7a02fc05e86e511ee2554496897b004609446c580250eae0fdc1c389010eba0df47ef90e721ba4384365853113b12406040807f219641141ab90e491f7092c3cc89332446107c21285830afa162448e86c5122a23ec488890109920f0c875491d849601f404082db04522454609888710a21934365891c92f736f44c28dbd142228743cc807d010228943068d8f1322221c57f862304520b6c4bd86c523f226bc39b83c3244615f44df4991943a2894306824b10a2263e36b864c930b26a44bd492d800236f44c2892d0d1d262644188ae930b255405e802304a223dc040807f1446092c865904506ae0e1c8724955800236f43378955130a24cc51886751445261633780bd0046094447b80011b7a362c05f898914621e643ab889313ba0e1c50285d9130926264aa80bd0046094433788f71b1602fc05e867514461e6424c889313aa261e1c385d913fe26162e48e1892ab00046de89850eaa255451849858cde00046de8933146219bc499800112ab19dc50a892d9352260a47bc92d11ed24fe3aa89338f321d8a496c955000236f44ce892d127e0454098898713522644357867713461e644998d91131e2624574885910d21ec44c28229182626543aa86850ec5261603e808105aa0b6c18486c5130a1bea4d4c07d01022696361823505b524fe19a8737127d251e3cc8581244524fe4d1893d8f32387a496c93f131e370c49685a513190006000893d134524fe2cf898c927b00043cc8dff126624fc4a387630d1a1a144ca893d017e02f405a80830102267418e830b04964344861899b0dca252e34b90da92930d0484c49479b1602f43ab91e313120e1c70a89418682385a49fc7991bfe00046c580bf017a24fc9118755132a0e1c4cd86eb0dae23a249fc0010b1223da499c799017a0e1c47b892f840e0e52474d005067e3fa2000c0010f3e24bc6ff893311d2488c49f894891d3161c474493f9b1602fc05e8755128e1bac1c386d706fa40141a190e6926737fc6e18d8b017a02044a0893305160e1c1be893e92831e7c6ff8df11b1602fc05e807f128206041c385db1c06252c14585cd13b1252e040807f2072) (ReplayFast.packedGroup 6 0x2edc5e884fb0b8e230c437887110e6220c3d888df1f661e2c367893f17d13ece3378fb706120b741148aff1f653ede33786f70d9e3ece3428be893771e643a6876b0f0e11fc23b89ba9f5b1d543314fab8d9e32624ddd49d003e26ec18a942e9f0f3e1c21649bba93a0eac00f91fb05ba26ec1c983991722039c21849bba93a005c14d89ba9f531b3436b8ce89f471b3436b8c9a98db171c2e48c6c9d171b347454fa189f6230a7cdc02d065a3e6628687449f2317e420f870e9f1713ec1d2921f0a293d363048f4d0c453e1e21885892539356e06e94709a471d346ad478389ce079232bc79b0bfd062e3048d2310e1025e14c876b01061e7418b8f7f293a007c1db83b90756025c7c1878308ee38dc38c8edd06ca1d1432b818a9dbb1e7476e4f83a8ba125204bc3171efe020c04b80c69eff136c25c8e369cbb39740ba4f73803a03041514d678e9a359a7b7c4e30da13d366af86a08d47183436b86a29a63390c7428f4d1a613da63468a669ecb13847b0c5830bf13d6e40f8f578642222a7a6c6cd17c93d2e4e686cd1e8f21e47a1c8dd0f193d061f482370c753cfe3a58bba9e77184c33f86369e730c5c71b4f3187b618ea73dcae306ee2e723b9c7731022209443c8e7a9e57357c3124f258d4e33f23e2c9cd0d4e1f12787c3010e253c265d98bb70e923a124b5c96b1d0a25ca780c3010e213b7618b83929d8310947604ec3843e0bf41514ec1881a199a750c3dd09293a6e5ca8bd715b63a6c5ed4e9d97662b545c78bb71d371d24354860906ee3492742c6a91d093a2e36b8bea9d134cac5cd4e858c123492741cd050d5e33ea740c9cd15c539ee35087210c120d845cb4e79972e0ddc56e4e738ab22f2272acb9b06ee2b822c8cbf30b222fc2721ce4317c61a9c5f24e438d5e1aa45f749158b622452683c1d91a0d1ebe33887ae83bf129c0ef42e780ea0b9a714c4b10bb1387e3548e549b8f01f47214dbf81ee38a24aac6cd12a907162db81c49b7703c49d1408b806e022a45ec59f11792bbe3cd8aee94cf1af453348b78d9222da6d9c59f23a134662d98d188da316f43684daf8f3a1c22606c6a91819304e3388c1295d3169c57448938f2e224a4aec07700f636fc8fd8dbb00f236cc9be8daf28b2371c39c873112b937263b580c1003e030ca4e8dc89be3159c70f49798f2e37c20e3c04b038d25d61d5852692d31c7c2cc49658f0a1df43864961896e4ef24aec6490cda06b24acc4c90bcd24ee2bb86028b3708044c345918f8a2732275d1a3057d119e1848398857b119c4bc82bd0d4a01ec03a807912ca16444ac85a309d621c4422846f0de621e473944eb92ca16444ac85a309d625a449d895d0aee1e143be807700f616642cb84f709fe17042278e5112c217e42fe84d123711646275896912ca24ec4ae85770f0a1df4352807700f61b0492084e112da25d427b85f90b22170445288730b3524ee352807700f60e944388879127601dc03d83a510e221e442285a108ce25e415e86a500ea01e423786f31ce7469c4ba44eb92ca167c03b807b09d621c445e44eb88ce25e4352884510f213ac49dc9590d8225b42c8897488cf1e14352807700f601d435e86bb12ea25644b68591114a211c439893b08de11c41de83c312ba119c4b489650b32463427b8961163f1594290493b8d7a25642d18964857b1a9403a8079163e25e435f86bb127625d44b68591114e204c15e446780ee01ec1de83c308ce25742bb8e730a4139d629087350ec12c7e4ba8e75113e22b44c0877d0d4a2c7c0d687550d9a1bdc3378762963f39d444f88ad0d4a1b2c58f4e7389ee39ca73ac07b00f22732739c59912c90af611582bc9cdf15cc2a64e6b8ce608ac35b8afe9cd30bdc12b4e67804e004c1204e63842e0952730c7410cd1397e192836c9cbb03f468a81769cb703940514e5780a2050a72ac3c31819319e72a8c670d621abc62d4c679caa33e435a8c669cab1a9c35586a918b9394e1bc8b449ca316cc2914e4f81e203b40584e4b8d5e304c312860918c139261b882c51131391e64e83c318c939162a092449c87018406f8d0e8313037c0c44e41843208fa71fc745075a38f630d802c9c6f1e7438a4ac986e20e1a3f4c21f0fd12b1625b85d68dc72b141158adc8dc31b8406286e28f5f181c60986cf159114b617b825283bf01dc02f852d03be1ebc6884e338d6a188a001c0b7001e000c04e4e318b7a07420dbc1b7013d38be2d084fb0a291f4e9b6939b0fa538b60d38827819a209a715c74f074d078e0f18533029938a601b819f0231061e01f81869c4b18d4710c73f0a4d38563ac86689bd7184c31a4dcb80ce018c39f87330aa936c63a187370aa935860ea81f485cb0b943d448fd8b4236c247cc6090d521892473c6130c6d238e39f87330aa120b66f58ef68f6f181c311466b8f3a26fa333c66b0e66199a3dac67b0eb23582368c6c5013612522f6c5ed1d363a140cd8e988bdb17b4745819f1d8117b60d381991d11083635e84528083079c0b64031841a15f43cc80310ec63854020806504d20a0488644c78d7618d2020c06500c2388477a40318f3208342f680410061015e01a93b7079620b43db4041822a19bc2ab874d00ca018c030801b001e15c42c4868d0d161a14481890d11fa245c09e891f122613e42d384c90a2e23e442c82e3235e))) (q (ReplayFast.packedGroup 6 0x3fbe48e84709f8b1a0c3334fb7974e2ea436b89ce9f5b00a404186890dca18d431e83b9046e00b27c8c6130cf618da7c1c4ad09721c527b7c6e50c693d3625684529e871a047d64f098f2a3c0634691c69d3b33942ac8cb89d372b4c56b8e8987862502740cad315ba0f0c7a64e7b8ae6152a73cc7590cc539562e48b989c9b10b402484349bd712e43754d27812e349a698c73706e1349e3b5879d062e0b5c16c8f7f08fe0b4ca4e872f005234960c78370994b18243548bffa3d218924e7c6090d52273a088c3b7022247b4a4e4be58d121c3a5cbc4d10a992e4e3ac866c971f17349774ad193d6179a4ebd49d095a12524bac083005a04ec4ba496b805252724b4c5c91949200e2dc83e71005256e3a48be683ff17244eb4097812e16f404d81ff12b6491c0e781cd03f22ffc0a082dd002a0bd4151495b804e00a415180c52939235e43688d690eb00a400b81408f8b1a14333477390f20d7a274c017048107fe0ff809686a3007c1a844d98e9a1e5c3c344ab82b215321e4c50b00590d4e14c835286bf1aa41e4435389b20c5c1af8f7f003e52720ffc2990ed60a1421c81ff0ede0d4c3a784750ee612ac5ea9009087213a4350860d139a3fb45f5476d97e63f845ef44ab9fbe47ec21c89730eda12aa3b9c5bd0ed6359a1a9c1ff0ede0a643b5828508720d4c3b987c517aa21d42748bba90eb1a8430489cd17c91f162de8d6689d313ec04d85bd010610e445088a510ae21cc1d28179039e045428c83bd0da212b4a4e801f09d11dce3b585bd1ace2fc23b6c5bd010608043cf89d9255e261a274c1cd01de031a1a9c1ff0ede0a64142835309b213a44ad835e89d316f427484e70f363e443684725883e17e2274c5bd0ed6348c21c84e903172f9c0c58bde89d3258c1af44d9810612e4a4e801f07565174368435392e60d4c1af41ff85321dac2de8285087207fc3a7878708ea136439287971e7e21d42748ff28e4b3f143a5887509d33fb43a587c51e862faa26ccfdf23f6020c21c897309560f6c36884d909d2031a255cbf11bd63eda23ac5bd0ed61d3c4044351818652720ffc76b0b7a0a1421c8f090e9607fc7428d311a462f9a0ffc439050a1d2c1a884fb12d60a6404d85bd01060d4c1af8e43101620c442b886b074a3e840bc8bdb039e073408a81ff0a3212b41de86d086bf026c2de8083062e3ce47bf84751f050d4e25c86e7293a0eac7b7435197a23a145e64097812e0d7c72a9457050a10e45c98b971cf60d4c3a787730cde1c9456a8ad11d021b344aa88a515b621cc25583a506a23932392c76f050a10e41bb8b8f139a1b344aa889f0e8e2e5445685570b6a1e7c2fc84c30de90d4e5c98e550ede1db414284391d3a39e427d86090d42229443c8873074a25a456883530e4925a621c8b93050a39543b78e790c121a843a3855712aa25a474d4b97972639543b79457050a10e45cb8e9d1cf2182435088a510e63e8479c84e71d352e4e5c9837715b12e762b687570a9525a62da84e11a4d1c7612e864c8d3f14642c8c85b111d0d7e04b828508720d7c5cb8591171e2ebc56a8bb717720604353869f0e361c7435089c90b311a7e4188d2510d625a22c8c09706be2e5c14284390e961a7c2c84b978d121dce11382a3018a52741dc83ab0c691a7e3a58ec323f60a1421c869f0ee63fbc43a8b970eaa19f46864b978e961f145f58b9d0d4606044528873074921d63e28bd28ee71e54343822705460bd47804227844e086431b469f97362f44570869f030221d44128e8886bf0a1421c8e9d0e961dcc1af8e85172e2f3456e8181074a400643a882526550d7e7218b9b17a22b8434f818110ea20941af837b1db91dce3a5883110d61a7c7428773172e2f340c08adc8d3f2e6c5e88ae103020e920d0c4b92465025e21c80970d3e40040d0500989563f165d78fc5176d40063a7876b17e62fc47f084ab17bd3fee286802c9f7b1cfc399854a9e871b5c3518fbd10f20dec7a14fbd89f6183435188a1114a222c439831f1f7a0e927f9c7c517713fbe57187c515c13fb61ed89069fd704240c74fe3877a241a2c8cbf317e21a9c2c84fc7a31a487c574474789f62284452885710e63f8a0d0c69f012e47ec14284391f8e1e7c1428fc70b6a1dac3c387470e4e06827efc4b90dcd06867e38e4317e234c45dd91a11fd62b948d08bd509f6273445088a510ae21cc1d285930342173428b8fdf17913fae5e98ae317ca13ec30486a11142229442b8873074a164c0d085cd0a2e2f1c7efc5570a953f1e7218bf11f8e2f7c7f08fde9fc70e940d085169fc325545ea4fdf97a62f940c5c18b1f411a7e3cc869e9f7b05e41b64deb8cfa184c7d649bb8cfa37aa34fc76b0e9a1e1c23d89bb095a02ec04b91fb1f7a1a7a7ecc31f06d93f464e48fa09f9b227c7e4c8ad0de93ef634584310c7a011c7c34fb797b62fbc5db8bd117d2171c7d093411f671b3c3c5469f8ed61d343c3847b0b6a47ec14284391f663edc49f8e431d161a7c45288731f7a3f1e5d78fc5977225545d84fbd885a162452a8fa114a53ede3428e430cde3a2c34f88a1114a227c441888510e622b47458fbd17b22f5c7db8bdc9f7b3ef44aa8fa117713ef67458bcd179e2f4c7dbc60904b7304c37b825b0c993ece21c876b0e9a1e1c2da847f1f653eae7d58c9e9f67390c5f18bdb17de) (q (ReplayFast.packedGroup 6 0x37ae3a886bd0b7219aa693c37b06dd332635d86130cf618d259ac3bd1819273e3ac874489b72f7c2d58ae488f72284442864c812f025c5db8e8519921af44e784db08f52b5635e906c939f332435e8e850f2a1d346f589be88f7332435e8e850e9a1e547d680970ed610e45d78bb315aa1d242d28d27166a0de46b3847b08ee3a0484489ce99933a148fd93bd1992115a7c1c6bb20993d8634681ae9d032ebc59a8bb1176a1ab47404f398d764ef422b84ad09723ce48064e9b96be167c5b04e85812e2eea740c5c71a99379635f8f3896032c042cf85a516052c0663d85ab160135367f99271140134c635b88349a4b26446f2888e97cb16dc6924add89f232aa4ecc5af15b906862de9238812f025c0d08f61012e1df435e93bd095a068435f86bb0872276481f8be493b3025c35e89d90b4216b45d149d9887247ec04b86a50d7e1af49de84b908ae0ee4062802b053a1df42568785034217e42ab86bb0cae2f9c4ec80290106166c0c7921507121c4c33786831f6e42ac7298e8093b32ccc59c89d90b5a0f0c3418f8b0cc605e469841a1812e1af422b93bd23f60684664c017075612b405d824293b32ce44ec8b3e973b07e40e842438d1a3e1a0d0cbf10872025c35286bf0d761af422b83ab002e00ac12181a088db094433641a18e8e2f9c5ef8bad168a2f540c585c707863a1415690b6812f025c5ce87950e9a11b45708fad03412f962cd8ae0973b025c5f84b178f1641842f34adb8b42169c66446e38d6a0f0c6a64097812e1e543a6846d23f610e47c184db15b6139c335847b0b3616749de84572072031425c802b00520edc1dc870f1e860a740c78b9d0cde1b8c1b887372446155c58b86090c4a223c42d8e9a962f2c5c4ec8b2289b74034a4e845709b612e48264adb8f2a1d345f28fad15b611dc3354add8b42169c58a4adb88722b7430486a90f2a2b6c56c8fd121193eb63b591ae93b313ec3a5860d0dae3fcc4ec88a111b2222c82a878c9f07025c3ca874d137e2f946f5c59d0b7a349a5f2c79503434ef425681a088f7139c2cd847a89cf12b46f54097812e11b45f285b509ce195c1008ae497cb025c3cd846d277a12b42cd8ae488eb168458d4097812e11d45f249d98c1a13ec3a5886d113e4f041d289d90d4511d623a809694031b5c3c5447588da3e0c50085a10e8e11d458a4a0186a228027c1c3510b4e280650084751a4d280622b802b1f59025e04b874b0872429c5f38bd517be062c30484fb1f42171c142886f10e6237c3c7837b2082222a1a9c0db1401025e236879d062e3e0c9de80970b42169c58a835311ed025e693809711ed41561bd9041863e0daa7bfc5a10b4e2f2a3a3c5a10b5a169c626446d8e8e11b45f2d00d293a115c26d84b917c911b63a3846d0b5e065c3a5843917a22f8c5a0903f0d6e0de423d883117b621ac7d04deb89ce4ef23a3c1970b5e349c3a349d9850a437223dc79d010616d4273847b0cd6195c0628f7f0e5e0e2490a836b031e009c14e478381c202723a3d3bd097212b479c447ba93a005c2da878313b20272236c5af032e1dac21c846d1a4e1e7486f847b0c1237ac1bc90551ca611dc3a38ff30d36422459f4deb8f3a1d2c21c907e88f71dac23685af032e349c3ce904106f241547298b3d08ee11ec343904d1376426c6f550418ed611b42d781971a4e437c3a591fb087220c44358867218e1d3c806866b293a11dc25c904d2081437e3ce86ad214e2d1480686871ace527423b90c989721c3a820d0411fe62fb2236c5af032e47ec0418439277a115c06284ad097200ac01483b9031e1e7479c9215201a0a741bd8ac90e6e11b23a3c379167216bc452874710e6155c86490838b6a420a86ec179063e0dc2864cb391f422cea863c5af179a13ec7d0859317ae17342da84e70f362f042fc856f14ad4316142835ea17b13b4059503f8b5e40fa15cc3c30b5a22844528883108e387c15c84709f6f1d2c35e86bb15a616bc1bc8fb6a17317243c550b38b5a20427b0c7850efa3d82855c5ad1d09429e35486ad1679231e31e863707d2231a836c79520d9426e9c08718a1274e6438c508f8e822262846cff30d362b7c844c6c90d021c3a6a6c74b1a99421e9098398a0ff41fc4e7508389ce17e283fc6c9123a1b24836907d8dae2fb283ac7590802152a48ec4e3123941b62719232923b1a0c387462988e22474314506189861b24387505d8b061f9282bc04d01493fbe10385fc9d032b4c56e83c30c121aac7408e3305623fba742c3c30d561d2c41c880b1d0a211c4418471055e387a5f2c79d17c941461258f76a09b1e54343870ea08319ec7c8866726de1c4a7b0c4ed1ec140e63549040a01b00ac00b90389fe7183436b869a9bb71ab43558b3288db40343a58ddb0c1241341e1846d06f2394c82886c90dae3d0c59f4ddb97ce2cf41bc8d87106a2f8446c8ddb1e8511b630488391016273c42388830d9211b47f98e32a0ab348c729505389da1c3a828d2730f1941363a58b3306f23edc4e786c9281d411e2ab87d498b7220c70f4b5798b61adc35a8b5698b72df435c8c5aa0831ab43558b54a07f2d041bc874b16822f8c5d586b90786022441c884708e140e61dc83ab206b08ec31d50338d1218da817c04d013d406658485b11889403635586a9174d402635586a918bd3fce261866f0e1d) (ReplayFast.packedGroup 6 0x3ce486e8f9122e606fc0de81b90cf23e3c7e0909111360334979808aa2db21bc42b8e2ea2cb10fc45e4b178b922c5a8aac5c91f6522d643d88b483ff07fc018514d806217244e34fa187c618e27c8c6bb0f2a1a1c5ba87370ec519f633e8613137618dc3728401042e19a2494c929115535561ed848a968322b4455889f232e27345a381b0935b20d446c878a8f6b12dc229409597aa2fc404a8bad087e2d145ef8111177625fc4c18b410e8e1d3c3b685c71f421aec8a58d4d10e205e40c68bed108a184c6648f911e7219ac1de83e307a21b940dc8f8b135a085c7398d550a821ed273cc6131cf101ae191806b022d34e635d8d38a2971a2435d8b75211e0cac19686e498f71d6463d50fb860a0942415c40108691e8610c90fa87971e8441583caa293184c31c513b90da31526d0c3bd0a2e04546d0817918a939e62008e78a273118c37c51378e86152a895c6bb1f21447e35d863c98f7100433447478e8e31ea6d0d12b11323a0431d80150f0a36825a0cddb223e2d02897c4fb2335446662b90c7199a46746774da18396073c07080a098f731ec2d4859f187531ee61e85a318f52dd689588990c6d2d465ba86ab0d5a2d4262ac4fb1b412d4e62a86ab0d5a2d4a62acc550d722de2653c6170c2a446204ac095225616f436083db0c76329c04c8051039d025604a89738b7a1b0400b809907d2275a04ac97308da02541ed912e8a831d642eb8541097e19b2897c6c10c764e2c11d896386560daa04ac3db12e60254236c18d00fe185c30a91ed08da446204ac38500fe16f4360863b0476007401589d7012a031c2de874f0d8219ac26b848b0872258a895c7410c2e3a02892c5a70b423332863cccd09f6323a4b9c3db12e54236030806302e940d6641937118ed3e2e2d08f8a9fa3445c1b54e758b3e321271fd1252231372e031806102e535de03f80231d0125ce3608d77215604443ad897f12e535de01580170c2a40d24b9c5bd0d82275c4b9807d013243e488c49738e7e1d0c287863b031a2262088c3df02211ed63a787b51c7d235e9b885c311ad1d7e30686cb0d39044608883250acf04dc19a4111822216ec2b385570a421cfc3458e750efa18d22b3c1110b76159c337857d1cea14843be8d768acf16ec08890c70ed643743af8fd112de159c2be868b230125be2e485c717791d7e2dd86c1214e1d7c4b98992822316ec875811088db175c6e54111822211b44b781370ed93f465e58bbf174a2f6c7e88bdd087e4232893c43f1a4d4496060829c92df11b42dd85270e8644940bc833512dd449674081cb039e00540fe80a092df04442dd852709ee11b44b78bcb177e2f6c5ee91250b9a2cc2892cbcb174a46745ed4fe185ea35f6071831c92df2fcc5f88bd512cf2eb421f8fe08edb2fc45ea8bad087e1db2236c1110b761b044b3846d0c6a18f43a0861512dd11b608890a70b76259c4b98521215604dc09a86c1084a122c24a846d03761d6c6198d7d047525ce36085bb0e7e1d0c2838c3312df22640dd89d692cf1b042dd85290a4e444c39f85070a1230cc31a8425091610e41a891b112c71db45f84957969605b2088c5d50b761aec66481110d1218d431e873f0e82185c30a85271132115c0918135026e01fc01691ed0182258c4ab897312ce25bc37591218b8e1b5c21f9174a23f1ae45d544858b52167c5d141118d7616ec242846d012e30cc1928231047204dc44c81110a4d44761b6836f0102445a88dc07f01020dba88cd117005a0634740511786560cb4016511380fe01f40e749d793ae124a87dc2f5053937ee2d48dfa8acf17542dd90c707d60f5c2ea85050b76478c2b38523024643e48f685d6a1f31d3c3b5832b0c2e1d1258fc5050b762c7a87bc43f12a939d62be868b1ce943ae2828b1ea1d3170c46b918c9c7f1d6471f4b498c1a1b5c5a4878c9f6f3edc35686a71715437e86f86ab0d5a2d6a86fcb890d7231a2742c5bb025615fc2944c5182562e725bacb750d723142242c6bb0b761d3c3b5920d0926121431a863d0e7e1d047428898a1bb1aec691508f8c6a423c31e475f8a52149c3af8d76a18f14142b38520a16f0f7c66450ab8d823fb2853c74f0d823eb2693c59f106221ac40888790b8e22f446181790e3e1a8497782851a4d423627f85cd21132cc42c9507fa3ce08ea236c73f08d941b618286e6a0c304540f381caa0ab1a1449f47e38b121f8a826c6850fc53ede68286b317113c062d3859f190138fe3b5802d065638fa67cc16707292e1e1d5845696fb20c436785c9125125a642f886e9007200c35986af16f9200e67c86b7170d11b62dc83e50a4e1b041a887410c2e0ee4740949d020612b4401818e812f11b47db845707564ef425691fb012e2fc42be86578d1a10b2273c5c712d111b604b846d0f2a15f4780446d812e0d4423684e71bd6115c0158029002e0edc32b446d9f6e115c1d583b900564ef425c80c523f610e45ea8bad17be1aac2e38d4d17da33242368be70e6e1d645e4918d10e221cc43c88df06be2d1c3c750418096038c04e503f8b9a171c658500da01a33342d28b20a01b167c2d58b1a9fa32e942d18bca9f6f37ac04b4f879d021cdc336846d0fd20c0c1b748038b72020c401802d07561254742c1bb0a4d3a061b8836d05fe0a724bacbcd0b3e2f5a32bc79d0b66166c32b820712e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3a61dd1ab21752d0e3b78b3915161e642de8b430b8e296c0fc839506f61e3c46c886d137b2f149b88179245a26f25a1c76b0b7a31d43b78b3915161e642e38c3b03f20e541cc837b0612311c3c788dd0f622d0c3b786cd1c7d311e3cc81f9072a0dec2e3876f0f1e23644448c471b9930ee3b585bd18ea30ec3b585bd18ea30e261dcc3b0d9a2d0e1158b429877171c3b7878b11b2227c63682ad147930e62e3876f14ba2ef636686770f164bb46e64b35928e1cd46914a8b8f320c9491a917d23f20cd40bc8229037a04dc0da81bb072a0dec5458b350b8e1e3c46c886d26e244bc45e843f18712a2e2e3878f11b221b48978a8a966b1dac63a879907320c241ca837b0b8e24a43c788d910da44bc81a49298b8e255436684390f2224a437c88d90986222459a848c975f19bc49f4b39987625bc5e88e8517a62ce44598bcf140223644448e6a97472ef45d78ba30ab23a22795c5bd18e93a164b7876f0f321b344948a5303f20e641848e3f8dee311e33788d298771dbc3cc8325246a45f46bb91f9066a06ec1148115037a04dc0da839507320dec1c283091c7e376c653878f11b2222461d8e1f150530ee62388811875376e3b58c751bb62a9271fcca9110232026edc6090d9a38fc3c8892911b21be4444889f0986376a71fc6cd0c1217244e3878d09ae2364444889f1bb7303434d83bd087212324decbc5176e26f483089449b6f31b493887908aeb15d43b341558b3e20c4435883511b24ce49b8815506f605e47ec4da98eae15c43f24da18b8e2ca215ac6090dee0aa415a8f2b18d9200e40186a70d5a1aa45bf4b53810a0ef421c8b529af7169c74d4d23825616042914ca78b8e17245484c839e8e31b263ac6bd1a4531b6304869c98b71dac6bd8e8098870b044098890987b169c2cf8c8296eb169c2cf8c7c96bf169c2cf8bae96af262437d4b53898612325a8c8110c1236da5a0c60d0d962c5e125864c955b0f64742496992d214da26bc4d729192a8e4e4869a8a1f00ac2874a27a2da44ba4dccc5b101526de11487ca933b10fc1e18e2f1f1621640bc8879218a0dc24bbd03916ad25ce4358886929b1c64147843091af1d2465248b58b2218aa44dc3c31a491f6618289e48cfb18d402a823a8cf30c2c86c446d83760cd21a8c8b50bcd07fe45786f68223142c1fc83ba810f0c9447240038006021c5ed8cef012b48d455640878006021c85386c11fda1e646808095144e2e2466d8b750b8e19bc3448d051f6e0c2c36788b11f65021e0018087012a0c944728ac0810f021c5e892351545021e34581111e02021c3ca86bb093207fc8d48bb712ee2f148a5855902f244ec0df40878d16021c4698a5a810f0c9434581111e02021c1a88c4309921e6424c91f90faa31d444c855702f2235a1a8c3250d163c0427d91f9066a1f5444c81150aae05e46d44087a46a2afa001c003010e2f2c66692351539021e0018087214e1b047f68799012a2ddc4f98cd7064a1ab45ba86d70cde1a241a88cdc810f000c043809501170c944728aa6810f1a2c043808a837f21fc46c8b168117234c52940878d1604440438795235212648a64087864a45c46bb868b16a21dac04589b716be30ec641830b194e132436686f9115a22ac494889f232e31b45a48499010e31fa045c325246a1a2c3cc849923f20cd444c8115036a0e541bd89451521000e001808b0d823fb40df809516f6281c67583250d5a2dd436b866f0d1233c41a8c30b0dee22b48c388aa837f1e64853408b800604443a38b53037e025462b90c7140e022c5058a07064a45c4653843f16f61d3c3b58cf10d9a2d04844903f06161bdc33a919d19d506fe34581bf11a629520dfc68b16a604443a3874f0ed60c946bb9171037e26e45b08c3d194e46a421f8c8d16821b3418586f70cea32243aa874509ee42242e68c6f010e12620dfc68b037e1e548d48499006217344e541bf89f60c9434581110e8e1e643b191f9066a1f543aa8899022a06d42ab8fa9072a145c1bd8de910a5021e3be867c8007000c85389730f32025419288e5214e1e643ce8fb70d823fb41ed85bd0222171c56189550d9a10e4494848b0926130c20286f50cde423c31a861508da162c4ce40038222021c04a90df000631144e0843f0b8e4622045c6892351000e27d874b010e025419291711aee1d3c2e381bf01161a2435d91a90cd6007400f80c3136225341a880031c7e175c21f91ad1f1e0ac489141bf864a23944aa8117887e2a02045c32511ca2b0a043c1110d161e6446984990baa3684527896f1bb6167c3b591af14ba3ce486e8f91037e05e40de8b4b18aa21cc46f8a01149a187c0cb843f011645cc7c78fc1202e19e404380f511361f6408b51af92aa46ae21f8a4c9b431e6419291f9066a1f5444c81b50aae05e41ca837b0b3e171c3c788d910da368445e843f14e946264aa8d4d194646248d4c3251aee45c465386bb229634e431b818d26f519f63a787550e8a143433e51a786161bda8d0c4ad277946763ac872d0e8946560bc8e5e96eb0c943608b75031a45c46bb8ca70c6a18dc1ea91b0a32705e41bd8e5ea31f10e41de848aa313327433d8ca29b4313ec42a886d1b4214528c3c89f232e2d228bec32511321f2a8bac86b0b2945c60998239066d424608a83348117171c4aa8d4d148e1e64853861f0ed6) (q (ReplayFast.packedGroup 6 0x15ac10a498591123f224bbc79f040216dc9b049758d1a224a4b9d175106120362b3878a857f203415f446788ce1bda4b4c7550f2e160c34287609253173427f8c090f1521be05d85da90c31e5c6f947ff8b061d821a2c3450b42168c6224345990a16b462942a9a4f2304a019c4e10065025627d84ff18f101ae2d08cc68007000c035809517ce0c94154406b812a01ac1a2832517bd01ae0358345064a02545f8476d8f3a421a035c345064a02545ea897f13061ffc03585bb0c121aa42e38d1b0eda2eb421f8d4d17da2614364818b0f3a16ec397866b065a0cac3a08737026a00b42018f870cc60d9c0da8705072d1ffe04a8749068a0c7c192860900d616ec5e48bd509fe222c437937114be05e409593588ee721c421f87728e571d643a286c78c3238f2350c8530a2d0d161a2809505522f7a2b3c8610a6d151642487fe868f2ce49b843458552025403583450a8a1d4428285c710062fc43508179068e0a141b5837b0f1e236443688bd087e159a1a3cbf10c12171c156834717e622946f5887322ca2eb2350cbf110060db41b88c5b06f60a143ac907d1b6d159e68d8bac8a8b0d14035809510060aa42a281790b8e167c5e4880b26e20dec438836b10f20a141a345458b8e200c1b6837106f60a143c788d9113e0d1e5f886090d420ab421f8bf31bd62eb21a2c09517aa0aa62b3806a83171594690408b8d061b1a035c095000601ac045832517cd022e001809500d62f9c4728ab680d70254035808b17bd01ae154808b00d61cbc18f85a7012a1d245f8860917aa13ec2e3888b10de236c2c98da1087e2fcc3e98bac80d70aa4045809517e218242d3809510061d24001819717aa13ec2e3892902f23154035877110de21c4439837b111621e446f836b068a0d1c5a48b290f160a143f48bed17e61b240c5843f175a1f4c3958d8d1c0e15145c949298b8e18241b6837106f60a140c582ad1b6e10fc5f986c920fa2eb43ce891d8d7a2472045c3250ea60aa404a808b19de1f2c114889902f224a467887d318ae44644b98e1e925302548928cef101e2dea045c32511ca0254560809505520c9447285a70ea6022c2e387cb045222640bc8c5510de21cc44188df1c3e2ca454087d31585022e04a808a90af142c30c89ce901f1b3433b82b490071adc3548b888ee3169c2e38c5526821e3a236c5c7154d0aa604a8bbb012a323c64285c70ea632843048b690ee245f40bc82a906f6188414282ad19461f4c622843f117a27241af42ad8d9a2ca4938869c855305e42e3859f064a1d4c3a4878f25de236443688bd087e31142de87d319461b346db82ad055211b449447d38f3a06ea15ac6b70e920ad441a8831194a22b443386f7054e31b215ac2b5115a222444f8dcd055a31b204bc2e10fa501ae2d3874917922f544c0897d17e239cc27c85c326e21824513809710de0f041e3814910ae222c0358ae88fd71d244dc47718d6e1aa45b341bb8d7a3eb204bc9690b2902560018097012a1dc464381bb15511dc604a80970006331c2d08bd7012a025c0018cc70f320c94913917d195a0cd40bc81b5267a202a15ccde91155025604b82b917b60ae404b80948d8f100433342b9a44e025c3f586c717960ae45df874909fe17348d68ba485732efc27f85cd057206ec52a42b98ee21aa459d8ba5176210fc1e18593057221bc1af8883055a3032363c7eb0f32025c3a68003064a48d48be833502f204dc0de81b50e8e26fc1cc83950d8e1c141bd87d50aae2a744058c49133a31ba3f5c0970fd62cec04b87eb0b7a1dac63a8bcb04561aa45df8bdd0b9a2ef23f5c76b0b7a31d43cc8097064a48d48be91f9066a05e41148115026e06d41cc839506120dec40787710fd6168454247eb96e21fac4018cca901f1aa454e880b195e31bc36684fb0f1a236444488551b9a145c3379046901713fc2e68c090f1d200e36686090d52236446e8889101e227c3d88c0d05861a6c5a986f88fd706c466544e7813238c2242c083287905563cc87ea812f489c04b800302aa26f4273879912ea2cf45f18a570d5a07e40dd839517660dec3a592ee837716ec59a41558e92025c3cc874d00061dac0dd896f101616ec4df86a510063cac24292ef06f62d0c3a48485106a23640aa8a0111662f3a401c74d0f32202c2dd89bf10061b1c2cf8aad14a5202e3a4876b16be200c79589771016215c5d181551743296c545c68d11a505563a48609224e349c0aa8ba090071d243cc8803106a20c497788d910d60dec3c58a8b1687367c52d4a8b8e9218243668bd3178e13fc0aa88c283771d2404b87990e9a0c9491a917d1aee47e419a81bb036a08a408a8137037a0e641ca89bf06120be41bd86a515162d0c6ed8747106a2364653878e968732a44a28c80967305e40e54b338d0a126204bd2270f32000c04b89bd09ce2f3452b81f9072a0dec3c788d910aa21b45e08be326e246340bc843f174e16f40e5811502562ba45d949bd8f32000c192923522fa0cd40bc8137036a0e541bd8a9f09ce1e3c46c886d225e4dc463840978ede1e6400185d516722a2c5a185c7012e296c0fc839506f61e3c46c885510da2f145d589bd0b762edc2ac83c31c5d025e04b879903f20e541bd85c70f1e23644368c4704562cdc6ef8b32812f025c61cc22b1479025e2e38c39012e08f461d49fd93fa) (ReplayFast.packedGroup 6 0x1f44291443da50a1a5221dcd9d0a3a10ec092813121ba065c8f98511080e063c0cd80cd0bba0544900843d1d4e0bac4258560887b03346b0443b8f3e079c1cc85dd019a47cc6ce80530a3a157486e920f09021ddc2d9879f03ce17f4258819b032e1d4438380f107be106c203843b05d61eec21e883b0a2220dc2b08fca906f481c1409066887b01fc081813b072a05d417c8d16887710ec7628eb300fe040c031848f027510ee2d9879f03ce17f425880f10bba4d5417c8893087601fc0818d17231110ee7668ec91d4e481c68b8837010628c44fb89b5142a3b1c21d843d0ce20fca2aed0dd03ce367428e8053032e47cc2ee8511028e157408191888abb07540a3819b019a48040fa87fb260a2194175855d0a62101c762520f8b661e7c6ce819b032e47cc3a889bf028a1a543c34d619ac21fec982886505d615742988ec4a40f144441d855d0a563452901c3a109420fca900c0cd1d923f2c01781d50faf1f5c0fa4d9d9b3a3a662bb8e509b3b079c06691f323fe374c0d3819b032e02142ee85090fa23a6401793b70f761ff46b081531b3947fe2bd8176a3fb04340ab50dd83ce1e7c86e51f58112292208cc32106b903d607a81d5034e00dc08c81f49fab0cfc7ea4f45867e3d128f9c5b30f3e079c20e84210c0547c6023824104761b0c31a51ef94aa172452851e98f2e180a10fc21f05fa09428f2d1a9008e02e494e4141808a05028f0c4b507620fda8eec3ab0f69476e3be82d6a3b31afc16b45cb8da6172c3c551d78202054a8eac30504ad474e3ac84010cd935262e18d488adb1e5c2b651d19a4600b408e8334a39f16cc276879b0e19366e098857f0a49304e6cd878e865f1b3c57f8c1311120dec456832ea3930df461051c58e6e47e24e5c1b106f6272a8e1c87711b9470628685509827285c9768c12a37f07e41c851bd84c61bda701c60910d221e4701862488cf23743d88466a3730c5c3ce83969f9b3f3434d47ff8f2e1ffa411c8230b292d463a48b50a3671afc33551af99f61ad463451aba47a09528d4c21704a10fc625083a107e111e607284ad08f2027c00b8452a33b0f7c3618906a2fb45f43e25173a2e600c28c4c1750275140607a85010a6d0936126864c92b316a44ac518783024dc207dc0fb01ea145a603c4f90a6925fe603895f8f8a25fc4af917d8b9200c23f6c0d30fd945d601889c78f8a17242e389c6a2e71724481516d87be34e28b2c5c913bd4536032806322970d0419f8fe49c37050c0b94c078eae25fa503c5651c35193e563864e921b15c460347c5940e1f14545890ca1eb1aa4444889f15fe380e5808229050a0b5a501c6bf0f3a0c5c38849fb90aa25023e2c7c513f624fc50349fb8f8a1a1450347c58f8a030c06086e893970c241c947c59406281c3e2803100ce019403189fb0d9e380c7f490f50a6624346c889ca84b7181c35788d911b6237444488850f62096a3e2c06700ca1f1289dc6c31c4218ea893c3df120d405e4e08559140d3d963308ca898db16d47b2456d8eae15b2587c09b161d12e635484b896031aa4636459b8f3e166a4ecc9d916013d063628f409ed31e547b449918d522642619c6c118652b9e3619016891f1e7c573448d891e1e1424649999332000a698c7491a6127ae2f389eb0f1d44662008573086943a618a830f018d43762d9893a8adb15b43b050c78aee17f2862c329066942ee077931ea14f0beca0250938af63fba847d0930e1d42268448d050d6231a2844c6a70d5631aa843c2dd05b60c3c151507d8b8e1e3a830c07d0106124a823c7350e6e044a81fc0df014140e630a83d70c69255e4ab81c8a06b0e2400441f1840207c2653c3eb194d40ce22b8008a02f185c1178636844f089c1514fed80a60502652d03f194a33327ecc02d031a44727e4c50b07753f060a781129f5b17244624db7847236da15dc28b0575046693d81189c7f1d9471f869893331dac4cc4f998b3e43a27c8c3d70a0e149a7c3c7591f313d1e03f808106e13c867908c8f0b523112790c5a70b5a315a744c6bb206538be0418e2e9d0b38c43c34e3fa4ee2e0c155872885430864150467d8e82086c33e4e3d82120542178c02705e138c69b581cc9c5f0eac0164e07849632226f9c31705b9377e17f82a29b9b37345a243c980c604341e481569bbb1d0c19a4ddb8606094a56ec3070dd5025604a8add190936de8d88d231b6d375e35c82c29b9b2e7c1458bf09b6f048419a4da19bae18da6bbc6370e82185430b83371a4f04840164d23864e0ca40164ca787ae329a663cb7b0b8e2dda657c6eb0e2532b675e85331e4132a61828252994f04dc63a4ca58b9232aa63ac8fb066e0c9c0164c6f986a1b5c61849998b6e266262dd247039d312604d8ddc988f04a419c4c3b94a617345284c15994e2a742e68a929813206446d4bd3982a0a0413e826b1dcd13662db84d8820f04140838744979b2fb45dbc67517e52c3e2de817a945b168c5c749b1936228b450386b1161d2e9e1c280c6974b16dc1d34ba3801e007c030806707da10ba5b3c00f003e01840338b5387da10ca5a1c6cd24152cf625d843483cb476c0f2844d23c92cee27d85a112e52ce63ac8664933b16dc100899c966b05442a84aad919610ba513c735248127260958170937b1cdc91144b98c121a6a242c4b9090926e62c28214933b))) (q (ReplayFast.packedGroup 6 0x4494e80f593aa234c4c1407387e201cc05e808100fe19bc56480f50e6e0dca1f8c073017a008c337825103df02f4040807f04862b22039c1ef00e503d605e80bf0dd6008c12986430c8a03d20f7c07d0102446c00086c305b102ae86d8645226901ce03980ab142a19cc51180bf017a006405a808100fe19bc2ae8677146207bc121c7371cc102ae0558011016a1e5433791c7084e108412140ab817e02f400c80b5002219bc2ae929d0b123abc1fa866f1d5e02d4008929d0b12020c03e87ff01560fc43b043f581061d5403e866f0ed2471c1f8c3f10efa1dfc248841d20c10fc637083f107ea269c33889ae87eb020c1fa8a05144a44844f843f58ce227e450790f713cd0fc650e89ff143227b487b89aa85d736f44a8407380e602be175866f015e03d432283739266288a07ac0bd017e1bac07a41ef959234f207ac0bd0046094c0418eef010206bc77c8641143102be39b80bd0046094c040807f15920dcc0578a19133619141be8ee8815f362c05e802304a602fc04086eb015e03d40d7864506fa26520d7cee50d2e3be207acefd0d2e3c5a057c0bd0046094c0418f131d6a0d2c7774073817a020403f89ef00e61cdc564407393de02f4040807f0cde01cc3318741159101ce03980f4815702fc05e8df880e702ac057814713de0dec175866f03de1cfc2aa81af0c7e020c03e8073010201fc4fb8a2b13c614c42998f271d263b2c78184a107421a5c21f81db0b1a3cd44da865f1b9e3bd450582e91e3227aa0f7c0bd004619bc41e40f5817e02f437340af888a02ae05580bf0bae176c3ac80af0ad639ec5a940af8a0a158c2a840ab8c7e0bac05f807d004a19bc232852b0a8614ec2eb8eaf0bba27dc48d8e7b16a614442908d210e2e46dc0558e9101ea3b52055c08300fa01fc2ad886310ca4a443fd83f507e202bc0558ec71d1e3b4c0cd81ee9cf719bc270843496a70094008866f16a5246e2da85b3123628aa232c0bf0bb511162328444907b0944334446593de02f4010808100fe2b240a881570e861cdc73d44458c7e0bac041807f1d4e3aec75a858f094e0e84232883d0889119675d80831d6a01fc753858f00fa3a1c2318eb708ca27da41ecec5107911963aa80831d6a01f474380bf016a0094008845b08ca3ac41f689690c0213d24f7cbaf13dd3c6602f80d125953b1696483f29d5f02fc2eb856d0bb534f688d8df693df02f4011807f1306397c4d18d8b06fa3abc1a182511dd12756040807f1a79246e4e28a150106009400889b507da0f0c21f8f1885d7246c4ea807f1d8a0bac77f89ef13ed3bfe03f808106e20c944c149ef934606046e1893893ab01fc76280811dfe020c78d80bf017a19bc3aa89ee9237275448d4f1f8ce62852175c0bf0bae01fc762808305d627da4f7c7630f2e1e5437385d71e460bac34b89ee93ab02fc05e80230dd6094c321cf230c863bb248dc0bf0cde288c48d87670ed21d5c4ff85d913aa172478f491b8b12246a463c6c1118d48fe36086349c43047c0a7856902e530ce2dc83e51c4230ca7b9c2db05ba3dcca17523b892a12441de8439120148e616d923581c6027a919c617045e30ca918c3790b5620d290ac74f0ea64852916c3c3132107d62f181d903e948861478398a43f2ac42648a809bef36f40004d95882615526c6cd8d1bee0d0c6ca521d8b8e294a6c6c341067e363290dc3fd0aa1485ea458664a42b0b3411e41f7a76e4c1c0fb5201840217f2241c433086a480424182b2852f03441f88463052d48463038db8a41f2d5c387520789e21c6285dc6df2175480607280df086947fe1be83771b0947ce0d892ed11f146268ea8e690e2145de1848e0280731d4401c5159860649548abc251044247e287fc22b11f143c61db949c85770dd415d50dda47a3a5a863c29b06e1429e02580a4a0ff0c9c8fc48e78d8608d447350678d8618da81fc5b907ca14825abc4bf214d20b65ab862a84cb09944168ee084cb40fc132825f215d40fe851827121b1159e2b3878ea06313e499c85c90ab2159a7d3c78505b1010e021903e9f3f374c2d9856300a614827cbc94109f2485a7b1c37d06420d6a6e0c4ff1b813d661b5810f031d10ee25f843a9ea71d2c5274f3d8d8218f2764c5bb0a4d3ace33886cf24153a8e040830121753a7e0d381991ea53a5e18182509bfb0c041514dbf9b7e09f413b826b212d36fe6df825d04de43626dfd0af04c6428a6cec5b90a5135fe3a585af106935863cb85790ec128d651a90fd22ae19248bb4a35946a43c432090fe946b19143219158927724ec0cf81991ec524ee7ac81a72061212e79e8f9f03363e9a41dc22b17cd1f6e023907e8be7158467e867519ed158633986771a0515766fe80c688770c1c373431181f2053207ac1e701ea10ec3cf839500c61e7c2d9851d0c0617f41cc82f90622370c20d8893127112066bf82a285d73c7c2c78f1a81eb03348f9843b010a07c42b085110bba03d417581e723fe1e7c0fb87fb0fb636fc2bb85b30c0617f4240855d1d4d0bae2ee80cd087607dc3fd930505d515860f3879f0b6624ec3cf91f3087602140f881e723fe15842d9802f218e20dc2f9855d09023e5c0e987ec906f07543f645619ba6079c38385f30aba15842038e9e8e0f16cc86345619d463a5c2988a348abb374c2d985f30a4614240a944818b66) (q (ReplayFast.packedGroup 6 0x290634285590aae29045b6868b16d6489439b824b0f5e08a48fc8b36948315646c88a4096bb1bd42ef8fb29483489c5204a3f8cde2da4345868516c62d9451f8d9116ba4554367825a9d5f15644f74ea7847a090435f93929b7712fc373499b9b76266a749c5ad25dd3a4674886f6848710041214e919156465c3c84e8f897e2b72743c65b23a939ee1bc8377169d39d670e90069cc30054013813c9c2f03840514df996524bb44c84c05a93a1232410c79f137d128e2518c048ebf0a2c3af47098f36081c384435b8d3a20841ad4dd18f9208d45074dcf81c2353e025809e8a3f1e1428f8d4f066d0a4e2b982929ae3314c35c8b768b2b167c2e38d710b2936ee135858c93371634134825d1dc11c9e3938731133536760138013047d115e26486f487730ee422b4b518d7a1e6c8cf47f58f361fd2130c6a916a1097e13091112182097c79b426184c23be413c90a49ab73bd42f18ef09a7b3b5c2f18f329a5b1e7435f83170e31344631c8741066d34361e18e3298b7184c33f8fa098931dfc24a4c0d8c32100c3314baf80a2011c0b94b5388023432157c5b30c05081610280b2854f0abc7c08f6b054e3df259dc77d07251bc627091ca8ddf1bbc8bd86f122791bbe37786f322892a8e5588a8f0ab22a6a23dcff30c1a11ea512c6af0ce2181c37a89890c45147e1eb83eb0a3e31d250ec329024234ea3afc6a70ebd28661ec8d9c942b0f7c292873f1a71283e361863a940b1e7460d49ff877a10e458749f985160c841be837506b527c608d897093df13e41e185ad0a2927b61198139066d279e362800293c7449473a8c8e939f039404e49c58d8a31224d7cca50f15202618380c688fb038c02680a125ce16f4404831c856f11f45c342af856e445415790ae856f0adc15590a8935748f440249a782c2054a4cdc6c5074d246e17a891a932b087c9b782da8093012494e498d81e226324a1c2f5128514ee29d80fc931b0bec98f4943858a36ea48dc2c50639225e25e83f683eb035c0fa488d8de6356a432c79b0e321e1410a486380c203a4063483da722344225bc4b721e11ffe2f285df20dd1c5e028813c8d3716f4245469380aa0fb233ec0cb112d197e02981428c87006416d4641a6be133a2c6c58d21460a0476c458d84ea09dc77b43f1a296385a136c67d04790986130826d1dc5043e087819284cb099432083f10b1a099432083f11db51906132827304f20984773458d84ce3b622b6c5af0b6231022aec505139d101e09b840689430f6c91f449187b63cf2203c5bb2225068e36081a286b3020c03e808100fe02247bc8f55087e06044cd42b189c60ac21aac5770429068e2dc83e520c1067e1ef90ea804b16cc2bb8d2c803300440118240800315b449380190ada282c05f808300fa01fc0cf89f70b3e0d544da80250b7624e451586ab087e00044f185d30b8646347328f8f20be21cc0d18838800302fc00c85d70ada00042008a2314560d64203819f00320d544fb89b5087e00942dd89390f0a282c33784911e8e1d0431a8f1e8923020c03f89a30302171c82f4359833e15fc2b680250b7624e43bf878506aa26d400c8a0b13ee167c041807d00fe19bc355843f06b212441de83df142a1d2430484a10d361b243878a310992223482d81a31f191286355807d010222844528883108e3034238822901120b6c4a8449193ee282c05f808300fa34bc4f185d30b86454c8b584691f1d0d660cf856d06b1009600c856d13ee282c2e3856d033e000400c8355092226d42c68a0b13ee167c05f807d00fe175c0128a31094213247c990631ce248bc0f3819b127204ac0e4402593ee02fc012855d142a0f7c66490eb07ed163603e80211306275409889a318b60ddc49c455d8d6a1d2441a883111b221ac5158dc11402278c2008a2286ab067c1aa856d000216e4248c407081a14a41acc13113050d56041807d07b21232175c43f0d562a8c2c942b1810601f41ed848c833f15b400c80010cde28ac50589c50e9602fc05e808300fa02044fb85d70b8e13ec1aa86e7033e26d48d6843f22463e3c15882ea833f27142e3874b010601fc35e84911272067c77f89a303020ddc82f86931675067e49c807d00420044040807f20963dec0c0819f13463ee44ea814286ab27144fb84fb1416171c05f85d70b4e1d2c1ac89a30aba060449c8355136a124435286bd0d8a1b045188951142a1b34145837516a10d560418081235a10fc1aa91228923020c03e85bd09211576041808100fe412c834869720bd1246248840720c10d664e2874b141602fc2eb89f70b8e13ec1ac855d14450d66040807f0c1a1b5c5009069225223641ac858d278115b600080bf004a19bc5d789d107ed006600080bf004a19bc00c856d12d20fda2aec0bd00463d1c39b87410c8100664fb801906f6446c1be89a28033370c49c80bd00323bfc1c34019817e02f400c80b500fe446c2ae89a3030209ac81e464184a219922c6c31f06e2268a2adc7370e82198a250c6a7145511166e88f9c87eb3d74815819f1f490fc6136827f04f2425a000c281000107be27f859481eb250c4c640af833e3d7a039c79d1ab100063378073015e0004011911b100a07ba000c0bf017a006405a80011b7a15743738666815f02bc05a80110cde4a7407a82ee86e7275400040738cde0fc403982ef016a) (ReplayFast.packedGroup 6 0x39d419a8251017a0c1421340dd9cc603747bc8217008e018473a830d04a202f455688cb066a109e2ad83fb1a45017e02f84a925950c362138f7901ba0c34330842d0a5b12cc8364427842e3de406e8e7523ca10540b48654861b03748f28f79042e0c34213841502d214b473a8655866a43ec2ad452d842e14b46548712861b085c9b78251060a3de47318cc9061a104406e855b008e0a7c35f82171cea4794271821f05b223940c4430d81ba3de410b8047085a3d943898d6f1992379414f40dd81ba398a0efce270a4903769b7925501ba232c1c840dd80c2011c10b8f7923ca19fc1208251017a134c7c68f9d0cb6195434286830856105c214884f042e094416f80c5017a4954120821f0c424dbc14f82a507260e4468f91d10f3e07e43a1810f07763d249de845b03be03743c48ff881bb17040f080dd0bbe3f2c811900f00ee3e4a06ec0dd03bf1e2480e40dd81ba0c3480990231f9e077c805484f80c2011c10b8f7923ca19fc1208251017a134c7c68f9d018a49549b7865b0d0a1a0c215842907261e7c7be44d3a322366a186c0dd0de6134c186884e9f3b0a4c2858ffa9efb174c80f901b1fea3df48134f499ffa3fc47ff8f7d200939d602382410c2647c270ece1d1cea3e747a44f9f8efe0e627cec46920291bc636286f09f27017c4464297806e069c14b4f7988463de27c6c0470fe22ab268fc2171a3d3026604834c9ef33de49b78f6f042e087c8f292551cc6102c2ad8047066a08ec120863307b60b648df81889efb1bcc1484f7b87560f6c2294f79860a46a2269c49f0de6134a7b7c8cb155b4dbc92a83908d974254845864920f10bae2d1860d0d960baa10ac21509da2ab272bce570cbe18ea244c48905650ba61bb8ae4852333c466285591945084610882e905213d7e7d48cec9ebb0d9c0874f5586fe0e641018808977f17345df49498686252279ac05b00ba3f9a793c34320053c8e08d81c89e3f40642d785ad15f9223624f888c9e3749a40e44f19a48e072278bc07905c24b32789c7370e821992781c09b0d8a275a401c80318be1ae45c048038d6e1ad45ad472390062e043568cfa86bb2074436835d0e46466a77fc4c90df53bf603e82d49df31a9c07e4e1b801e006c0308e1a9dcb2b9c7b748238b5e060427d811990460462759c505089d3a8e3668e908307033c0c14e7d829e238a736c7370aa1120639b872f0e7a1d0c2404e3f8216055a71cc37d0f1d389e08f812f005935ce0778d7285271d64149455d8ea2157215dc6ad057537062d18dc097a31abc75944678b66119a570c57f15c12e6e3cf8b9a89df1e7c5e8420589de0812393c5b50e4d0b1e1638fe0981b1d646064df3a52e38fa6e7c31723b137160ad8af098db1afc6f94b838f2e31b20e0c1c11b9d12162828f9e81eb03bc1838485265237246b980011cda01fc6e291b71cfa163c3b583891c7201f43bb8ea305b22e0c07a8e26936300c44d84c838d52320a44dc6a911352ef63548bbc8fd71ad43f542ad8d4e0ab2692c6a91a4918a635a8628891f15ec24740338b6a00ca6bdc5dd1af531562d08c5497e31e7484d4bef847a090410c8fa697b703841594bc5a456063a0dbc0e1036d0c46028923683b7076c188447d859a11f22fdc103037a063a180c3010bf52e862d985790f2e17e252dc79b210526f63cc89bc919f0c0c12b469b8bce164c26184390d3500e635f803884b7162446740fd97e2296c7728bc501fa2f6c2e48ba117de234c82a825a8c23181c30883ca9dcb489c5f84ec78f3a0c6c35d8689240d3a9e2e4837d25dd37863a78de0983b1afc18b8ea71be52fa636782b897c710dc60e843497432e845f84bab8a56175212dc66f0d162fa412d8be295c304bc1f0852488af1ac422b4acb8d1627424bac79916652186338825a81fb2fc4430897517de2b2c2e08bf10eaa2fa47d988db110a1b3c370875701fa2f1457085830496096c3288be30d1640a4298918495c32fc4337889284b71b3c12d8fb290671d2c41944678af2148a07ec4670b6e2d2c68a80fd03f6072a3b4d1fd1a2a148a233cae117562b2c5f887970b8225d45f780fd0b0e3b1c103876917d21b3c2338fb294431e7c2db8a21132d3b561e7852092e716940c089729da716dc90c4acb8f3e2b2a715c78d24121be25d5c97517de1ac471585b517552b2e5658a5a9d9710043ac85050a952f462db92008ed319bc3b44acb8b0a081c5e8897517de2fc46c88ec707322f145f486e11cd217345654ec78eaa488a762c6c5137d390e3038b169bff1d3c6ff4e2b92ea1a947158e429ae712cc404497592ea2fc25cdc5b321251fd63a887f495c32b843b58d73173606045e847e38d0a1f8a6edcddb0f8e0daa75dcebb1a061b5c6824ebb8d9a1b3c680498f8c1a263a75ac379011216c48d182c29d63186c151498587b634e237ac6af0d9a26144c842b985721bd2512c6cf1449331e907871896db15440808b348aeb1d5c2ba4b658d9e285c8e1864c968319d45a049bd937a47e25b1c6cf1d212d76021816c969f41ec2f2910694830df45a74a3f947e290452485a70e9619bc3768b891f6e1b345b18b850c1a2c5c43b888511ba22bc5ae4b638dda3edc5c4866f0bba19fc5c08b63169e2d143e58229198e2ef25b1cb890d9a1bb47db837d23fe47cc5678229188e2d1259bc3212781)))) (q (q (ReplayFast.packedGroup 6 0x24344e3400f801e007c3cc8df50f7e240a00dc671065d003e43e801f0afa14ac3df801f001e45cc3e2400f803e1f54337879924461d5439a800f10fa1efc1148dc90b66113c60d86310d4a00742c5400f90fa14ac3df801f0f32006c007895f177e488c26c8735040204ec728487d8f7e23b400f917d0f7e007c3cc801b001e160c91184d90e6e080409e83348f7f007c6c88f2722e9162e00f8799122e244c197891e89b3007c3cc92230e6e3b6c476801f0f320cd44ed87850b6613622afc9491faa3f5a061c2350d863682060c79f125d019e2da8c2c80cb1d0c73640638f3e4b8a00fc01f124501862128e36803f007c2b9855f19923d946af87c50186030403280630bb2172403081151a6a0e1c70c899e80c317248a68060803f157c6648f6500ce018c00f8d6f1b61018673a89c0803f157c6e5811500c2018c0ba81e719923d943e289c1003e277c574885510fe35244f9401f8abe33244e08dcb022a0184031817503ce007c2ce8f650f8a019c73785c10bd221fc42a851709ee0a4c50f824b1ef9157e7b2897f12be281c49180630ae632e40fc8e1a803f3d9400f855f12fe281c4af455f803e332449142d386464f020c3ce25066d02de09b87bf0e863b2200ec79d1b92003c00e8b5d142a08fa00fc58b05023d944848eb70b160194030800f003a007c3ce838f1d522f4c05b823f0cfe061c4e38ebb1361061e7b28909030e1f1205bc06100ca3adc00f838f17a624247b2895f1952162c754879d0efa1f1411a868f016e061e8b2806100ca3adc00f838f17a624247b280c30bb21df465481e71b621f142af841f084a122c49a84390b5617a443f886d13be46344f940b792be030c05b820b0182019c032800f013e13d416c8ba302ce34d419a8eb10e6e19b436489c71361007e7b289091d6e02dc654820b0b163724061806500c2007c00d800f003a21f412c8b5d0f0e2d9c5e9862f047e0b4c50a86c51ef213d41f68ba302ce34d40c985d304f609a47d8903b219e3db486990d1030e435a5b3c01d001e096406080b71bc20b3c0b38b67063921f67b289091d6e02dc654820b1b92030c032806110fa266c75c8dff062e3bb419c8c1b02ce1b146f84eed9eca24244af4eb99b92030405b831d0e0a306c4af4eb78b163d94484895f1d52276c4918f65018617643e2806500c6423413d82691d6e0e2c8b28fe50682438a75bc06500c22f4c83990d7084a178c86949db9b92030405b800f003a276a754c0c300ca17644e38cad84ea09a485049db98360e641678f510639162e4848f65018617642c587c51d5232b4032806300c2178c4ed4ea980ca018c0308ea906863b422c5c9091eca3adc2c580c300ca01840b3895f0ea60ce46f085d9138e3bd41318f0c9bc3372406080b7001e00341c782cf063a37840474eb79eca24246d8806100ca3bcc03183431d7136c680b89de995b24247b280c30bb2079c4848923211a36c44ef806500c601846568eab1d6e09ac2128ebc9b6301940308ef51e5a09ac2128f32995b019c032806300c214cc78e8eed084a09ac65649099952019c031801b001e2424737813d11da0cd403380631b6124267b289089efb01940318b0513f93de6061801f0d8a114a7b7c37712e5208e1bb88228997132c9474ca9995207e44914e75928a277a654cca912452d76007801d16ba08ea654cf65195232e44af4ca99952248a502c6bd140935563608d549c0b39d419b4b5d9b92003c00e82591c0921f65ae826910f93d967b2858512453d9676d89229ea3378411f4b9d84f62e72654c06300c207e46544f49911e02243f981b29e4f161c76dc06300c2081c0ba4d1f8ce61eda5b3c6bd0d76347c3818b669ceb1d0c72845799ac215e439a8e509c4b1d0c2934781826e1e026f8c4f5174535e604d86c505b935be4848e6e9abf16242b989de9a3f019c03084350d122e8a664c57f0262372a65cc06300c215cc0ba4ca9825205b25e5c1371bba3b225dfc5791be2257a26ccdc90036003c26c813c973b098c7784b5d80c221f412e8aad84c63b6a50ac6bf183522361a0833f1fcd1c362d9870c905f16cc2fc46119e4e4392307c60f0c210d562d983548fb30dd41bb8ace8cd3432c1348f048ab71d0439b873d0e8619a43ec855a89a715fc41787410e6e1cf43a1813124521d442928dcb09a602f46c589e505de05cc211840b0cd1134e4178743111a134a240c2ff090125be5a58b5c89a72b848e883cf09a52236193882e909f1b041f285b91c491e2634583df0afa1d843be877f1af11e062dd85288ef71ccc39a857d11a11bce3a7876b21f23e6a330c57f1429196e30b82170c6d19564c884459abe12e21fac3f5088914c63c28b9c884f1e043bd870e87eb0fd40d381991ea10e764b78bbf17950aee40982ba861b339465c8945192d016e7b7805a85bf0a3c66a405b80b6398a14fc7490e96325a0f0c5770b6614a2087d1910a4d03761ce805e80b74794023830d0cfe347c3a18217048234d414f865b082e10a433780dd028e3de411487e308561a0c0b8821f26de094492a80c505be0a4c6cd8b3b05b2081c0fc85d9021e06240f0845b084e016c29882910a5e44cc8ae86f322cd016e02d86610a6645e483291830caa4502330d15b20b2458c898865580ee2232213c341197233148f98cc2861b3de410b804700c2) (q (ReplayFast.packedGroup 6 0x3b4a157c79f055d1dee345877a9c631de471844818c2a3db21b2c365090105fe3bb82dd02fe0b6a34dc59f0d3511ee36b847a9f9b1a9c7e645418e7e150244dc5ad11351fae2d687ea977f26a45df4b91a2362e424efc9df0265054e8eb90c502a5270620389c08feb1afc3fa500780a60fb259ac759080214142b28b349e033a6468c4adb95b63c02802c5570c062a8a801cb7120062b6c1458c16a0073c041458c019802167c6014ffd96ea321a780cf011915272e36688ad11b2272c37b4fcf880e3f3a74cc3e1079e38644898e989ff714847fd85289a5f10043ac850516da34ba7fdc5071c3122662e288989f3730649104f279e5a3f82688c12b0b76072a583c5bb160d255e36690b8804b00041ef80251a3234440928507123d156e09487530cde23940fc83390ab63fc42008047009a255a6bec66f025223940fc833901860c9c19482391e4e1df43c283950732074417c8d7c816f04dc05b8ec904723e6a687c5771a1d2c2e1668b0a9ff30f6c91f85b50d821ce460d48d187be149446886151c3125ce27f85cd12e53b2e2b28eca9feb081c72e4ff18ea600043378ff098b708e462d4ff18ab60fec4e34afb8f3e081c0194aed8b3e2bda2b6caed0ada2bea296ce790a5a2d4a40dc37710353f960bb810102e93f8625986e69fb315946974fd787be447a76ac3d90929148e2bf85230afe3b5465c4ee58822016c3334e9f8d7e3b946e74e03864a380c69a4e758e5e156a425c4f11ce902be4258e9f015e40b27eac2311e4d3016271849107b6261453392e70c2a30127e8c741064e0ca45a6c6e51a712c1e09b818a95db15b45834acd95da2b341bb8b4c95db0de41ba8aec9adf1f2c1928d6e828b3d740a283349f9f04dc5e58fcb866a3ee61f083cf138d3ec63a18329166904ce8fc83390266271a72dc9c700620cd238bd1f9066a367438b4e2788222f4a653ce2706fe329c38c4b538eb22d4a027ce5b009d3cf6000866f0d823cf41f48a069f4b23644338b489f433b9416b4f9d81c20b627cdc231122525be2dd922b025607e40e8896f039534963a88d249f27386419a4f8d8ade28827bec0510d8e199274dc9db04061db26bdc79d125e0e4a5b8cd7b1d3616845b84f6d87aa48fa7a8c7c71ea133fe7b68cff0d56318a46ac5a911aa42e27bcc6e50c710e9e36183a69edb1a9c3588c609ecb081c6dc87e1872a17f43f086029eab081c0bb4d11800219bc31c8d110c2a185c70c4ca98d8632a2775c4d71dd610c27a8c25305ee0b5a796c0b9018a13d2787c4ed1a5920ae2b5882a994f329c1cc42f5853a0bd47874f27800219bc37287c90c69225e44b870e9ddb15cc90d4eeba3c21232772d02f05b13b6e864848c9d7336bc000866f1d6f280c6968ca71db93ad630b8cb88c3b388401641078c3a041a027c04f008610da484c76b12113ace7f58e5e95f716b457d404189f217242d38567128a27f408a814700813ac68fc8ea98056005c11f49b9840e26e2157c57b040e0aba73ac31b0e3139b644c87d180061f42728c7510e8a1de42914e4d89be13c406349fb93f62362717c4351c9a4a722f7c79b0f0a17bc3874e19827238621e9c5b907ce148c29083d319710f9e2dc8507122632e41f38528982f16842d38c169c4f1e143bf87109c4b15ac5104e238d723ad270dcb67072d3866092802c840b21bc1024e03917247e2395c50b0e5537fe081813c9be3276c5c8435d86ee0df483e85c703020d7446c420ba4ae082a6f6c5631d6534c61bc8d309bc31aa47014d0f826e343c7284ddd813616f40e64dd18516320a6e5c5c71c4537260cc932a903706042d2881a9b731e7c6f64db78d9a1f1240dc83110364caa481c5b5120528861008dc3144213ba6d8c2d923ce35de02682409ae71d246dc40398072000a6b7c10f1131357e1458b009a93222447c4d27910e219c5804d258a0a1caa293c527030e14242838233045a00b2691c055011d343e09b8ddc99931b143e2410f831e17146ce8d368147038c051400f801e043a0efc00f03bd331e0078f548de7003c3794311801e0c4265cc00f1c4d32a60078ee4994f003c6b94a21801e288263ac00f198d2efe0078dd08d8f003c363472b801e1caa28fc00f0a3d2e9e00792b0931b003c4c64809801e20223e4c00f0f912e8e00790ba9723003c7e84b67801e43a25aec00f23a12d5e0078b56943f003c7ec4a07801e35da4f9c00f1c5d277e0078db693b7003c5d349c7801e348a4e0c00f194d26c60078c7489af003c26b476d801e1db24cfc00f222d25fe007911c918f003c46346e5801e1b924afc00f285d25260078b90891f003c2474459801e116214ac00f052924d60078d0e8fc3003c3f0492f801e484a491c00f23bd22e600788b8923f003c8d8472d801e1cb2063c00f018d245e0079198805b003c0164913801e4642486c895162d24263a98b508367079c0d949038d8a306a154c607055123b613d8eea91231b146b342bb857623e243ec6c501360b6a3e2c7b10d5e45dc37b42bb8576224232ac43f0ca91a8608a86a08f7f13e4692450f804e143a2c8c229022a34da2c5c1151a6904ee196832502751366686859113dd0cbe07b80d903a6066493e4031801e04cc693401f8f36414a00ec0f12915003e00f800f003a00c42c189bc8063007400f8f2711d9007600f80310b82) (ReplayFast.packedGroup 6 0x3fe274dc9d51d3511f690a847c848b02044ed8244a1fb02e41c38396a1f30ce48fc812d1fe13fbe10f836e80731e7401c4ec986163bfa2b7c79f0ade3fba0e4c0430391077e282856903bd048e39f81231d9125de6e1891712ed43d631d84230c6d0816102831c98a316ec628492d840216dc49650f18e9e18dc39c87869f57107c7d550e98b523542392c41b0e49283e2dd8a0f024644ea871c3df21913f9610390bc8cbf108c20f81771fca197a870c4291cb9435651e83791465434e2d88470a1a3055c0b950c98cfe4522498c79f12613c8679087aa8447088c3e480bd04a5194e32988e2a18b1a2488f4d098ea63422861c6bb0d122bba85dc405051e0b6208bc117154d40268098d349e4b3c9433a8c6b01122e2a792cc6501122e120b7c189036e05ba790c8d72149317e62f8cd1087e33ea693c11d025a00b2658cd2711f1043e192810f06e11efe7908c8f19ca33bc6588f250f7d3916675867519e11a7644f88350e961c6c6508e450d393c66472812903f20ce419483991e322c2e0268b0a83f707ec0195007a01246ba327c24b0ce6193c7354fa9a00e1a4c19b4f9398c61ad467a4afd986e19dc61545a39f262c6c2d18afc9f2716c42d28c5291cf19fc473490d8ce6243274ec2551cc641fa486c60921ea2432702c5771c0a3ea4015832713d92cf659e870c992f245c30147ab9d3a325a350c2290f561a8419c49ed93da47e41168f92a15f061482250a5998633bc2ac8ca0969b08c45a6509b827204943e4916c969b1f245a64f25991e0f0c62b4f038b7a3c0a47dc8fb16693a0e74186a91e492f8e6558ae919992cf659e8be2a12f3d7c56144498e9211227e5c5650a0a3f2c2924fa39f4633ea730ce6120f5424e5cc8c56a11b10dc1fe84f4a1170f5c70c4e7b879a1232665c8511061273e4e7848a9323130c4c84c3d987a332c2d08c8c994f329c73d50838e92484283dc5c51d0141ce51d85ab15611a7e1e1869f1a191b8e2d686e2a0b718241564e5b95821b345614b819cb62e2c3578b809f57106c3014fa98272416a653cca70d5e29127d1cc2b05162e027afc6cf1579192e303864b158e189262ecfa30b4e3d7c7d48c5c9c8b32847228c0a9f473e8c7d55069a386285a1ddc7350e660eea7f0c7431fc1417e82f906919f941be05c80bb0dd1409e1a09026a0db1b3465150698d5e1ad46354b09a4720b5a23ac475190a169458449a392a20a2c4d150658e921d2c5435063994633c44a28cc4a0bf1ac43578c5ea0b7244c7804f8799d6172465f4c4d8b5631325ffc74917fd3c7667785c9198531763678ce696ff0fe42194b598e921d2c64a4a89952e25145444b5596b21acc35886af16a92d665ac8b7f0d7231725acc6b50d6e2d6273dcca7148d396e35986b719f936565c58d05186e33c401e8ca28fb31cdc3a187d8994f1acc35b8ab48fb336542a746dba27e098c8824133826608b41198e5a8aab1e7465343338fb239ec57941af866606ba0aec15d0aa917b62f68269015d05760ae854a8d2b074c0ea869524ce1b6a6ebc0c501760c7207bc0f724f91cae1bc80891bad147e7c3872b00591276253849d1e39061e28f8186a0b31f2c1c35053970e002494b9259205d40f61158e229d6f3adc6d74c3599f62cb461a903d19b5412e54d85cd154d40fe4ea82eea07b1d2440d4f93938e3e4a249c5b909253cce7998269221940ee12e8ef4a05b1e641cc502ba38a24ca7a6c8051d2e0e5a785c7370e2d3ade6de8eb692970334943433384c609a419941af835e09ec4a5447788ee3d32779cef304c609a47854ef39de609ec86a4fffa0560d0c19f8ffea0572c148705023871239724b9c37712e540769b7925507253ca6014801702791e8616287a09e0b063c56446698cd23c1413581ae8cd30a04134866922221a5c87e4efb84d24442777c27b04ea09a484b4445888a23e2199c3331e221a5c77d494ba186252c86841af835e3bba029c05300aa0ce2782cf291e0a1a5c79b501b998a173466e50198d9a0ae27f0c74107753e4621d8fe1016139161458b6888eb16bc23a4c33897e176258ac0910bb10d461a886fa910303bc27a483389f22204419400f801e30ca294c5a90b4616c458a400f83460f942dc86c11f22275c026800f2466027405d80e5293a483210ac5b30a52113c8e78e4504292646444889f1322463c25c4ffd98e216bc5864af78b4a168c57b44cb86fa285a1dfc3bf09951c7e44488550c461c7c28c4b75810201f416d43d5846a0f52321c60d0dae2c5a1f4c6bf010201f432143d58d8247e43a08329064e18ec1ea83e9005901ae7fe8b7500d5061e7c8818707d626c280bc12b1e8e40561958cb8935308d44d48db523f20f441f189c687cf068c91983e7207d0cae195829b202717141b8500f8902247c4634e0583c23a641168e049807000c601500b8d1212427d8c23507be2efa279c40709e52f2e4e391f893bf184c2ae44079796101c1eb89de826b39a48ea8714824704d409187c89a47495410f862093e71b444f989c489e713cc09b8d2317953b9639b8fb107f2271a503c9a90d8618dc3a09171140d1b663569230849b183436c824c95db2bb457a4bbf91f62efc507874113d927062148ee480731dac01c48c78902231a05bc9c1080e02da73cc67f1cf13f5e3448fd696a719fc5a94ed38f3e))) (q (ReplayFast.packedGroup 6 0x33ac0198b2b19ae0d7461883251a6a1f2c17a901285872fb474e863b19d632743a58033165616ac5c2837918ca1ae404483eb12a613f465f85730fb63dc4131825d058518ee5f6863b12622af231dc033064a34d444c91f880672fb45c2863b00661e7c7218abc8c772fb46758b851a02000c618803d06fa27e464e8825160e23847c3878e868f170c2cf8839173221cc0f383468367022435c81b28bf313ec66b44e18d121aec27183db180a2fc476d403384021e7c0cb85f909c200cc67b8d010b36069411585c1177a340a2fcc79f167a1cf45f688e515790ea63538b4283ef034c0fb41958e9e18ec3bb8744802322a41d4879b0bf216dc4178a5b0162195c8618aef23f20cd40288fe504120e4c09e80111012065437e4aef8f36195c1d4832526460e4a454c0b11152081c60c48a981620ea446583388caf393c37f83a91fca3c3c71784bd06e624ba1d4c0b1040e1e6c2fc83a90cae1e1457786ff05f610dc7278f192539195e25e865714bd0ea61d480bb097a22a471743a98f3617e43c283a915df2bbc454c68d14bd0ea63cd86ff05f6393c71783a91152249c0634037805e00dc7524ad18b922b4485c50ff8a3a3fb2859c55914a9083e03c820e8c2322343084bab8f9248fa0edc7fb255a2eac0ed41c982b607222ffc98d097e17fa856d06b102120ee41d8b44a0d7394c572506990320d32824c6b3234d37a636b86a91bd10d6e1be835aa0771adc33b91a6a07308dc117802c9fbf18447a2c26b05023ba2749c3411e8931261be8a7281c3038481740dd80f20bb406e41cd8efa31220a0c1d1039a040c0a043dd8cee1b348a8430187f639d217ac2190d7a138c17a8e4107ba013424a83010efe1e8438a42f589c61a2417a4bff8496335a44bc89708610a8600182a09603181c11586b70ce62ffa4c5c74b1d2511ce30486b50786343470f866f045234b45018dcf18da130c3648285010a2c044c584729313262487f46f386f23b621f5c74b21650f5e28283d707d61bca59ec74f16793b562708ed4971b29241458a728a8f10043ac8b6c8a87150c2a391e686cf0d9c5c6450f8a1e479a7d4cd35240a09021d6c753075a3ea2008c011004204f2293c5bb0a4d1e5e3cb89029d03063c7404fa39226149259ec6c1233d1ba625986e8945715dc59e48a391463e7a079c4bf01e5268e4d18a2a8c8f1a3c2f986469e631f247984c5f964a30ac6688c5f1f4606048244f9da43e2b0a091c3df024618d24f8c48113e2231a742c6c5013616f47424f7f822a34ae695816c918f2b9c0168237118d3bae3588b629d6b1b0c30b822f0c75283e7ce8fa087cb0f945074e1797162cbc7118c6a97e30274009804d118d219635d86890f3a138c1ed900b074625341fe8c048fb735d470b886488fb1aec344874f0f3a138c85583db201626145338bf10e7e1ce4399847d0fb63baa330c6bb0d1245b433090391d693c365a286b317e53bf636b86ad13593bbe36b80fc9dcf01343c14d978d6619d43678d969db31acc6cbcd97234d0fd61fa825d015d3a86750825d04ea3b42767ced904ea09bc7864cad9d9e32b481d4edf99aa0b62432d0a702ed17be3cf82070b0a13b44dc90bd10ca17bc1ca831b1269395636680fc9c630f0c650496792ce03f24ffc3d90da22c3c2618e308f672ef456046f58dea27fc7e6471d8f66214a386c6af0cee1b3c38e88af0dee09bc38647df8fbe14da0ffc6af0d9e006c38e826f03fd254e2e48e5512a64bba76cd0ad04f63b7a767ccad1dbd3a8683582691d9d2ab67508eef155a3b62750c26f04ba09d47734e9fa0d2263a641c28519052d1e36b876f1bd22d1c6584e8b83022f52739cceb0b5231925bec7490d5e2df21a2c607089107ee1a281fb08e90ba61748b9e824f07e409349fb93f642e2718c4391f313136261923a95db2f7c7398bba939f1dfc1ca44938b72273c24945298a522bb24e9c74913a52bde52785a714a92bb65768af718992d7e74580fc96a3020403e82d892c70a6c4b146fd897a10ba34acdaf04063a7a313d1f301f915160408efc8a47187c313862b0c0e1abc7c944d59226148a0f9c09b0b7a25c47ef81cc813316f404c8ea083cb3dfc5af8bb0834b13b42ee86ed0ea6116c35e8b5103ca10143d686fd034a1a540f9854509a9139604d879f1206080471841a189ca0682623c12903f2311c0938971011d264636681b12032264446c496b92d6491a7efc1031fd9275e274831090eb21d47f689d69f8b26347ef89c48f87107c21286d089cf1cc43e14127824e139a274c02b09d1332666488dc8fe737940488cc68e1b098c3d7460395f61c5a108d39b042112de8fc8339064e349a0f0c4e10b6a0f6438685771a32078430184b724c212321ffc6dd07fe3f1210ac577042906ce711883906121fcc0d98398a23f0c247115009864a40226f4caff1bd2221a88ec6c9135914661e18518858308ac16051178d9e380a441c6831d6d1c763038883110a1c7457f503d861640f288ac189056610ba889c0891ed53c6600880c69c87021c78c464f8c0e193a701c6731c852bb62948aec977f27547014af78b3e2bda503c235140d1e2611a8bbe8ef71dec3c444dd8eea1de42ea860309ba176a6fdc6b11bf539b63a18e6c80371abc00d452d8cfe14b2154c7490551331e3bf8cc69d3f0c5c74f4ff98f3e) (q (ReplayFast.packedGroup 6 0x2ac31a8c1905bd02ae08d8047253a02d405d8c19051e016c5a989d108160f6c1ef83d1123e3fb47bd8033253a41bc07584050a5602ac51a411b83ca102c210829907b6107402d8b5313a2046c01986330e9e011c94e80b918320a3c0148021004e0a844e3823503c502ae75d829703e60adc055846304ce3dda14bc6cb058645a47e182971f290a86023929d20de016c05d802908a628d405c8c19051e101401382f121760a8c7cf88211d762f7c15d909522fe17948c2411b8816107402d814f00de39bc150811b05664774370803305cb28d475d829d85760a72150c04700b60a82161d10522fe19248af42bb83e60adc231905085431b840a7840b084210741088def00663aec14e8e4503e60a8415bd1070c8a4582150c4c917e50a76888834320510a660f2841d0052008401380471d8e34b40248b5d05e107960f2805b16a62744023821105e23adc370823780b600cc117cebb176e089e1259110842300a4010802716b907f6693833483e719d463541e5808e274494e828f1832297c05c80290042009c6da89c703c70a7419a839102062b220eec6751db1073e31e863707c6012405a87c8838b02e417d921683430da46ef413f8936078c299883d0fcd023624d8469011904f609f813d00a21f2a0cac91f0285060e22180cb08a9034600c89d6811b0344320808c82ff17943eb417b8cb643ea093c7490d5e20c204dc4e50402026c36285b515f63b540f986f081eb182404d923b09861bd2035c1e50b3a05ec03589e31ace1cf48fc406b8e8e049c4ec86bd0d82279c56d8c3d00d603d4185822b02fd05ee3a3812713b208a40bd86bd0d82279c56d8c3d00d603d4185817f8cee0aea0bdc74713b2049c152859d13c61e646b3817b00060a848018c471f361ca20bdc7990d160e8a093c9e316e241543a389d90b3a224404c806b01361b14093800908723b7456d86090b3a30f462e8677189a3f32093d297062e31744bd40f5982e300206ed03b0cee262206ac37d1ba1007639c86c31aca1de43b5809908b61b0c152801d1d86035411782c50c620b246ef8dfd02f612549e6843923f6130c21487cf258e1e8c21e87650d321f04254803b08be060a06ac73d0e721cc439d83db0329007639c8f4101321b0c00e82db16e6129415b842305c900763bc87390e620264361863120c2035416c817b092a1c2c9a491fb095a03c421487c10f4a031c00e843d0e520be4380866d0d2219241ab8c2e81ab18c404c845b054a035406e9275085246dc00487a3087a1ca43d487b901ea20541cf84a324861c0441f86970421037604c92e70e720374855898512f60e4a06ec7790c621b0c245843901324b9c3648715024e205402d87a3087a1ca43b286910f5a1f3c953835703ba0372093c6c90ef218c4361848b23f61ce4398866d0d163aea06ac09901a9037645b80dc81ab4b9c1cc4099813616f40e28099044e035411b8631161e1b44256812703f207f45b380c711ee0a644b581cf034200a41db817e8343035404c86311e0505fe3e18d0a824f03540e280990c622c3c36884ad0d8606845b388f712920e4206ac227038a16f404d86c31af20f9406a89711bba040c0bf81271e61089e0e283d482ff25c46ee8103013616f4361887481ab1b0c3a781f9001a1cec39887390e7a05fc99991f9032a009c7f681ce8133071404d85bd0d86281c5738481118e026406a801307ca421c31e90f1143e0e340f941c58106071206ac481118e03544b881031bb9035604c85bd0e9e1b0c60c80d511ee0c5c187800d071e2d9c7e287310e721f0481a8763096a198c75d40d58132306404d8481046e2b9c2de86c3058a035417e8bd2838b0f6c58740d58e9e035411388cd143d02660fc89f0806700cc5f640858d8a135c04c89f2806700cc04286c30d7e0d7c67b4085858633dc0428c31006607143108d010f8e3b7468185610d1e0d8c75d86e107ba08a4888825f1a6e0d2c6e29028838b00cc3a9808518620b0c2c789bf19ee288c1c284b9062e393469687150cde1b242ef8229038a00cc7d38285196234020e2c033010a30c419285df05920dc425c83170586163c51183851c9a1c543648d2d0cde0dec3a989bf19ee34045088de1038a2374675907d19ad177e25c8033062e0b0c2c78a23010a30c41c28e4d0e2a1b241bd8cf705ae320c68044b986f60b0c67b85611a060214618832523f208a425c458f99ee1e741afcd030ac20d7c114836306f612e68f98d0086c715840428c310c42340475d828519610d7e04287cb18610b0e4d48032810b00cc04289a917d9048e3448122810b02141618c9d1a0233dc19085f9103e236c1be878f0f1a1a5c1b1858f19ad02161618c9d19ee340435480330bbe340c18b86bf0bf2210c450835f09720a1436482d91bca021427184ed18ca391c73984708bf318243a483210bf2222a2efc2c3193a33dc66b86ed1a0213ec2ef88a11d7612e22efc6090e923d5a17ac37d1b950b0e1618bec80672fb401982c389a62af20d9c749207900ce0198b2b0c7633ac5c28c9d0e9606cc68186b3246223646808b290b8e335a0d9c63b19d62fb464e874b00662cac2d58b8506f2288c3ce82c305ea31942ef81b3045208ac8fc8fd119ed177e35c874b06f204542898d35122a30c42ef837d13150b0e3ce8bed05ea0b0c55e42f58c76) (ReplayFast.packedGroup 6 0x88e52f8755149a417452b8a55078616b452f87cd0aae1a043ca8da9044629448f786c913de3e5c42a83ef10fe3d0c33385e90c36079c7a642999b52297a14bc68d00850a2e2ee91ef0ef6295c5e88a590f321fba13cce03158e1eda138cdc101f9071610f925505ad045e2d985630bf9020e08b8ac08023020c0088689217a010a041c083038a09c443789350f3600441ca42738e9626b20e2c6bb0f3609c40e285d109da1a2484741c58ba21aec3cd867b0c261d6413984590dbe071438842738cf61aec3cd89230e3203a4415427188ca1aec344801f09da0124415827081071aec344801e80231a2400885850085004635d874f0f3600442fb85f118ea1c6404190350019004635d84ed0f3600443874271817a02fc3754267950247d451d404b8096013469b42659402470c4c7425f9872295a11dc9db06d503d636685bd0d8a03d20f8c23120f502061908375010236020f0c5b30aee492c61640818e3602020ddc31905b105060218ab10242010c52a4121808624fc49987990faa40ac91381531d3a2aac39b87330aae15f47cd8a93066a01ac5428bd3022a13e4184851710b2214c43484fd232e04845578675111a285a090c0510452244475b8a431cd62aa42508b4d14f204843958a36818f1e7476384e0813704842df407180e608c402486e516fe247a021c04300e2224c51d4071912601c40218a810f3e16d452f87531ff22adc560809b1492078454787170b5e1cf44078a051585026e35486c51d6e3b145618c490cee2642038c0711126026c0618a5e813701c44498eb715861ac43cf85b100862adc04d8a8f0786297c33b80a306ee29cc19287cb1a6a348c1198f9b17a637fc162837081471d248f588391ae608a442d8de68137249c7028a5e80e301c44498a4880e301c4114822b1126297c49391f9156e1d0419383291ef101c6044845b00e2010c04d80c7014635b46a9826b05024dbc1478d28818f357482b8de2813709f413d8d6d0312350a038c08908b6010c711830904fa09ec13180710136062482b8ee081373dac02d8e9480e32f4c2028f7480c7201474b83928087010c4cb806305f201c42cd89770bb501c64cb806305f2370c02180f1018d010e05f80c5122e224c4cb8063273e166c2e884bb040216dc05f879f00c617fc4cb8ed301761dac2bb80430ea6306c19291f922b23e6c1678667086201c43ad86330759010e2db80630b363b4c2bb89970ed617442e0837b0aae2a6c5dd8043046e026c5f38a810e3a27ba021c59b097608042db80bf0f3e17fc05d8dd70086109c0dd40439da615dc10085b7125a063402184311b1243fc0f8404380860502067c0cd019e4202107c49f041d08de3a783a683931af43ce8a5f116608bc52c8a57046e0c5c61c823d0ce6092c34681c8846f3da452f422f8d0e24cc399898484471fbc3aa868512d22ccc527876114aa2bdc52883c30aae27ea0ffcd59051e1aec69c894d076a225a0f9ca5109f229548f78fad11aa37ec37184c30d9229747c18a5683c7055c0b841c9a312428a08dc1c9190e078c647811b0d1a073a0e4c1c916c2323c5d882350d1640aa0f1d055191d072664781c9054a078a0e4cc8b0392323403586cd1762415464486e11c0e3a7433a8e111db1079630686d7010107260e48c8e83c70de41ba8c031605073e6468c8f0f32322433881fe83931a3408dc8d3150902d64658aac81031ab4145832106b501ce0398e890c2e44ac0248255133501ce040874f0eb22d4c73c83051e761ddc4f280730fd2012429686e71056375c59d80ab8e862b243e883868103274475d8049015609948ea8080815701cc0248dd70aa639a412f4081810202ac79b8271218102ae13f82731dc502068a38f1104f242c2039c0490d862b9c83386131ea2266a024c9d100e602ac024808100fa02d436182da816b000403e80811b320a9c4a8404993a201cc02486390e8247e43a7873321921ce439f91ab006602ac370822e809302ac039849113a2107420583e3084202d43618043009201bc07387f10a9a477408d8b3b087639e401988cf05c9046e210840b07c602ac05a86c3009201bc07387f10a9a10743c28d471bae175a073c77d19aa0e5417c831c8093012407480e719a902d621083e3081601cc4e886370e821f244718101029e0cdc52f40ab80e64314744840b07c6108447180ab0f92053c763929c815701cc86283e308423a2420588e30fe21aec895849113a201fc040802100fa02d416d81cf0446084c0e483f5127101ce02d804716a602ac0f180ab0d76046c023874f0f9232a4263898522da107420584211d8e01cc94e85ef0f3a248c2a6846103ca4a0c68e939f133216fa0f2c54d08c20e520f1cdbd03c902ae02d8b53008e274405581e5046a260a055c1e307a20f6c055811b00b62d4c4e8903903e615cc037841d08163624023805b00663aec11b87f1047508de75d803300b608dc0ad823b8a9a477414e8a34846f3aec019852b046e2e1c51a423785760a5a0f9c05b16a61b820f1c05b16a607cc37081e283e7011c01181e5046a47c43a08f4705dd0796011903f0475078e055811b008e1f245d58ca90c6a078c208806f0ae61e143be81e51eca13d20f2c4b11bae15342308cd483c7274402d8b530156046c2b9842d07f2247c11b40ab8236011c94e80b50f92))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa1d6c3b514c60e9c5358011024e15640358a6f14e608bc53086ab075a29b42e486d71a9a27ec22e8ad0876b0e9c5358a73159629921d3c3a70cee29c21d6c8b314e50e9e5398673116629b21d1c5b31d323fea1cfc37d0f190e5e4998eb71e150e3e444871f0b2218aa0cac1951795060e017818284773d1c11d417b9d0e05ea1c6c5ad0a310d8e3a8865886bf13141df435b9d0630d21abc6a713950d563f08398869701d44a543478f0a1552191c3071f210bf63588ec885e71ac477f42eb84722d32172c5ad0d3d0b7e3539018811b1594697403b80760232169c9790587286c2c390e123d10aee2d88f4883cb0dd40f242b79e8a3c5413490e4803b1dd400e42a7899243a208bc5050f3e374c2b18117090a13bc8fb854e8543398c3e38dce853b1a2c469429996623702145c6ab1b2509c61388bdd05162f645ef8a5511a61a2c3868bd6851741545ef427197be2a2c52a425f8ce639ac563864284470f4448341c98f32367a0aac37d101504ee19281050e821cdc3a1877f0efa395c1eb89dd0a4215a409d41419f62297a093cc27024e3084345813791a60502093d0551846489c60786070ce6055408d806b09f229a409b8127022a1a7c5fb415594d2134c5ca412782aa3094613858911a61a14611893d0e6a0cec920806b222e21440934155984e1a345458140826f16249128737066a2e5201ac02f006a3e22091c6cd15a103ee5ea8bc904e22eb201cc57f009e002e005857f0afa159454d85771562249c2ab812302aa16ec07d8137156e149c3a48aa714921adc1a38375007229ca0aac57d0afe05540e48a490d5a2b020e4c1550afe15f47d88ab70d522b020aac57d0aee15fc8398a3b0aca2a6c55885c90016155c0aa8fb1156e1d2455384ff029225cc539832503920dec4fe81f3833a202a0e4c36d237205e40f3859482ab15f42bb857f20e628ec2b28a9b1562172400586ed124e2494490855714920de40aa909b156e1d2411588c517324bbc4d6849f01b6079c0f4837b05e61e741cb911f28e105562bf857d147629241bc857720e6159454d8ab10b92002c55385d502921d2455b868922da3f5c42783b920ae099c0418f8e8293172441892ef12e621ac1bd8a73232a4dc2091c57f0afa15dc558800b124e0ef41ec851d07be106420f8fb915022adc2d486b51f9e28ec696833714922b0411483790c121122005c57f0afa2b04091800b0aee15fc2be8ab11586159454d855702922a9c04184ff0b3e27fc1ec8003149229cc1ba8155114a219c439887b024e1a6c3608ab682ab2b0c3af803321562adc72d8d5e829315fc2be8ac30aee2ac44aa8aa6824715fc2be8565153615dc2e48ab0801715fc2be8ac300162adc3578749147615dc558856515362a9c27f85c31ede29cc02781231a6e08a43d94123864a404c142905b1581002e2be857f14be15dc2bf857d1562159454d8aa70b860f7c8398a3b1586155c3c485d514921acc1bc830b029221b441a812326e238d46c18199001637620a4ca9b15622a9c2e1887f11b225644d78a8121563d7a091c5c310da20d49b88e352082002c6b4819b1bb103ee35d8122809f297c027815501f5013e07d804f14ba052426181c914ae07cc52a91ef099221845268a590afa1a141ec87ef086e10140e641f3809e29740e48a570292130c07d8ba10b8221840f941c98ef603ea0a4c0fb02921dec52b4149809e29740a48a59187621820a4c685009e2974357867701f61d546b091ef168603f207dc1c914ae297c5278149149a0f0c0278a5d0d6219dc07d896914b21b3c13c40fb8392295c52f8a4f029229341e1804f14ba295407d84c9144a25d452c41c994be07245278a5f14a613ec0278a5d0292293456589691876296417580fc83e725a452c41c9959603ea0a4ca5f029203ec4b48b8314b217040e48a570d16224a0e4c04f10c229720a4c14914ae297c4bc8a55009e29743cc8b3314b2487443041499596297a027c1c90292293452f81f314ae088c52c829901f61a342c184ed1e1e3b4c12f823d147a013c5198673222507ce3ca80110d0e126407d41498392297c14c8a4d0f2a1dec346857d0fde295c0a484ed06aa28ac465857882930a6414e828a81f701ac5278f5314aa29448f790b309f2052452f87950d1a0a8452b80fb0a2a21540df86a503e503ee34687950dda13e447788eb07820f1c1e18a4d0d7a2b540df86c910aa42e4568880d11b6237c07d885f10f6301c2f4849b01b6133c42687a70c160b4a150ca510d7606fc42a8941077a241c8628a5903fe03f426186d715a105261508a5702921a2c52f42a194ba47bc52f81490d0a218452c414994ba0a845278a51216647bc0358f5314aa052407e86770d9a203c4ab8cc91479052622d84f911de23ac52b90ab0942296430286cf22aa03f44fd880d11b21a9c6a6814910aa4f041cf8ae9064600fc1e542a1949e2944859806b14aa29342648e5515a107ce5278a51216601ac7a981c9149a297c34681f30542130c6968a3d21aa0dd40018a4a8543293c52890b323de01ac52a8ad113d61b241be8a031496000c86a428b94a2295452f933911b221547578a4f0afa0a2c7848a5c853b297c3f287371b5247bc52c868d06f60df4525836b0f8e19cc12585d522190a2e52f8a5509920554145422394be1d541118601149d) (q (ReplayFast.packedGroup 6 0x326c64885c9076d0ea63cc92230e6e0cd40e4904d075231040988a7c87531e649118737066a072482683a9023604c455543a9874e17244de82290f32471c345868d039241341d48c9b19220ede5de8c9887531e648e3868d24461cdc19a904d0cde04c455d85c909920ea455c43a783921e648268d4b178631cc2698a9683931e648e3866f209a352c0e48bc3137a1a343458229197a32cc65d8d4906ad072628880af0f32471c337904d09f207244de868d0d1608a40f183a719d233d415a8f93076a318a1d3c799209a471c057868b137a488c0f18737066a1d2c28883a719be288415a856d164631643588cf30d9a47fc6148ab31b72171472443a78f3241348e3866f015e26f411484f90d5e0e9c1da8e4b11120d5c63043b5878622d41c643a78f3241348e3866f015e26f411481e30a220ad41d388f919cd0e9e3cc888906ae339a15ac799238e1a2c91187370e6228843cb860283c72ba442a887f0b4e15642e489450bd20dec0f38e12839302bc826879903922b7c2d781e3090e09c20f1c7991a964134027820703c60b0c8268799238e19bc4e78f9f0b6a0dec1848f0917d633fc5af8e908163081c3cc91c71a96438405841e38b9a2f3a0e4c0af144209c44a2837b0392013a057c79924461cdc08a83351e1202bc0f1804e815f02bc3cc92230e6e045419a904d076e2ed41df91c71a96296456f82b50ab2144c1388afb040e37bc7aa81890cbe2d2c49d42b58f32488c39b8115066a02bc82691c70d162f841db8bb515be16bc52c8f0917d60efc27c866f01fa2d7c44d82b5076a2ea41d38b3e877f02bc3cc92230e6e045419a904d1a962f0a057c79924461cdc08a8335015e0edc8e3868d17721c343458bb2876f1e6482692230e6a045416984671a9617542928737066a471c1ce804f0d16108c8688e6719590b4e4678e69072502be3cc92230e6e045419a83b7077e02bc0278a210f32488c39b8335238e19bc10382d30b6a273c7cf8ad315b20dec1848f090b9a3bac57140af876e28843cc92230e6e045419a904d1a9602ba1dfc3b714421e649118737022a0cd48268d4b15ae02be0278f551bde2d2c103824b05a616d44e78189119e02ba1dbc799238e1a343cc8d4b076e488c39b8115066a471c5e3868b07731c345e043b78a2201ac3cc92230e6e045419a8271009e156427c879924461cdc08a83351dde0ed62e490b9101a237c0a3887b15d605c21d3c72704e1078e3cc92230e6e352c0e481f91cba0e640b881e305f203a45a580131e460c746ee8d13159108166dc80c105f208121a4c4ef09ba2e92173c3df163214943a185091e8e40e473642b1962216bc63b42a9856211f214ec0bf0d8e03ca13fc27f04c609a4756427f9d5609ec7ee41b59fd209a475f41038c0e13e435082a8814f040c05381b5027909ce30384d883d714145b640eb864a398469b40e581ca3c1c13490ce81cb098c476409fa372307492b809e80bf0ddc2d582730d623a9c2ee852b0baa0ddc139845b0d62132413f86d50da61b3c2ee852b0b9216ac14e86ed1ce2017c6ec85eb110221fc25784ad10da396473291870742112c901405f8bba07ac0f480e5095e12b472c8e65074201ec02f40e589ea35ac07580e51c6a34fc6b4805908864c14173427f8dda16ac2e4852b0bba42e44d6920b11ba1ec437c83491cfe39c425984f501d609fc69f429d8dda1b344d6829d069338a46198e76853b39fc7938e7084e70d2482a85c9076e0a7413983770b5621b41d69187199d0d2613985c9076e0ddc2d5886d075a461c668429d84e60a741bb85ab22aa2df446c88df103a2154436887b230e0e9c6688c7d153e264c39a894684e70d243bd829d21560ddc2d585c9076a0d746698c7f0d4e1b3413943b58a5617742ea86ed053a42ac1a486e10ef60ddc2d585c90d9e455473f88d911be465c418881d10aa21b443d86a7230e0e9c6404349853a42ac37686e121560ddc019915511b221b48c386cf0b56172429585dd06fa175466d8e7f0d4e4bba14ec3b506920ddc2d585c9053a38e446c83ad18b21f8c53d43b586920a741da868b11a629f21dac349076a1dec3f18a74876b0ddc2d585c90ab20ed41dbc8d91c710ed642a8d7f12821a947f143498b56065c1a78349030224a43668c68853b455446c886d230e314c2d5837716fa455446c881d10aa237c43d83a710da461c14e877b189d0e9e1bb85ab0b92156427c85171b9217a214ecc3f053a29d21a4c5c90bba14a45fa8af51c720ddc46c83ad069229dc14e8c5286932be4627835d17f10a5e166808e824f1aec3a789988247048c14b83a714e60d243aa875d0eae29b40938a650b92013c1258e9d221a2c5429d861086930d2482a8a72869329cc53683491ec229c21a4c3a7052e049c53983490b9215c453243498d9e0e9c2ab8297024e048c53988f511e23ecc46c88db11ba215442f88850f62115c01c857114c601ac532874b15d213e44a08501007e203430793c1069219321d3c3a7009d0eb63a489e8874f29cc3cc89bd0faa4154346868b045229b4538801b14d50a5e53989690b0629b4125829714e2010c3458a6b0f5e08a41d34297852e29ca1d3c9bd009d048e5398123074e1dec535412394e6298c53783a714d60ed41d68a71076e19d453690ab12d2298409384c90ab2048a1dbc66f0086) (ReplayFast.packedGroup 6 0xba43ac8757006648ac68d85a307be0ef424783450227339466882f5185503462b285052236362c6ea82ee815f256c000854507d226d45188a0b06120a9a04fc02d133e431a00cd22b1a36006404f809103d5027e1e785650032027c09880af0036260a057c3cf2456405204fc50515c248ac68d818b0f0a2dd4584831906ca0bfc1c3829b1f8200b200cc3cf07be1414570922b00121d4400c875905263b2c8f3814f005a47b46c585d701a2374a00cc3cf0a0a2b849158019084602bc0898dd30bae02fc0488e21013d044e057801908360f7c2828ae12456034404882af0bad0346098832b048102be2b28113079e48ac68d85051cde152c39b80af172e405c92b8091273e0acc4a48ede815f053c1e783df0a0a2b849158d1b031602bc92b939f0566134c5f740af9e8e027e057802c8033159408983df0a0a2b849158d1b0032062c3c2809f1cde152c7f58737066a09047d4821924ae4e7c7d0409f9ba61414570922b0bae02fc0488fcb0482399c0574019879e0f7c2828ae12456002468d8751023e04c406887370482086400c81650312027c17c8ede813f405c1c3401987be04c428285650226047c00c87510012034439b8d1b086a027c2a681751d1e0a542fb8a031e59027e09883df0a0a2b841208219023e0f3c91580091a361d440ac8543178a405c564809f17363cb2089c113081610241ef850515c20f3c0d08253004e086c10b8219178a0dc49cf8bd284a71414570861c8343008c05e838713aa0902089c40b081210040898023017a094c4cd41139a3648ac1fe81eb079e1414570899f0676135465c802d0f0a053c08981a116110cee2828ae1079e267c013829b178a0dc20f5d257273e0acc4a482d48013159468d85050ed61ddc39887390e7a1de472890eb170e0024048925903d648ac19d8d4f1ee50cee5c380090ed64e7c82941eb8aca1dac68d877921d62e1c004801b01221cc4282873d0e723944925854703d62b74204840b1406191a172c40b08424702161cef917e50aee30a8fc883bb3bc42f28ed081bf2d140ee8bf28127024c06f85bf0aca10ba158c9630005015602a8047085d09ce741908901323eda0c6c1cb031a0e1a02dc05b0ea647e419c87430e7a1cdc46590dd0721082610b8d76839307243398675156907265598677157502c65548a7904e62aaa057c18f240900ae05c80bb09e20c6c657401b8f32471c3468799238e02c434592230e6e02bc51082c300360aec38b401ba09a1b843cc8d4b039202c48e3868b137a08a4158801b015e0b0c54a903f24461cdc19a8a2100563e6c367866f0e6227b4481869318ce08241bd878d17d2236c2618885085e0fbc125865084131e646a582c302a628844de904d1d3a488c398874d1c260e4c7ff88e904120b3c29791bb07e10aee3cc81c9016241348e3868b137a08a4158801b015e0b0c3679223207e19bc39a8e050b66113c39285c11f6623743d89049148900ae01583a31e5102be05889bd045207243cc82b100361b3c8e3868b24461cdc3378d4b015e2a5447284d3161a3ff4638874b0de62dac15d88db110a2d0465a42bb8d9e1e34265837b074e3042057c0b1137a08a40e487990562006c36791c70d16488c39b80af21721e341bd91c907261e841b540af816226f411481c90f320ac400d91c70d16488c057866f0e6a236c44282bb05ca078c5a08c9285cb2d0467042bb8d9e134c9208aa911ba1ec422b8a7a81631e648e3868b009e0ac40e48d4b077202c47d982b591b622145a080fc816317042e480b104e10ac63cc91c706760ac43458ab485630efc4de8229209a40fc1db81c90c0e187c19d80af0f32471c33792230e6a2abc5108a3905622a342d98e0524820d546538a4714fe079c312837905750ac619d83b7155e0efc0e48607056202bc3cc91c70cde144427c82e5056a29fa1dfc33b009d0ede15881c9067617243cc91c70cde092c1328abe86770ac40e480af0f32471c3379223077e26f426982c3076e08a403583c109a6078c19d8c9e87830efc4de8229076e0b0c0e48799238e19bc6768643158e23e21dfc2b103921e648e3866f209a03f45af864310ee237485c8271016203042e0837b0f250ede15880af0f32471c26983b70d16078c64a43b78f32471c161868b19c50ac60e48799238e19bc91187371a962f1c4de868b045232dc54c88e509a60ac4660833b8e6e235c5a3833a85871e649118737066a26f46a58207018236e4161939f0bf639221d4c5af1db10e9e1c982c506d507263cc91c70cde41340e483a9137a1a2c11483a719220edc47c8c98876f0e9c82681c90f32471c3468c9b0cde22241ab8c98874f0ea44de82290f32471c345868d24461cdc19a904d207e0e9c510866f0e6a134c22785b3076e3c047028993077a1c9410c8b55214e170455d8ab30a46221c8cb8e9d0f1e0dec1c9862106122b3441691eb1c723a4c2358bfa87530e9c0e48799238e19bc9118735209a2ed422785b3077a0ea45f0868d0e4a2fac2e08df901f90ede3cc92230e6a119c6a58d1487530724826877b17690e9e0e4904d07522ed41d3877b17c10e9e82683a9076e2ea413883a70b921e648e3866f0d6a1a345f584c916be482a1dbc3a9209a07245da8799144e488a1d4c3a703921e649118735209a471c4de868d0d1608a41d492410236))) (q (ReplayFast.packedGroup 6 0x1d2c2d6883506f2050451d4093913e2b040ad8ac303620dec3108285012504ce72d8ac101ea2b0c19281330066239c33f8a49209222ac8cb81b106f618841b687e91c7a1842099c1330c85056e07a8ac3064a2b0472d90ab006619d43068b170267225443b889f11ba2d2207acac30d4e2b0205bc92709c61b444e283ab026502661398e5b15822b0c3a580991502055405b8ab70cee0f0c32a8aa6816f08d405b4099824603d455b809914920c2c1ba81311db208a479e40f58cee203c07a8a48816f02dc54789a902ab16b43a5812314922e34185837509d60fac69987b1227105065618e25023d04c65248123171a0dd48d2411f95362b045408aa720960a62052ca491502187c1158ac1014a045c2db82010f3e2a3c2d68e1f101e223c561885b133a13b454d900513dd045e55b8a4904562a045608609014a13cc51d8267036616c45618215077a020c31440a5949202941bc83751476000c09140a580ea2ac454085a9156e2b0430486a90e9224844088831108a21e443580a5151e045c524822b08920ef41e280390f022a9c041846d1476099c8d6828b117a11bc2818287051205f41af4117956e2b0454080a5151e1aa43a48ab10b5220c44358019153617246e08aa6814b2ac42d486a90e92204443487eb04ee48b2025c04b014903868358621066502be5d68ae501122d1203dc8f3006501e62ac81be80ef47143b1407581c202bc0a08a1300ea047c49b80e10f3e01dc03d89f50b4a01e443981310b32165c4e184ff0b8216cc0f089e109ce045a03cc0e10282284c0088a2f145201ec03c88a51399050603a8a2901c2350445388a5104a050409889a113861dac1b140758f0a1ddc3528a29023e24dc070807b00ea01e40aa8a13046e00444a78a2f06f2273418582be82ab1a94514811f126e038403d80751a82229c45288791026211c46e8155129e1b1435f89b3145e16c486988070786130c4e189650b822ca20aac07500f20de41604141823e24dc03b807906ee0c841b0413180ee01ec4398130823f260408f80e10b6e01ec03a8d0f09ca270c4d98a29028216b4355884108e20f0c5098237143a49244ae411f823e0dec03d8079145205547a58a2e82ab0384514894f1302343c4e18141110e16dc10081970f3e00444dc84ed1426261c1158e1f034a26ca0a0c07700f621ac098c3a513e9047e4cb80e1823e03840a089a100f601dc4fa813113860e9443988df124a41f41bd8981010e397c2e28d348283050403d807701c227d409889c3074a21cc46f8e388283047c07085c713e904c6070892509a62602070c01b0262489c070857d0b1223d403580771216055448241318036034409881410afa23fa0a0c2bd0036155c03b807b00f20e947c58871077a21e407e8d4112da1a8c4dd81ac82630344485411f9412006c2c4890e81df006c2c4804e81c334d408a801b0b1215f491388ff120a078c48740d18b12006a05fcc691b0e2d6a057c5830035027e1c88cd50375024e5608083139a2b0a046cdb105ad008e7458b9e80330064010800914bd006600c80090aca14143ab8df50efe062c5b684090ecd008600480230042275459a82ee8047008c1168019079e38647e5402380320f841e7800911f640fc4d8800911f640fc00c83cf1c320024011809280333f6400c8b1f0012027c44e90eb0f0a02345a88b1f00123f6400c87dd0efe15941cc89ed1f36228c1fc80ef085d027e2b2801b00120502049c56502723b948fc40198032023668d8009011a3f646f6856500360c5c18a81410d1e23248468432803343ac3c28b1f1a36002404682d705ba1f1c0c48aac8013159468d850524562b840048ded21d63f646cd87850032027c5a8809303be3ad4195877f0f0a02bc5f7902f01c243f2057c2dd1a9e070487e40938f0a0fe415d84e905ba071c0499114813f027c20083fd07f214145708d1b245648d42b2800921d61e146cd899500360c5c2a980331306077c75a81a0813f02bc68d856500123f6400c811f21d61dfc2828d9b1bda2b8491580d11fd647dc0ad84330e1635ac05f84b1123205741dd809e81a3346c00480af0aca37b42a684b1062e35aa057c5051a3615940048fd9003243ac217816500de084c2a887370776405c9cf89ce803346842288961277a10bc73780bb042500261ef850515c248ac00485651a360064068801b09a6401c4ad816f05d2168c0578131004e085c3c285b316120894692822718da2f6c8dc42179a360f7c00c80d12456159400d84d3200e05bc17480af042e15bc103879f0ba2386a10bc2170315089e1428226842f346c915850515c203440b783df0032159400d84d3200e0ba40578131004e168c4ad83bd00123b7410b8285044a3494113c11306b63aec13042179dba006c17485a312b62c243be839523ee375401985f303d7420c089413182621352057c0c1015d04c63c28131161105be2b2801b2456346c0688019079e0f7c2828ae1223625fc5c8899f1fd60a6c80b8dd51bb605bc0198c6d0dc2068675d85f30d1e089a098c785210e0a8c05c848881a300641e783df0a0a2b840688b910432134c12040d18012006406883cf0a0a2b842b287510262479c0168cb9029e0b940b94131a45604c40a7811f0322411a098c7571a3648ac00c80d104520f3c1ef850515c200b4116895b200e) (q (ReplayFast.packedGroup 6 0x1754125870d0ce644343468aa4804b187c06889f717aa03ac0518cdd0f3a009465580f506720cd469a873d06524344036808f062e1afc75b8edd183610a43f940f581a2187c08a8129025a03d419287cb202608a40928e4081eb03442698c85183e0df44a289311999009606880a319ba1e740758bd509a603d4094812d023e00948fc87cb0e861cdc2a891cd123100960688bd501ea047c269812908ea2c6c09680a319ba1e74114901d004a04964418eb91dba00cc1bd8de919b5009630f8b77047e009410e80330d06385208fc12d13ee0fbc20083f90066349c5e5864f045a2dda07ac0d1014633743ce80eb17aa27dc30f8339066a407419380f5006604641f783f90c9e2d741198b7682330cd439b87430672043c2a591b5263601546f2808e81eb1a0c12140a381d603445ea84d3190a1c3433b8033014632ac3ac8401021e449407a8339066a1d0c3a0854b0bae03148d480f281eb1abc4fb8749025204b408e8b1b0d8e046460f80f523fd04663a9876b064a1f2c80982190a3d043e6dc8f8d01820be482c939f0f424022051c6af01a2134c642852b09f2043c6668ff50f3e288457d81fb00da2c6c62982110786055c0518def06ee045460f89b70769043e06884d3190a13e429585dd0b4e15642e485d52302043c08bc9fd206225140f381471efd03ae0688bd509a632142ab85850ae633346528cab012a03ac66e870d0066043c020842b02d2105473a8334821f0d0440680f58d9a336a075c5850ae603446528bd50c3e03ac0198bff0ce6099466d40eb8f3a03442b98cab09a632142c29125199a155c4418b7719b61c8c01e88330b16307a03bc7950d0e01da06ec83720f1031e3ac814f005a0f242018c0d126a152a05bcd3524ad02961658e4081331a3c318842e81271ec417e4083a2360bba033cf590321012e7d88407009627540d18951127227dc4da89a306b1012e0338139024a012c283891f1795019e1ef8187047208c401c8fa280970f7c6cd801880432cbc3668b2c8033297c00c80211502024c55b804b1492045c052822b151e099c560812314920dd435a8b8d1886387a025c04b1cb600646248093156e012c561867700422a0435a8123073e0ae446c8f9d00ce1824560406791121d2459b8e331a1a13dc1de8d19151d012e0258093156e006431f86730c0e020c624824b16ca2b0c0338c6d062e0a842028aac8107024c55b867300422a0435a822915fe221c4338ac101063fca049c019024626a45248099158602dc01990970cea024a05bc0991586008454089a914921ae400c80b721c62a3c5608e5b02a902de4d48a4901322b0c185801900422a0435c8927045208c405b8a8f0e9616b40988ac0816f19fc62d80391226234204cc9a91492006409180111562026401990b7151e00f456040999352019e560801902460794524402180ce2adc01089a9149100860108ac300ce2adc85580330cea425c00c812301274124456889f0ebe2b02033c02115861abc3a4806714760064091881b154d019e55380191f9e2a3c01085a10131008600c8123154e008455b874900ce3f3c05b8a8f149213ec56083750c122e347ad8f6280cf2a9c51d80671a362a3c27d8019024606042d2837718920d7408c8ab10b8215ac52d4067954e00640918a3b030216941bb8a9b209640040f7402189c61e74432900b21560f6c34481fe8033249c010801900ce2adc04980c70d7a1d4c4cc409380ce2adc0108019046a402a033c0210032019c0498a490d7a1e7418b84e32629024e033861f004200643a982a50fa61e746f58683021e03ac3d08a6680cf00cc3398021003224245588aa70b8e092c1328ac0804b0de45804019804a2adc0338019064a029438b4067864a019c19b802100322a3c5408025156e0f0c35a85ad1582024c0198473022a0f0c2d6888f10b60e3428d84f709f2155c2a38a9a81270c943398d1f071e3e944434067958208a40108a81004a2adc35a8019151e0c9470f8887232e219c5a4804b910600ca012ca8100322a3c2d68021004a08d48958ac100661b5c0088ab1151e1a248628073077a2a6c55189fa804b008435d8753004a266451d40258042004400c86bb0ea6065c2df866a80332a0401083250ed6249c7e78a3b0b6200941bd862100320044558846d00ce292402582670d720de404989df00661f1c06e824b1aad037677e8ac081272ac42368aa7153617546b4814880cf0c9469d87890536422a00cc325004a0dec1b681790c420a145538a8100421dac55b81170fea00645588a9b15821dcc9b8402580ce2adc01285b31562024c46c93391536006408b409380ce2adc01285b3156211b45538a811f9e28ec2d8886d1a62292400c8a9b0106462a033c021124e004484d803905ce3f5a012c61f022e00843a991b280432b0c0128ab71582396c06e8a4900ce024c5478021023d024e0338a81004a2b045618ab70cee0f0c041890080cf2b045618025156e19dc72d80dd14921b143e288dd0ed6019c55889571536346c5478871154e11b462a91930f21009672d8ac102b603d456181330cea00cc4738a490616024c45688d90df206c459484c31f3a0dec2e080250c42166c54782851476099c78f874b06f213aa049cac3026619d401988e714920c2c72d815b150203d404988dd0f621be47ce8025151e) (ReplayFast.packedGroup 6 0x32941f8407b886205ac2164079800600f46fb801900221e74092801f201a134c14f80eb07260e641bd809124ae0514404894922b201e405a822901763aa419987231dce01ec38987150cde1a0c35e809b041a00cc3498157012a02fc70e8c5f067a274a03dc00300221e7400c812507320e4c8ac80b5007a495c6fb80911012252405d8ee700f21d4c00f85d701aa026c3818ca50cce01ea06ac7870e2210a46f940bb8d7e37942718a0e816b02d419c409b8ae6007c2eb84ab023101e6001879d072600648ac803d0122495c4a48df710120044092837b003e4034269829f00f2022c1fc80330496026c20b840f0812039438087151bca2814352820d066606bc05f8e31022501e6001879d0726456401e92571bee024440480790d06026e713871280f300440018019003e00f43ce8393012217648ac803307ee1d6c12580170766329486b8e0904de285468490a0807b000c00880190f3a00f403bc0f5072500f63e58d3513aa1dac269879d024a1d4c74d80bb09be00f46d78de511062efc0b38159119624d425e842f1cde1d6c45d403d9a6a04b43e583250f3a04947209012803f1e7409287091b7203046b7939e8007000c02780110d1a1a0c5f38033003e3b746d7831703f2080c01e8de509be138c4a48694807b1afc364890d01f9007e00186830d1a00cc0088be7168a097c07e40038f3a007c0088eb7047a01cc1ca804f00ee22cc4c185ef007a004475b823d003e36fc18d830910761e744ad8003048a2eb436e891c807b01dc07e88b3009e004475b823d003e266c0368dbf06360c245a28be7130600f47898e750d921b741fd80d51be22e7a00fc21f00ee22cc3ce8983009e018c11080791096007c01e83090e320e645d18710803f1e7442580c11fca24d400f403d80ee22cc07e8eb7168a004441d879d17ce256c0018bad123a1b2436e80d504762e7a001c27101fa2d14027845b1c462b94001896f173e00f45dd407980ee22cc10f80111d6e20ec11e8be712b6013c3c286bd13722eb413885a900f209f403b88b30d7a2eb475b8b45002220ec3ce895b009e388c57281f90006246203cc0fd168a1adc85488f91b9a21a400190ac80ef013c008825b17ce00cc3ce8eb70ce6092c11e883b05a6428a039c99b1b7e0e24056861104ee157a008c6bb00221e740398019009e08bc03b801b1ec226a41b982eb0afa1cdc273809b066901ce3ce86bb00221a240688eb7025e09c44c18b450cc23cfc5dd806b024e2b9407e81310db208a403c8073179104c63448eb70d763b1c4c1812715ca00445a282710f3a1d3c07e84e1007a2eb45cf8e230cd60c241a34127968a0044138812701fa00f45cf412f8d123adc35d80eb06e60bac6d04125988e390a07ac7cb0f42188206dc6750d9a1a9c46d88dd110a1ec48de898e8157160400d4025801603445e48bdf0b8600940558aed023a2b942ea835d173e036c1bd83f1043e019c1b740db81a20474572800b1792170c1ae8b9f0f1e236443680db17e637ac07d40db8016170c3c788d910da463421c88df10f6167c405817915ca0d745cf898301b617ac26184c9175a0f6450c83d30b723554246812f065648143c1883b0ffd036e4058ae503ce06740cd817102ea0eb4097806f17ce0f7c06d8bad1a9e1ac46b48a2c81b71b041f38492815701d40688bc912fa002c5ef85c30b3e009427f80f517e602ac5dd8125032e07e40b8811511fa3f1c42c885310aa10e443b885d10fe14d429b85e90bce256424d83a10296036c93784c3175a1fec3fc87f70b7a35549648539105222fc1f9824d088d04965e4800b17be170c2cf8ae50baa407c1a0880b13fa06644a240ab81a203d45f9898300162f245ef85c30b3e009427f811d15ca1754051901f06ba13241a18341173e2eb4884914f14320f4c920821f06060cac055411d83f2272207ac0d11306009407a866112b62f9c5e4800b17be170c27f85d5203e0cf41a08c130c1203f207ac0d113062f7c07a80d100162f245ef85c317ce047427181251106175411e883b217d049635e879d00162f245ef85c3006604d4125811f8baa442208ecbbb00162f245ef85c3175a27bc429886b01f503d65e48ec70d123adc1548bad0d761e7400585c31e7203f421f916f1f32130c491402581a2002c5e48bdf0b862d2c0a384ff0baa03d4576811d173e0d740128ae4823b03440058bc90b8604741bd93390ed223642dc886d01f504765a5836d065a055a07ac56706f60cfc1be91091fde2e7a051c27113d6179c1a087de804b07e4688400b804a002c05180d117a9028e012800b01a227dc66889a916ee028c2b980eb00e219bc344867f19ba00cc5ff86cf06161acc37b88af115622148cb86510996285c7d983ef183e0dec2e08e6f010e3aca075c0130421028e4d480eb01ea028c008820481eb034465589a909a63214344867f040a2ffc74e8ccd194a175458e40eb81a2134c04a8cab190a155c2c28ccd194a028c344867f0856337401980410d9e0d0440640a381a2134c642912513522ddc3a589f701460454094811d17c62c6c807885b06f235c441c40a381a2134c642912513522ddc3a583351a6a0c7c60f8d8119b5002e00c8a9f009e1e6400d92270016160c3458a9115062a743b181e30e6e4242012c0250032013c00d922720aa160c74e8aa1182a)))) (q (q (ReplayFast.packedGroup 6 0x1f4016803f07222c2c7b68296807f00440008ef7003e0064075806d066a0c9c03e802d0efe01ec1c590d906ce3ed483c904503960cbc0c4803f079a43ba03dc01100023bdc00f801900da000c46587f1066a34d430887370e820e1c18386651d76444203cc01100023bdc00f801900de3834707800320f20e541cc82f91236173c18e89a51eea0a941678125019a306c03983310bf62b22039c3351f6a3d741d79044803f1e6400f402b834e2b92008c04f01a20044000803300062fcc36786e122210046001804f01a22fcc4c180011dee01b40088be700e200ac851824104360864039837b0c4d01ce872836b06fa2e7a038c57318f6100473e86c68057000402780d11dee01b4001806f00222f9c41d822900e636fc015907904de2fcc35780710c22273c1098b4b03963ed4822819915c901c602780d1179241e40018bf31c1a382c707837b1a3a167401e82710b923954748403d809e03445e485850692002c57281f3171d00ae0018bf30d5e1df43628b27072a03f45d68f7506f60d5c16f8609111211a4311401180023bdc027806f0006184c008822900e643d483380e680232d4c30980011dee013c068800317e6428c01e830b168a2b9c8ce803b23e22bb4210910a8003000c13b827d002200ac0008bcd117e00f630984a1175a31ec0018bf3003200f413885a90992010c01c802480872f2413885c917762bb427c80a2807b184c250858514422b940c4803b168a02bc6ab8e228077081c3098ae720ce36e48f8830f083a102c0598dbb0ccd0006015801904fa09dc000800309a603ac01d8ca30e9600f42f980c31afa403c70b403d807600ac00c806d00de03ac2698001000643e42ad8ff10d8e0cd463d81151b8a05a40218205046a00f2021c291160a418a01ec33500062cbc00c84d3194636e4060891b06f6002c809901b10462bf201dc02b003201b403780eb09a6000400186770cea00cc87c8ff10d8e0cd463d81151b8a232c0b4803d046a22e41fd866700760c8c060403d81d6134c07382051faa00ee3d58b05061900ae3cc80ef003f40ac0688f9a8023004415b83411d56007c499875701de03440a9401f8032004415b83411d562f4c2c680010006007c075802b0ae600d403885f2806b4464200898d0ccd00ae1a081571d55007e0018bcd117e184c1be8c7b173e2d2c3d0836e80232f4c00080030022006400f8bf3179a22fc3098c7b2156408c5d6858504e21324778898d1d81007e5e98389071624642c68bd30022006407584d306f6000400183251a6a021c08a812d25ce3a3400f86c718f6408c2c290630cee0c3406181f0803f00042f980330186403c33a8f25165d004606889330eae1ccc5e983891da224fc001804f008604840e480c30942375c6b585d91ab5000e0088003003e2a2c459922700363d843468e9d0afa1cdc090802b20560cd4460811500760dec544824b006a3bdc3398a8703c62a5201ac03d003e000c00d857d244e22cc545868d02423d8439b8335022a00ec1bd8a8904963a74815802b11822f4c1c4801100a23adc7548731072e3cac1f680a1032e0a0401a80dc807b007c001801b0afa489c4598a8b0d1a04847b08737066a045401d837b1512092c815802b1182054c74e8eab05023f9a01dc003003e2a2c346902b116600ac460922702a63a743088fdf04d60a0405a401f80061e7400f8e9d00c6093c06a401f807a37dc008803b1dba35ec1ff80330e460044001801900f200ec76e803d1bee35ec26f807b0f3a04941998393139e007c12580bf011608a426f801901d61e74092819309a60a7c36484bf0dfe027205fc0030672157c46582751dd202d61a08eaa811701e43c2879d000600f46fb8019007635ec26f870f0cde092c0088edd00f6049419989cf003e4034269829f0452022c67c88cb1ffe3c841fe842f077a07aa045c79d09be1c3c3378edd066a023c3a18737175e3bb420985d507e2130478e843908f501ee4e780eb1b56055c0b08339011e0ff402a403b80f21e14001803d1bee004400c80eb09a61e74092837b0122495c03d83330076051c0ab8d170ae64e7c3b68949060e0d1c05a8159015a38dc0458ea9066a138c20780330e860c7c39b88030a96092c3da834d035e205c6508d7f165902ee5928ce506ba30aa04ec24b022619cc13c809d208a3f9c886910501f204fa04ec6730c9500ee01d803d273d01866258c45128a315a01dc003003200f46fb803b096e01e4048925700c200443ce812500f6023c720833306f61e1400f900d09a60a7c1a38399198e1a0c4658e370066138c23b841b017e06bc0728e3119f501863c2812d00da2ebc0b68389101201841a3403b800600443ce8019024a00f46fb809124ae01ec03c801f09a6005c01d809d0b7e138c73d40b5816a0e6203dcdaf062e20244a480ba807700f400180110f3a00640928145012201e400f84d30dda0ec41d5800b0bae16fc73784e308fe3294700803b00661a0c4418e751d6100ee31f824b15ba43cc88790ed2086440c6378181007501e63ce803d1232000c00c8079062603543ce8753071201ec3c3873d066a4d2c46582e280f7000c03c831301aa0c5c008870500f63aa403940d5a352455a03dc0790e0a1af401e8df70626000c00c8e4d125e03ac0088389003e134c039869300f60ff425d81570137) (q (ReplayFast.packedGroup 6 0x19bc019855304961b3c2b990e720920df445788ab173e22148cb86511f660db41f785c1226d004e0278d9100062fcc5a2837f0722057c268820703f205845568d2120d6136c11e8f3f1b2e2d4c019401182ae00160858101000a0cdc027814f018217541ce8cad02c60092002c101021a042c0148013004e000412c8005066a013c120814f002218b43a2801d20650046006867f0eb500363ae801a800f132c190837d181100160808bfc8003000c000826b04c60974125833f000a001c0068611056e44b40238dc501d20a3c6cc831d01a20bec0198f1300e20cd4037400d80060004135825d067e0014003834304c600345e98ff71b8a2ff4000826b04c60d0c0068ff70006097419f8005000e2f4c023824b02a2055c2ba8033009236b4038400d8006000413580050686092c13482f91bae36641c4831d10c6032407180f11d7a3a54006800104d209ac76b8ea5006e069c0088ecd03a603da008c00104d609a47978ed706863af4124805d1696042471e80a902ee3ccc69e853d03b212741a540079b7e266c85a82f9249900160008343067e092c12e826b00060a940028dbf133642d47ed80ad1b8a41c419c804f02c6006c5f98033000e00441688f3b0c4e2f9a008cfaf1ed60b6c0d3853115c9001e7d79071058e3dac06681a7075e2b9481b83691e350016152800106860cfc131826b000a0b141648bd3225a3fdc7c080ad1b8a033c7dd83af0632413a002c001067e092c131826b000a08cc11680070c220adc89686211b8a007c1478d8b066a00cc1808b5c800f08b411980010496001c0088bd3015a371400f8cd5016e0cd400c803316a238fc0b180c68023001c000824b273e34d44ea8dc5001b34545788575006a00ca003c22d046600041a1826904c609ac7fb8ebd051e0b3418a8f4f000e27549cf40078002092c135826906863af400f803304c63fdc1c48fd3049201745ae83fb202239d43338335126a05a4812902103b2129c2f0834a800b00041a1833f049609a4131826b0006013c00280071fee3af46d38da51b460b3c1c480471a3a3f4c068859d0066260c0388bc9001a2bec01d905f0079003613885c90baa4092003c005009e0004125826304d6001c5e98db902c602b4138801b2286420466a80330bca178416c86db228a371c4e04007800a013c00389330aea4e7c39b8b4b06e1001e002838925060e2c16682cf009e0004125826904d6000c5f980331306001c6a28e951dae3474006859d18a216dc7428271175a132401a8042801b260c572819b034e3b347528f5d169604240288d250285001e0238071169638fc1b8939e800b013c000833f04c609ac30882b7225a02b46e28163059a273c8428fbf00363e140e8802a8003000c0008069000a0a042c68bd31c1a0044308800720f203b4268891b1f6a00b415282cf059a00347ba80cb075e41140dc8066805b0004140800300d22f4c2c6800720f203b448d90cb0022184418e82fb1df600b402781610faa373475d8f1306d500b6000828100d22f4c001800720f203b418e82fb1df6004430884d100b20cd2003c00100d2004415b82810c222f4c2c681d7005a038c7ba802f0f42001c31087ed032e066c8574007800201a42c68bd3002200b418a82810c22000c02782f102ae15d40038bf2805b079c000806917a616341408003123600fc15282cd005a3dd201fc003000201a45e9858d1236004418e80e71c2600fa037c2f102ad00fe001800100d22f4c008828105f63bec02c858d007e36648658611003201bc3998dcd1d760cd459c8d1480df373475d833501d63df202cc2fb0e6e3c4c4998eba807f1884136836a805b0004017806900220adc0eb81e7050218442c68e2d104e3ed40cb819b00a2411403f8b4b030a18841b58b91072a04ec274401180ea0004140800300d22f4c17c8011127e16344998137005a44143748efb01e2246c86582ed063a0a942ee87570e6e0e2483c80d30716016448c8e29174e0d3c7a389db221a19a424b81d9051900b62ee838920f2178c8f1910c80230004140806917a60e2483c82f90716000c00c801101d600b448c831d010e038c7ba803f165e066c0c79044807f000c000837b050201a45e9838920f2006400884d3005a0e2c48c808705f20c740718f7501e2441422187bb0ffa07d401f87bd10924c140698e0b04ea09ec02c806f005e07dc264818280df1acc0d581a901121bcc8d2849f041e07a4266403f97162b3c5b4867d0d6206a44c5402d80220064000828100d22f4c1c4907901a60e2c2c682a5059a0b1411a8f75024a01cc198901312310046000828106f609ec0018bf301fa0b0c0d886cd1161001e07e80ff0d9a3bea000c0011dee004400383390f9636fc6e2939f0c21001e03d801100023bdc00f801900da01bc075800300f21e7c016811502520cc46e281690c223cd47f3888d22160e2c003807d1aea0b240c7837101224c8c2eb9111221a3aec0388ca4800f41e486c80d903aa00642698f75007e411403f809f028a0c641a789db2196125c17082ab1e2e0d2c5b48097255a2514003814c807f075407c819b1a0e07b40ed910c805b01ec03c877f000241e477b8011003e000c69a8fb5005a3dd40e880cd034e2cbc579837d21ca0e2c33c8072805b004419a83270e8201ec03c80011dee007c00c806d01d6) (ReplayFast.packedGroup 6 0x1a3c07589a9003a1f2c192808704623a0200ec001000a489c00c800d0066092c001868f1352134c1bd866f0122336475d939f1b72436c6ca830b1d3e2e22006c00d20aa0064002801d273e36e200ed05500060034000867f003203ac00e8157005a0d6c269809500163a0c14f866f0baa329405d86090042045419a8339063e08a4974402180060014991837b000219bc831801304ba1b34887401d801a0014991809120aa00642b9840123a6043c2eb8fbc8027004c831400da0aa0064000867f010e00346b74013861a47cc6618cef128a3282006d0550032021c19289d51a6a00141c287cb01d6004400683cd09ae063c8098e49059207342468399089a080c4a4400da0aa1d4c3b5832513aa006400888571a6a04543e58229010e00141c284d301d6000433f837b00063c7c009800d1b721e7c1038c97058a2f92006c229000a0dec000866f0006418c1868061001a47cc852400d80063a0c114800506f6000433787bf0992003418482631de610a488040139d0619bc2ab842b0b0a10943df9063061a01842648b9d001b0d448f98f1c800b0014000800300260064010800d03f23e34016801d0066092c2b981751ffe10a4370802e803b004c00c800d03f2000400283910042000c2b984010ca6474c2a682fb1b7500360108013003200140008003001a007401a87590ae63754695840102ea194c28691d30a9a011414e82fb0dcd00d64e783090cde1a3c019819f049615cc0ba8fff00d203a42118429082e351c2a68065201a24ac01791f913520e5411492e71236038414181cd06d6200486f8ebb0d3900be5f982710d9e2d3a00ec00d0042004c00c80051b1a0004001820704060074171802f0e861cdc2b9900d0fb23754776817300ca24ac019808316ce257c08283f9049603841888ebb096e384406f402f8006004c00c82070406003401080010cde403401783ef08020ff4019808316ce257c2a9824b01c23aec7db8e1119961942017c013003200842b9801d040e0034002800111c6153401791f9006a000c8db8098805f0084009800500062fcc4c18b57172600cc12586cf036a0d04873401d802600640068021000a00040b588cb005e260c20b88e30a9a17045ab8b93003900360108013003200140008391001a081c0b588cb005e105c2a685c1003a00d62a08292803b000c5f98033003a3eca017c335082e0192006c00504fe0d0c1a0800c805b04a40fc8d2a804300140098021003100a62e48cc518f22c4c0148b6e805701ac5908cf102362dec014c6cf0e961bca010c0c1013603042ea401f806619fc5f34013a44e0004077801b0aae1e640018e1320aa0344345857d0b06079c03b806b0246001c5578aab0e1a2aa2003c37d0006001c5068a98800f27f42e48a950e1a2a5a002c005000e384c91389a7003500466b18bcb045a2d72006cee904f64332003c00d000a0004003801100061a3c02580190ea6020c0ab872d00260564096934b02520e540ca87c90e8a1df41e883311b1d004e00c81570e5a030419c86310c5a247c2b9811107f22b142a54011800e00640068005028e00043378003002619fc67e801f1a6a0ce419a8011186e08a43a091d306fa1b243c688d9111223e4682401f89a62d64060806b1462051c0ac812d02520e443638b2f01ea004461b91d300420df41bb86c917023612009c0070032003400280010cde000c00980c10cfe01ac14f801f02b204b4094839101ea362c363815723a61b240108b8106663b645208d84804300a4285812d11722f2a00fc007001a0cd43a08d351b16006419c801f0466271c1fd866d0e86030400280210722055c014c57316ce03cc83a402182c2055c98d9074803f003419a87410e8634d400c83390002004c33f829f018201ac0018005011e2e04026801f030a0ccc4189197004205840ab907523a6170488e402180320ce4047806d009a000c06081770bda15cc01089ae803f07e478d401389a60062003c00d00021cdc00387590006051c00c8b4b1cbe004447291f9018219fc114800b194a0d6c5de80ba8023331461b80c109a60df467890311945001e00680190e6e0004001868f0eb626a42a4853f0096001c19a91f9018237140ac8631085e0e444a1836b1b29001e006800300021a3c0258033049626a400c873711ca051c33786cf000e004c0088c0b06662904579874b0751004639b88e51d65003600280010006013c008800d17e6055c3ac80330d9e0304138801d0f16171c005401d80060ad45f940138d9e1e345b288db0e4241a2008c04f01a2000c5f98011018209c400280010cde002c2e3801303f20e44184830f003a2e7c9238e391bba23745d687b105e500764c1800317e609c407e82b121ee02145d64013809e034400585c700062fcc7f58ae506ba2e7c1b7828501fa0ab487b860d0c122eb401990ab17cd00460278003002200746c880131e1a0c246eb8075009e36440018bf312fa05e4000866f00163fac0cb922b03f23e345dd82710bae171c897877110e221cc19f83810f62237c83b86fb0b960d4a00ec011009e15cc0018001009e00446c88b450026375c00e80031bae2fcc000866f0cfe08f441d8be7003e0cfc313401f809e000c84f909907060df45cf836f0182257c1638271019203a407680f11ece0774750909d005e05fa00ecd9117e6))) (q (ReplayFast.packedGroup 6 0x10942b981cd194a424c6fd87be801700140008e9d20aa006400983390452003c269800d0012081c035821f000e0c0c59d81f90c42016c001801704460fec0478ff1141e0b641e6800b06b63f8405d843908f223e4222842f110e41b42b9886b09f632942c94013801e1cdc3a1800500023a7482a8019001a00241038007049e031405e805b0662349c0b384d107f615442ec8ca51d9d003e00280011d3a003405e824f20aa0064007821f000e0c0c59d83930eea134c00481f9040e188402d8753000647e419a8229022a04b469381670a3e088c1fd823f05b2120c005835b194a19bc05d801306fa2ef461b400f8e8218640fe400d800a03540004007800a00049b7907f1009001600082470006013c002800704e203bc5f980150eea00347348805003a186c1108b9f0aba0c841be8bc92672017c46d8ae510320d340a3800e801b00543bf8005009e000400681f9025648ac0048391031a055c007c0390239003600a877d01de000c5f98005009e000410f801b0172002472a800d05ae0b647d0820907ce059c007400d800603bc5f98b45061641ac0008007002a136c572800d0efa001471d8d970de600cc89388be8037000c000800701de005426d8ae5001a1dd45f98271000a087c12b91a904a2476c30d8221168a3c34835855d061603f45e486cd0b9238ec4d6400d8efa2fcc10f86c9060a05ec8d488bf12b6476c006401580360054077800704e2013c00e8b9f00420e540fc801e8043005400e939e803f2b941ae800a803b000440282210c3603bc0038271000a087c3b5836b06e215741bd817917924ce446c886d26e2002a00dc015009e000410f806307320e4c0138221049e07e4782401585a60002003c005009e15ec00d8005009e00044c18207055e002448b4005809e000410f800301a22fcc79f8005040e2bec2c28009175a288412886b115ca005401382210016050c40d8def173e3fac1b840058002001c002800986060bdc1c84005800e000c02780d117e603f436682c300d609c479f8001043e46a41288221000a0e441b58309173e0df48ff80811c562b945a284c910fa2eb2002c0070006013c0688bf301fa1b34161806b04e20dec3c688dd0f62001418486f71c5619bc45f84c909222eb2002c005009e03440018bf3000233540e28f3b168a203c5f340078006013c0688bf301fa1b34161806b1e7e000410f81f915ca47fc5cf800706f6495474b83030712361400a822120d62b2425281b705a9001e3b5804f01a207e4572806b04e200140018f3f17762fcc000821f06d61d0c39787371356279459d80c5060a001c0048bc91cf222fc046800d8de62d12004c52b0ab217242e99182800f000418280c5009e03445dd855702d605842b98bc90bea17248138040800b013c06880031e7e2fcc000821f1cd2233c12b825500660e4405c80c504421b3c10381f904760b0c0358ae523fe2e7a000c00d000e013c00080050f3e081c15785b30e0e3eac6f69492800b001c027800d0afe002c055800317e600141bd80010cde09c4012907d0012346c46e8b4501262eb2006c007001a489c001801d04e23cfc5f9804f000a0dec005907d11b2237c43d802103ce07e46d98ae509922eb400f8b451e1a48c200fc8dd0006001c5f980010cde1b1407e80db1b6e007a010c007003a09c4005800d244e2eec002837b20fa23743d8877102f200040018bf30cde00844b38bf31bba2d1472a90488043001c00e8271001600349138bbb09f600141bd907d11b221b4461843911be21ec3b885c70002013c0018f3f13062fcc3378ae50cbe008c1c28021175a135c01482c31b9500a63b78e5308823e7c07e83091d4500862e384c90d62262c0ce8db2803b001c00692271e7e2eec4c1800317e6013c002837b1f1a1e7c1038ae500162bec5d686b110362e7c1c28917073202cc2e085d113162d9c729400d800e013c0008003001a081c07e80d115f616145f98e5d085202cc2e08b3101f50036035800704e2013c002837b000203445e48aed1776172408b4007800a001c0108019000200740a9801b08560b8c014939f003615f43e58d35064a1e8411982cf06e2359c0de8dfe800f00a400e802102a6000400c801b08560b8c2be875d0d1600343a9902d155a08cc0038d35064a029c1b880a5020e359c0e1813c800f008400c902d03ce00a400d857d0b0601ac2ab80010d16007400680050cde000c92b80910246082c4a4800711ee2aa40e780b1152500a60108019003615f42c1806b00021a2c832842b0aae00740a9800d000600a4816827f155a079c19e802b0246001c5578aa9039e2a4c0818aaa805734d41928051014e39041b84029803a00840a980010032006c21582e30afa1d743458799001a40fc3a9800500060be41c4831d1232416405b8d9d1d5204f428780308043007400680010cde000c06880eb09a61a3c0198157135200b4102806b005600a40018001000a0dec00e800d01a200cc34789a901d6055c01680210496177408f842b005e1f2c58a8cac805f001400e80eb02ae0004006903f00060344347803304960dec4d4802d0042177408f842b05c6109420f84d30c3e1d4c317891f0736175477a90ed220609ec06b90d700ae347422d85be8043134c068866f040a0a440158a3f06161acc5b1401d801a000400192270032) (q (ReplayFast.packedGroup 2 0x10042ec90d1194a103437789ac801f00140008e9d20aa0064009833901d6003405e800b123e000c0088b81000e0c0c1c9821f0c42134c14f8009040e01ac0fc83331062465c6ca824f16ba0134029800f0e86079c02d8e750cde0054868805520ea130c2e08d51245e0c2c5948b78802b19bc14f806b0aae) (ReplayFast.packedGroup 1 0x18001043e0014003805b1d3a003482a80bd018a0c0c00480190c42081c0fc80eb09a601ac00983390016004448f8b810666365414f800f0cba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42121 : (runProg 6 (evenMask 217) (s42121,get4 s42121 0) p42121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h63 h64 h79 h84 h91 h94 h96 h100 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u26 := (R u28 (R u27 (R u20 Z1396 20) 27) 28)
  have u32 := (R u28 (R u27 (R u20 Z1399 20) 27) 28)
  have u12 := (R u28 (R u27 (R u20 Z1402 20) 27) 28)
  have u60 := (R u28 (R u27 (R u20 Z1403 20) 27) 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42121 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,Z7262,(R u1 Z5 1)⟩,⟨(R u96 Z800 96),(R Z4660 u117 117),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1799 100),(R Z5543 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2505,Z6428,Z2505,Z2505⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,Z7442,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 (R u20 Z990 20) 28),(R (R Z4857 u12 12) u60 60),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1962,(R (R Z5764 u109 109) u117 117),Z1962,Z1962⟩,⟨Z2697,Z6708,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z415 65),(R Z4012 u12 12),Z7623,(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5013 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R (R Z5864 u60 60) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2914,Z6823,Z2914,Z2914⟩⟩,⟨⟨Z609,(R (R Z4307 u26 26) u60 60),Z7849,Z609⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z5301 u60 60),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2284,Z6148,Z2284,Z2284⟩,⟨(R u126 Z3204 126),Z6990,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,Z7288,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4703 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1859 100),Z5566,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2576,Z6476,Z2576,Z2576⟩⟩,⟨⟨Z296,Z3805,Z7498,Z296⟩,⟨(R Z1074 u117 117),(R (R Z4878 u12 12) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5784 u60 60) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2744 u61 61),Z6742,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z472,(R (R Z4041 u12 12) u60 60),Z7674,Z472⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5040 u60 60),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2183,Z5964,Z2183,Z2183⟩,⟨(R u57 Z2946 57),Z6867,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z658,(R Z4415 u60 60),Z658,Z658⟩,⟨(R u1 Z1672 1),(R Z5364 u26 26),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2354 62),Z6224,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3317,Z7059,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,Z7327,(R u1 Z45 1)⟩,⟨(R Z914 u84 84),(R Z4775 u12 12),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1885,Z5712,Z1885,Z1885⟩,⟨Z2619,Z6576,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z3861,Z7566,(R u71 Z328 71)⟩,⟨Z1101,(R (R (R Z4899 u12 12) u60 60) u117 117),Z1101,Z1101⟩,⟨Z2024,(R Z5811 u117 117),Z2024,Z2024⟩,⟨(R u126 Z2815 126),Z6764,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z490,(R Z4224 u109 109),Z7727,Z490⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5204 u26 26) u117 117),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2226,Z6020,Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z689,(R Z4582 u60 60),Z689,Z689⟩,⟨Z1720,(R Z5384 u26 26),Z1720,Z1720⟩,⟨Z2401,Z6276,Z2401,Z2401⟩,⟨Z3373,Z7160,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,Z7386,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z974 20),(R Z4815 u12 12),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1927,(R Z5743 u117 117),Z1927,Z1927⟩,⟨Z2658,Z6654,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z3886,Z7601,(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z4948 u26 26) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2067 100),(R Z5839 u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6804,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z579,(R Z4279 u26 26),Z7826,Z579⟩,⟨(R Z1472 u61 61),Z5270,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z6068,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨Z3118,Z6937,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z722 7),(R Z4615 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),(R Z5403 u26 26),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2461,Z6356,Z2461,Z2461⟩,⟨Z3424,Z7221,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,Z7267,(R u1 Z16 1)⟩,⟨(R u96 Z804 96),(R Z4667 u60 60),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1847 100),Z5548,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2512 57),Z6440,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z3776,Z7468,Z267⟩,⟨Z1030,(R Z4863 u12 12),Z1030,Z1030⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨(R u100 Z2704 100),Z6715,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4018 u12 12) u109 109),Z7627,(R u65 Z424 65)⟩,⟨Z1182,(R Z5019 u60 60),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5878,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2921,Z6833,Z2921,Z2921⟩⟩,⟨⟨Z623,Z4388,Z623,Z623⟩,⟨(R u96 Z1640 96),(R (R Z5308 u60 60) u117 117),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u100 Z2288 100),Z6176,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3231 63),Z7014,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7292,(R u65 Z32 65)⟩,⟨Z864,(R (R Z4715 u60 60) u117 117),Z864,Z864⟩,⟨(R u100 Z1863 100),Z5572,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2585,Z6492,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z305 7),Z3823,Z7510,(R u7 Z305 7)⟩,⟨Z1078,(R Z4883 u12 12),Z1078,Z1078⟩,⟨(R u7 Z1996 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),Z6749,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z478,(R Z4058 u26 26),Z7686,Z478⟩,⟨(R u121 Z1271 121),Z5048,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z5977,Z2188,Z2188⟩,⟨(R u121 Z2950 121),Z6872,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z666,Z4535,Z666,Z666⟩,⟨(R u65 Z1689 65),(R Z5368 u26 26),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2362 62),Z6232,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3322,Z7073,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,Z7337,(R u65 Z65 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R (R Z4782 u12 12) u60 60),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1895,Z5718,Z1895,Z1895⟩,⟨Z2632,Z6592,Z2632,Z2632⟩⟩,⟨⟨Z334,Z3874,Z7573,Z334⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨Z2044,(R (R Z5819 u109 109) u117 117),Z2044,Z2044⟩,⟨Z2825,Z6775,Z2825,Z2825⟩⟩,⟨⟨(R u27 Z509 27),(R Z4240 u117 117),Z7770,(R u27 Z509 27)⟩,⟨(R u27 Z1355 27),Z5226,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2235,Z6028,Z2235,Z2235⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6911,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4592 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1734 u36 36),(R (R Z5388 u26 26) u60 60),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2407 63),Z6300,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3380,Z7183,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3732,Z7396,Z141⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z4819 u12 12),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1937,(R (R Z5748 u60 60) u117 117),Z1937,Z1937⟩,⟨Z2663,Z6664,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z366 71),(R Z3984 u12 12),Z7606,(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z4970,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z5844,Z2071,Z2071⟩,⟨(R Z2876 u127 127),Z6809,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z587,(R Z4287 u26 26),Z7832,Z587⟩,⟨Z1487,(R Z5275 u60 60),Z1487,Z1487⟩,⟨Z2272,Z6089,Z2272,Z2272⟩,⟨(R Z3123 u92 92),Z6953,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z762,(R Z4630 u109 109),Z762,Z762⟩,⟨Z1757,(R (R Z5408 u26 26) u117 117),Z1757,Z1757⟩,⟨(R Z2477 u64 64),Z6376,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3441,Z7226,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7276,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4684,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1851 100),Z5553,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2522 57),Z6445,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z271,Z3783,Z7476,Z271⟩,⟨Z1046,(R (R Z4868 u12 12) u109 109),Z1046,Z1046⟩,⟨Z1974,Z5774,Z1974,Z1974⟩,⟨Z2723,Z6727,Z2723,Z2723⟩⟩,⟨⟨(R u65 Z431 65),(R Z4024 u12 12),Z7632,(R u65 Z431 65)⟩,⟨Z1212,Z5026,Z1212,Z1212⟩,⟨Z2136,Z5910,Z2136,Z2136⟩,⟨Z2926,Z6838,Z2926,Z2926⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4400,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5331 u26 26),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7025,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7299,(R u1 Z37 1)⟩,⟨Z899,(R Z4724 u60 60),Z899,Z899⟩,⟨(R u100 Z1867 100),(R Z5579 u60 60),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2602,Z6512,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z316 7),Z3829,Z7521,(R u7 Z316 7)⟩,⟨Z1084,(R (R Z4887 u12 12) u60 60),Z1084,Z1084⟩,⟨(R u71 Z2012 71),(R Z5800 u60 60),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2786 62),Z6756,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z482,Z4103,Z7714,Z482⟩,⟨Z1322,(R Z5194 u26 26),Z1322,Z1322⟩,⟨Z2198,Z5996,Z2198,Z2198⟩,⟨(R u121 Z2954 121),Z6878,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z677,(R Z4546 u60 60),Z677,Z677⟩,⟨(R u65 Z1698 65),(R Z5375 u26 26),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2368 62),Z6245,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3335,Z7096,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,Z7364,(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4790 u12 12) u26 26),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1919 u109 109),(R (R Z5728 u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2638 u59 59),Z6620,(R Z2638 u59 59),(R Z2638 u59 59)⟩⟩,⟨⟨(R u7 Z338 7),Z3878,Z7582,(R u7 Z338 7)⟩,⟨Z1118,(R Z4938 u26 26),Z1118,Z1118⟩,⟨Z2054,(R (R Z5826 u60 60) u109 109),Z2054,Z2054⟩,⟨Z2832,Z6780,Z2832,Z2832⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4248 u60 60),Z7796,(R (R Z540 u79 79) u91 91)⟩,⟨Z1450,(R Z5260 u109 109),Z1450,Z1450⟩,⟨Z2239,Z6044,Z2239,Z2239⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6918,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4602,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1741 100),(R (R (R Z5393 u26 26) u109 109) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2432,Z6324,Z2432,Z2432⟩,⟨Z3386,Z7196,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3738,Z7409,(R Z188 u84 84)⟩,⟨(R u20 Z982 20),(R Z4823 u12 12),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1949,Z5755,Z1949,Z1949⟩,⟨Z2667,Z6677,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z370 71),(R Z3993 u12 12),Z7612,(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z4976,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2075 100),(R Z5850 u60 60),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2885,Z6813,Z2885,Z2885⟩⟩,⟨⟨(R Z595 u92 92),(R Z4295 u26 26),Z7838,(R Z595 u92 92)⟩,⟨(R Z1498 u94 94),(R Z5285 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u100 Z2276 100),Z6104,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 Z3193 62),Z6967,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z4640 u109 109),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R Z1787 u36 36),(R (R (R Z5413 u26 26) u60 60) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2484,Z6400,Z2484,Z2484⟩,⟨Z3447,Z7239,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7281,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4696 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1855 100),(R Z5561 u109 109),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2547 121),Z6464,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z291,Z3789,Z7492,Z291⟩,⟨Z1051,(R Z4873 u12 12),Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R Z5779 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2738,Z6732,Z2738,Z2738⟩⟩,⟨⟨(R Z462 u12 12),(R Z4031 u12 12),Z7659,(R Z462 u12 12)⟩,⟨Z1224,(R (R Z5032 u109 109) u117 117),Z1224,Z1224⟩,⟨Z2161,Z5934,Z2161,Z2161⟩,⟨Z2930,Z6857,Z2930,Z2930⟩⟩,⟨⟨Z653,(R Z4406 u117 117),Z653,Z653⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5335 u26 26),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R Z2320 u61 61),Z6208,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7038,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7320,(R u1 Z41 1)⟩,⟨Z910,(R Z4748 u12 12),Z910,Z910⟩,⟨Z1871,Z5708,Z1871,Z1871⟩,⟨Z2610,Z6528,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z321 71),Z3835,Z7552,(R u71 Z321 71)⟩,⟨Z1093,(R (R Z4894 u12 12) u117 117),Z1093,Z1093⟩,⟨(R u71 Z2019 71),(R Z5805 u60 60),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2792 62),Z6760,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z486,(R Z4116 u60 60),Z7719,Z486⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5200 u26 26) u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2220,Z6006,Z2220,Z2220⟩,⟨(R u121 Z2958 121),Z6884,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z682,Z4562,Z682,Z682⟩,⟨(R u65 Z1704 65),(R Z5379 u26 26),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),Z6264,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,Z7379,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z4794 u12 12) u26 26),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5738,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2645,Z6641,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z342 7),Z3882,Z7586,(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R (R Z4944 u26 26) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2058,(R (R Z5832 u109 109) u117 117),Z2058,Z2058⟩,⟨Z2838,Z6793,Z2838,Z2838⟩⟩,⟨⟨Z573,(R Z4271 u26 26),Z7822,Z573⟩,⟨Z1464,Z5265,Z1464,Z1464⟩,⟨Z2243,Z6052,Z2243,Z2243⟩,⟨(R u121 Z3058 121),Z6924,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4608 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),(R Z5398 u26 26),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6337,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3413,Z7209,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,Z7421,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z986 20),(R Z4852 u12 12),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1954,(R Z5759 u60 60),Z1954,Z1954⟩,⟨(R (R Z2687 u36 36) u60 60),Z6688,(R (R Z2687 u36 36) u60 60),(R (R Z2687 u36 36) u60 60)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4006 u12 12),Z7619,(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5857 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2902 u64 64),Z6817,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z599,(R Z4303 u26 26),Z7843,Z599⟩,⟨(R u62 Z1520 62),(R Z5294 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2280,Z6124,Z2280,Z2280⟩,⟨(R u126 Z3198 126),Z6976,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u96 Z796 96),Z4652,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1793 100),Z5536,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2501,Z6416,Z2501,Z2501⟩,⟨Z3470,Z7247,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7263,(R u1 Z6 1)⟩,⟨(R u96 Z801 96),Z4662,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1805,Z5544,Z1805,Z1805⟩,⟨Z2506,Z6432,Z2506,Z2506⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,Z7455,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z993 20),(R (R Z4860 u12 12) u109 109),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1963,(R Z5765 u109 109),Z1963,Z1963⟩,⟨(R u100 Z2698 100),Z6712,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4014 u12 12),Z7624,(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5014,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z5866 u60 60),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2916,Z6826,Z2916,Z2916⟩⟩,⟨⟨Z615,(R (R Z4308 u26 26) u60 60),Z7850,Z615⟩,⟨(R u63 (R u27 Z1572 27) 63),Z5304,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u100 Z2285 100),Z6157,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3205 126),Z7003,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7289,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4704 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1860 100),Z5567,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2581,Z6480,Z2581,Z2581⟩⟩,⟨⟨Z297,Z3806,Z7499,Z297⟩,⟨(R Z1075 u117 117),(R (R (R Z4879 u12 12) u109 109) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5786 u60 60),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2745 u61 61),Z6744,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z473,(R (R Z4042 u12 12) u60 60),Z7675,Z473⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5042,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2185,Z5968,Z2185,Z2185⟩,⟨(R u57 Z2947 57),Z6868,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,(R Z4416 u60 60),Z660,Z660⟩,⟨(R u1 Z1674 1),(R (R Z5365 u26 26) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2356 62),Z6225,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3318,Z7062,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,Z7329,(R u65 Z62 65)⟩,⟨Z915,(R Z4777 u12 12),Z915,Z915⟩,⟨Z1888,(R Z5713 u117 117),Z1888,Z1888⟩,⟨Z2620,Z6580,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z3866,Z7567,(R u71 Z329 71)⟩,⟨Z1102,(R (R Z4901 u12 12) u60 60),Z1102,Z1102⟩,⟨Z2030,(R (R Z5812 u60 60) u117 117),Z2030,Z2030⟩,⟨(R u126 Z2816 126),Z6770,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z491,Z4228,Z7728,Z491⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5205 u26 26),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2228,Z6021,Z2228,Z2228⟩,⟨(R u121 Z2963 121),Z6901,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z691,(R Z4583 u60 60),Z691,Z691⟩,⟨Z1729,(R Z5385 u26 26),Z1729,Z1729⟩,⟨Z2402,Z6284,Z2402,Z2402⟩,⟨Z3375,Z7172,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3725,Z7389,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z4816 u12 12),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1928,Z5744,Z1928,Z1928⟩,⟨Z2660,Z6656,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z363 71),(R Z3895 u12 12),Z7602,(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z4949 u26 26),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2068 100),Z5840,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6805,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z581,(R (R Z4282 u26 26) u109 109),Z7829,Z581⟩,⟨(R Z1473 u61 61),Z5271,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2269,Z6076,Z2269,Z2269⟩,⟨(R Z3119 u92 92),Z6938,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4616 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),(R (R Z5404 u26 26) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2463,Z6357,Z2463,Z2463⟩,⟨Z3425,Z7223,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,Z7271,(R u1 Z17 1)⟩,⟨(R Z806 u79 79),(R Z4668 u60 60),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u100 Z1848 100),(R Z5549 u60 60),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2516 57),Z6441,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z268,Z3778,Z7472,Z268⟩,⟨Z1032,(R (R Z4864 u12 12) u117 117),Z1032,Z1032⟩,⟨Z1971,(R Z5770 u117 117),Z1971,Z1971⟩,⟨(R u100 Z2706 100),Z6716,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4019 u12 12) u109 109),Z7628,(R u65 Z427 65)⟩,⟨(R u20 Z1195 20),(R Z5021 u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2123 121),Z5890,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2923,Z6835,Z2923,Z2923⟩⟩,⟨⟨Z625,(R Z4390 u109 109),Z625,Z625⟩,⟨(R u96 Z1641 96),(R Z5310 u60 60),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2291,Z6180,Z2291,Z2291⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7016,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,Z7293,(R u65 Z33 65)⟩,⟨(R u20 Z877 20),(R (R Z4716 u60 60) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1864 100),(R Z5575 u60 60),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2586,Z6500,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z306 7),Z3826,Z7516,(R u7 Z306 7)⟩,⟨Z1079,(R Z4884 u12 12),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5794 u60 60) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),Z6751,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z479,(R Z4060 u26 26),Z7699,Z479⟩,⟨(R u121 Z1279 121),(R Z5049 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u121 Z2951 121),Z6873,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z667,Z4536,Z667,Z667⟩,⟨(R u65 Z1692 65),(R (R Z5369 u26 26) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2364 62),Z6236,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3323,Z7076,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,Z7340,(R u65 Z66 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R Z4785 u12 12) u26 26),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1897,(R Z5723 u60 60),Z1897,Z1897⟩,⟨(R Z2634 u59 59),Z6596,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u7 Z335 7),Z3875,Z7576,(R u7 Z335 7)⟩,⟨Z1109,Z4930,Z1109,Z1109⟩,⟨Z2045,(R Z5820 u109 109),Z2045,Z2045⟩,⟨Z2826,Z6776,Z2826,Z2826⟩⟩,⟨⟨(R u27 Z512 27),Z4244,Z7782,(R u27 Z512 27)⟩,⟨(R u27 Z1358 27),Z5228,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6912,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z701 u94 94),Z4594,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1735 u36 36),(R (R Z5390 u26 26) u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2409 63),Z6304,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3382,Z7184,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3733,Z7398,(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z4820 u12 12),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1939,(R Z5750 u60 60),Z1939,Z1939⟩,⟨Z2664,Z6666,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z3985 u12 12) u26 26),Z7607,(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z4972,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,(R Z5845 u60 60),Z2072,Z2072⟩,⟨(R (R Z2877 u117 117) u127 127),Z6810,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z590,(R Z4290 u26 26),Z7834,Z590⟩,⟨(R Z1495 u94 94),Z5279,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2273 100),Z6092,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6957,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z773,(R Z4631 u109 109),Z773,Z773⟩,⟨Z1758,(R Z5409 u26 26),Z1758,Z1758⟩,⟨(R Z2478 u64 64),Z6380,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3443,Z7229,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,Z7277,(R u65 Z21 65)⟩,⟨(R u1 Z828 1),(R Z4687 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1852 100),Z5554,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2535 121),Z6448,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,Z3784,Z7477,Z287⟩,⟨Z1047,(R Z4869 u12 12),Z1047,Z1047⟩,⟨Z1975,(R Z5775 u117 117),Z1975,Z1975⟩,⟨Z2729,Z6728,Z2729,Z2729⟩⟩,⟨⟨Z436,(R Z4026 u12 12),Z7637,Z436⟩,⟨(R u96 Z1217 96),(R Z5027 u60 60),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2151,Z5918,Z2151,Z2151⟩,⟨Z2927,Z6850,Z2927,Z2927⟩⟩,⟨⟨(R Z650 u109 109),Z4403,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5332 u26 26) u109 109),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2316 u61 61),Z6192,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 (R (R Z3237 u59 59) u61 61) 63),Z7028,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7301,(R u1 Z38 1)⟩,⟨Z907,(R (R Z4735 u12 12) u26 26),Z907,Z907⟩,⟨(R u100 Z1868 100),(R Z5581 u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2605,Z6516,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z317 7),Z3830,Z7533,(R u7 Z317 7)⟩,⟨Z1086,(R Z4889 u12 12),Z1086,Z1086⟩,⟨(R u71 Z2013 71),Z5802,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2787 62),Z6757,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z483,(R Z4108 u117 117),Z7715,Z483⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5197 u26 26),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2207,Z6000,Z2207,Z2207⟩,⟨(R u121 Z2955 121),Z6881,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z678,(R Z4547 u60 60),Z678,Z678⟩,⟨(R u65 Z1700 65),(R Z5376 u26 26),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2386 126),Z6248,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z7101,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z7367,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4791 u12 12) u26 26) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u117 117),(R (R Z5730 u60 60) u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2642,Z6628,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z339 7),Z3879,Z7583,(R u7 Z339 7)⟩,⟨Z1121,(R Z4941 u26 26),Z1121,Z1121⟩,⟨(R Z2055 u36 36),(R (R Z5828 u109 109) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2833 63),Z6787,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4258 u26 26),Z7805,(R Z541 u79 79)⟩,⟨Z1453,Z5261,Z1453,Z1453⟩,⟨Z2240,Z6045,Z2240,Z2240⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6919,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4603,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R (R Z5394 u26 26) u109 109),Z1743,Z1743⟩,⟨(R (R Z2449 u79 79) u109 109),Z6326,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3388,Z7200,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z194,Z3739,Z7412,Z194⟩,⟨(R u20 Z983 20),(R (R Z4824 u12 12) u60 60),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1950,Z5756,Z1950,Z1950⟩,⟨(R u20 Z2670 20),Z6680,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z387,(R Z3994 u12 12),Z7615,Z387⟩,⟨(R u7 Z1149 7),(R Z4977 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R Z5853 u117 117),Z2076,Z2076⟩,⟨Z2888,Z6814,Z2888,Z2888⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4298 u26 26) u117 117),Z7840,(R Z596 u92 92)⟩,⟨Z1499,(R Z5287 u109 109),Z1499,Z1499⟩,⟨(R u100 Z2277 100),Z6108,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6968,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4642 u60 60) u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1788 u36 36),(R (R Z5415 u26 26) u60 60),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2485,Z6404,Z2485,Z2485⟩,⟨Z3456,Z7242,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,Z7284,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4699,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1856 100),(R (R Z5562 u109 109) u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2548 121),Z6468,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,Z3794,Z7495,Z293⟩,⟨Z1054,(R (R Z4874 u12 12) u60 60),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z5780,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2740 u61 61),Z6733,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z467,(R Z4032 u12 12),Z7661,Z467⟩,⟨(R u96 Z1228 96),(R (R Z5034 u60 60) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2162,Z5942,Z2162,Z2162⟩,⟨(R u57 Z2935 57),Z6863,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z654,(R Z4408 u117 117),Z654,Z654⟩,⟨Z1659,(R (R Z5336 u26 26) u117 117),Z1659,Z1659⟩,⟨(R Z2321 u61 61),Z6210,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3304 126),Z7047,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,Z7321,(R u1 Z42 1)⟩,⟨(R Z911 u84 84),(R (R Z4749 u12 12) u60 60),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1873,(R Z5709 u109 109),Z1873,Z1873⟩,⟨Z2611,Z6529,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),Z3837,Z7554,(R u71 Z322 71)⟩,⟨Z1098,(R Z4895 u12 12),Z1098,Z1098⟩,⟨(R u71 Z2021 71),(R Z5807 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2809 126),Z6761,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z487,(R Z4191 u26 26),Z7721,Z487⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5201 u26 26),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨Z2222,Z6008,Z2222,Z2222⟩,⟨(R u121 Z2959 121),Z6887,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z683,Z4570,Z683,Z683⟩,⟨Z1706,(R (R Z5380 u26 26) u60 60),Z1706,Z1706⟩,⟨(R u126 Z2393 126),Z6268,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z7126,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,Z7383,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R (R (R Z4795 u12 12) u26 26) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1924,(R Z5739 u117 117),Z1924,Z1924⟩,⟨Z2646,Z6644,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z343 7),Z3883,Z7587,(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R Z4945 u26 26),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2059,(R (R (R Z5833 u60 60) u109 109) u117 117),Z2059,Z2059⟩,⟨(R u63 Z2839 63),Z6795,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z574,(R Z4274 u26 26),Z7823,Z574⟩,⟨(R Z1469 u61 61),(R Z5266 u60 60),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6056,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6926,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4610,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),(R (R Z5399 u26 26) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6340,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3415,Z7213,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,Z7422,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z4853 u12 12),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1955,(R Z5761 u109 109),Z1955,Z1955⟩,⟨Z2693,Z6700,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z402 1),(R Z4008 u12 12),Z7620,(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),Z5007,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R (R Z5858 u60 60) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2904 u64 64),Z6818,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z602,(R Z4304 u26 26),Z7846,Z602⟩,⟨Z1553,(R Z5296 u60 60),Z1553,Z1553⟩,⟨Z2281,Z6128,Z2281,Z2281⟩,⟨(R u126 Z3200 126),Z6979,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z797,Z4654,Z797,Z797⟩,⟨(R u100 Z1794 100),Z5537,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2502,Z6420,Z2502,Z2502⟩,⟨Z3471,Z7259,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,Z7264,(R u1 Z7 1)⟩,⟨Z802,Z4664,Z802,Z802⟩,⟨Z1817,Z5545,Z1817,Z1817⟩,⟨Z2507,Z6436,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3763,Z7459,Z247⟩,⟨Z1023,(R Z4861 u12 12),Z1023,Z1023⟩,⟨Z1965,(R (R Z5766 u60 60) u109 109),Z1965,Z1965⟩,⟨(R u100 Z2700 100),Z6713,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4015 u12 12),Z7625,(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5015,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R (R Z5869 u60 60) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2917,Z6827,Z2917,Z2917⟩⟩,⟨⟨Z620,Z4380,Z7851,Z620⟩,⟨(R u96 Z1581 96),(R Z5305 u60 60),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u100 Z2286 100),Z6168,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3207 126),Z7007,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7290,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4712 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1861 100),Z5569,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2582,Z6484,Z2582,Z2582⟩⟩,⟨⟨Z298,Z3808,Z7500,Z298⟩,⟨Z1076,(R (R Z4880 u12 12) u109 109),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5790 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,Z6746,Z2772,Z2772⟩⟩,⟨⟨Z476,(R (R Z4043 u12 12) u60 60),Z7676,Z476⟩,⟨(R u121 Z1268 121),(R Z5045 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,Z5972,Z2186,Z2186⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6869,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z661,(R Z4524 u109 109),Z661,Z661⟩,⟨(R u1 Z1677 1),(R Z5366 u26 26),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2358 62),Z6226,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3319,Z7068,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z7330,(R u65 Z63 65)⟩,⟨(R Z916 u84 84),(R Z4778 u12 12),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1893,(R Z5715 u60 60),Z1893,Z1893⟩,⟨Z2623,Z6584,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3868,Z7569,(R u71 Z332 71)⟩,⟨Z1103,(R Z4921 u26 26),Z1103,Z1103⟩,⟨Z2032,(R Z5814 u60 60),Z2032,Z2032⟩,⟨(R u126 Z2818 126),Z6772,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z492,Z4235,Z7730,Z492⟩,⟨(R u27 Z1352 27),(R (R Z5206 u26 26) u60 60),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2233,Z6022,Z2233,Z2233⟩,⟨(R u121 Z2964 121),Z6904,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z693,(R Z4584 u60 60),Z693,Z693⟩,⟨Z1731,(R (R Z5386 u26 26) u117 117),Z1731,Z1731⟩,⟨Z2403,Z6288,Z2403,Z2403⟩,⟨Z3376,Z7179,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3727,Z7392,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z976 20),(R Z4817 u12 12),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,(R Z5745 u60 60),Z1931,Z1931⟩,⟨Z2661,Z6661,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z364 71),Z3955,Z7603,(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),(R (R Z4950 u26 26) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),(R Z5841 u60 60),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2874 u117 117),Z6806,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z583,(R (R Z4283 u26 26) u109 109),Z7830,Z583⟩,⟨Z1484,Z5272,Z1484,Z1484⟩,⟨(R u100 Z2270 100),Z6080,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3120 u92 92),Z6940,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4624 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R Z5405 u26 26),Z1755,Z1755⟩,⟨Z2472,Z6360,Z2472,Z2472⟩,⟨Z3427,Z7224,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z7272,(R u1 Z18 1)⟩,⟨Z811,Z4675,Z811,Z811⟩,⟨(R u100 Z1849 100),(R Z5551 u109 109),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2518 57),Z6442,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z3780,Z7474,Z269⟩,⟨Z1038,(R Z4865 u12 12),Z1038,Z1038⟩,⟨Z1972,Z5771,Z1972,Z1972⟩,⟨(R u100 Z2709 100),Z6718,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4022 u12 12),Z7630,(R u65 Z428 65)⟩,⟨(R Z1206 u32 32),Z5023,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),Z5898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2924,Z6836,Z2924,Z2924⟩⟩,⟨⟨Z631,(R Z4392 u109 109),Z631,Z631⟩,⟨(R u96 Z1642 96),(R Z5329 u26 26),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2304,Z6182,Z2304,Z2304⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7022,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7294,(R u65 Z34 65)⟩,⟨Z895,(R Z4722 u60 60),Z895,Z895⟩,⟨(R u100 Z1865 100),(R Z5577 u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2590,Z6504,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z308 7),Z3827,Z7519,(R u7 Z308 7)⟩,⟨Z1081,(R (R Z4885 u12 12) u117 117),Z1081,Z1081⟩,⟨(R u71 Z2007 71),Z5796,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2781 62),Z6753,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z480,Z4068,Z7703,Z480⟩,⟨(R u121 Z1280 121),(R (R Z5052 u60 60) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z5984,Z2194,Z2194⟩,⟨(R u121 Z2952 121),Z6875,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z674,(R Z4540 u117 117),Z674,Z674⟩,⟨(R u65 Z1694 65),(R (R Z5371 u26 26) u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2365 62),Z6240,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,Z7347,(R u65 Z67 65)⟩,⟨(R u27 Z935 27),(R (R Z4788 u12 12) u26 26),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1898,(R Z5725 u109 109),Z1898,Z1898⟩,⟨(R Z2635 u59 59),Z6600,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u7 Z336 7),Z3876,Z7579,(R u7 Z336 7)⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R Z2052 u36 36),(R (R Z5821 u60 60) u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z2827 63),Z6777,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4246 u60 60),Z7785,(R Z515 u12 12)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5230,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2237,Z6036,Z2237,Z2237⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6914,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4595,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1739 100),(R (R Z5391 u26 26) u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u63 Z2413 63),Z6308,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3384,Z7185,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3735,Z7405,(R u100 Z182 100)⟩,⟨(R u20 Z980 20),(R Z4821 u12 12),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1945,(R Z5753 u109 109),Z1945,Z1945⟩,⟨Z2665,Z6668,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3986 u12 12) u26 26),Z7609,(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z4974,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2073 100),(R Z5847 u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2878,Z6811,Z2878,Z2878⟩⟩,⟨⟨(R Z593 u92 92),(R Z4291 u26 26),Z7835,(R Z593 u92 92)⟩,⟨(R Z1496 u94 94),Z5280,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2274,Z6093,Z2274,Z2274⟩,⟨(R u62 Z3190 62),Z6960,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4632 u109 109),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1763,(R (R Z5410 u26 26) u60 60),Z1763,Z1763⟩,⟨(R Z2479 u64 64),Z6384,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3445,Z7232,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,Z7278,(R u65 Z22 65)⟩,⟨(R u1 Z830 1),(R Z4688 u60 60),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1853 100),Z5556,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2541 121),Z6452,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z288,Z3786,Z7488,Z288⟩,⟨Z1048,(R Z4870 u12 12),Z1048,Z1048⟩,⟨Z1976,Z5776,Z1976,Z1976⟩,⟨Z2732,Z6729,Z2732,Z2732⟩⟩,⟨⟨Z440,(R Z4028 u12 12),Z7641,Z440⟩,⟨(R u96 Z1222 96),(R Z5029 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2157,Z5926,Z2157,Z2157⟩,⟨Z2928,Z6854,Z2928,Z2928⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4404,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5333 u26 26),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R Z2318 u61 61),Z6198,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3301 126),Z7036,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,Z7314,(R u1 Z39 1)⟩,⟨Z908,(R Z4742 u12 12),Z908,Z908⟩,⟨(R u100 Z1869 100),(R (R Z5582 u60 60) u117 117),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2607,Z6521,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z318 71),Z3831,Z7537,(R u71 Z318 71)⟩,⟨Z1087,(R Z4891 u12 12),Z1087,Z1087⟩,⟨(R u71 Z2016 71),(R Z5803 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2789 62),Z6758,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z484,(R Z4114 u60 60),Z7717,Z484⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5198 u26 26),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2210 u59 59),Z6004,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u121 Z2956 121),Z6882,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z679,(R Z4548 u60 60),Z679,Z679⟩,⟨(R u65 Z1701 65),(R Z5377 u26 26),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2388 126),Z6252,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z7105,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7371,(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4792 u12 12) u26 26),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5734 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2643,Z6632,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z340 7),Z3880,Z7584,(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R Z4942 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2056 u36 36),(R Z5829 u109 109),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 Z2834 63),Z6789,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4260 u26 26),Z7819,(R (R Z544 u79 79) u91 91)⟩,⟨Z1455,Z5262,Z1455,Z1455⟩,⟨Z2241,Z6048,Z2241,Z2241⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4604,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R (R (R Z5395 u26 26) u60 60) u109 109),Z1744,Z1744⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6328,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3390,Z7202,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,Z7417,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z4849 u12 12),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1951,(R Z5757 u117 117),Z1951,Z1951⟩,⟨(R u20 Z2673 20),Z6684,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3995 u12 12),Z7617,(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5004 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,Z5854,Z2080,Z2080⟩,⟨(R Z2899 u64 64),Z6815,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4299 u26 26) u117 117),Z7841,(R Z597 u92 92)⟩,⟨(R u62 Z1509 62),(R (R Z5288 u109 109) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2278,Z6112,Z2278,Z2278⟩,⟨(R u126 Z3195 126),Z6969,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4643 u60 60) u109 109),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1790 u36 36),(R Z5534 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2487,Z6408,Z2487,Z2487⟩,⟨Z3458,Z7245,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,Z7286,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4700,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1857 100),(R Z5563 u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2556 u117 117),Z6470,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z294,Z3801,Z7496,Z294⟩,⟨(R Z1072 u117 117),(R (R Z4876 u12 12) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5781 u60 60),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2741 u61 61),Z6735,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z469,(R (R Z4036 u12 12) u117 117),Z7667,Z469⟩,⟨(R Z1231 u84 84),Z5036,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2177,Z5950,Z2177,Z2177⟩,⟨(R u57 Z2936 57),Z6864,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z655,Z4412,Z655,Z655⟩,⟨(R u1 Z1663 1),(R Z5337 u26 26),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2348,Z6212,Z2348,Z2348⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7054,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7323,(R u1 Z43 1)⟩,⟨(R Z912 u84 84),(R (R Z4768 u12 12) u26 26),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1876,Z5710,Z1876,Z1876⟩,⟨Z2612,Z6532,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z325 71),Z3839,Z7555,(R u71 Z325 71)⟩,⟨Z1099,(R (R Z4896 u12 12) u60 60),Z1099,Z1099⟩,⟨(R u71 Z2022 71),Z5808,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2812 126),Z6762,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z488,Z4200,Z7724,Z488⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5202 u26 26),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2224,Z6012,Z2224,Z2224⟩,⟨(R u121 Z2960 121),Z6888,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z685,Z4571,Z685,Z685⟩,⟨Z1712,(R (R Z5382 u26 26) u109 109),Z1712,Z1712⟩,⟨(R u126 Z2394 126),Z6270,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,Z7384,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z4796 u12 12) u26 26),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1925,Z5740,Z1925,Z1925⟩,⟨Z2649,Z6648,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z344 7),Z3884,Z7598,(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R Z4946 u26 26),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2061 100),(R (R Z5835 u60 60) u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2857,Z6800,Z2857,Z2857⟩⟩,⟨⟨Z576,(R Z4275 u26 26),Z7824,Z576⟩,⟨(R Z1470 u61 61),Z5268,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6057,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3105,Z6932,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z719 7),Z4612,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1751 100),(R Z5400 u26 26),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2454,Z6348,Z2454,Z2454⟩,⟨Z3417,Z7216,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,Z7428,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z4854 u12 12),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1957,(R Z5762 u109 109),Z1957,Z1957⟩,⟨Z2694,Z6704,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z404 1),(R Z4010 u12 12),Z7621,(R u1 Z404 1)⟩,⟨(R u71 Z1167 71),(R Z5010 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R Z5860 u60 60),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2910,Z6820,Z2910,Z2910⟩⟩,⟨⟨Z603,(R (R Z4305 u26 26) u60 60),Z7847,Z603⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5299 u117 117),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u100 Z2282 100),Z6136,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3201 126),Z6980,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u96 Z798 96),Z4655,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1796 100),(R Z5538 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2503,Z6424,Z2503,Z2503⟩,⟨Z3472,Z7260,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3521,Z7266,(R u1 Z15 1)⟩,⟨(R u96 Z803 96),(R Z4666 u60 60),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1845 100),Z5546,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2509 57),Z6438,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z266,Z3775,Z7462,Z266⟩,⟨Z1027,(R Z4862 u12 12),Z1027,Z1027⟩,⟨Z1966,Z5768,Z1966,Z1966⟩,⟨Z2703,Z6714,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z422 65),(R Z4016 u12 12),Z7626,(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5016,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z5874,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2920,Z6831,Z2920,Z2920⟩⟩,⟨⟨Z621,Z4384,Z7852,Z621⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5307 u117 117),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2287,Z6172,Z2287,Z2287⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7010,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7291,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z4714 u60 60) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1862 100),(R Z5570 u60 60),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2584,Z6488,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z304 7),Z3809,Z7506,(R u7 Z304 7)⟩,⟨Z1077,(R (R (R Z4881 u12 12) u60 60) u109 109),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5791 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2774 62),Z6748,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z477,(R (R Z4044 u12 12) u60 60),Z7677,Z477⟩,⟨(R u121 Z1270 121),(R Z5047 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z5976,Z2187,Z2187⟩,⟨(R u121 Z2949 121),Z6871,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z663,Z4532,Z663,Z663⟩,⟨(R u1 Z1678 1),(R Z5367 u26 26),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2360 62),Z6228,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,Z7069,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z7334,(R u65 Z64 65)⟩,⟨Z917,(R Z4781 u12 12),Z917,Z917⟩,⟨Z1894,(R Z5717 u109 109),Z1894,Z1894⟩,⟨Z2629,Z6588,Z2629,Z2629⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3873,Z7572,(R (R u71 Z333 71) u79 79)⟩,⟨Z1105,Z4927,Z1105,Z1105⟩,⟨Z2038,(R Z5817 u109 109),Z2038,Z2038⟩,⟨(R Z2821 u117 117),Z6773,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z493,Z4236,Z7732,Z493⟩,⟨(R u27 Z1353 27),Z5225,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2234,Z6024,Z2234,Z2234⟩,⟨Z2965,Z6909,Z2965,Z2965⟩⟩,⟨⟨Z696,(R Z4590 u109 109),Z696,Z696⟩,⟨Z1732,(R Z5387 u26 26),Z1732,Z1732⟩,⟨(R u63 Z2404 63),Z6292,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3378,Z7182,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,Z7393,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z977 20),(R (R Z4818 u12 12) u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1935,(R Z5747 u117 117),Z1935,Z1935⟩,⟨Z2662,Z6662,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z365 71),(R Z3982 u12 12),Z7604,(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z4969,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,(R Z5843 u117 117),Z2070,Z2070⟩,⟨(R (R Z2875 u117 117) u127 127),Z6807,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z585,(R Z4286 u26 26),Z7831,Z585⟩,⟨Z1485,(R Z5273 u117 117),Z1485,Z1485⟩,⟨Z2271,Z6084,Z2271,Z2271⟩,⟨(R Z3121 u92 92),Z6946,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z758,(R Z4628 u109 109),Z758,Z758⟩,⟨Z1756,(R (R Z5406 u26 26) u60 60),Z1756,Z1756⟩,⟨(R Z2475 u64 64),Z6368,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3430,Z7225,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7274,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4680 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1850 100),Z5552,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2521 57),Z6444,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z270,Z3782,Z7475,Z270⟩,⟨Z1044,(R (R Z4866 u12 12) u60 60),Z1044,Z1044⟩,⟨Z1973,(R Z5772 u60 60),Z1973,Z1973⟩,⟨(R Z2714 u84 84),Z6725,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4023 u12 12),Z7631,(R u65 Z430 65)⟩,⟨(R u96 Z1210 96),Z5024,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2131 u109 109),Z5902,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2925,Z6837,Z2925,Z2925⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4396,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u96 Z1652 96),(R Z5330 u26 26),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2310,Z6184,Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7024,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7298,(R u1 Z36 1)⟩,⟨Z897,(R Z4723 u60 60),Z897,Z897⟩,⟨(R u100 Z1866 100),Z5578,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2599,Z6508,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z315 7),Z3828,Z7520,(R u7 Z315 7)⟩,⟨Z1082,(R Z4886 u12 12),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z5799,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2783 62),Z6755,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z481,Z4088,Z7712,Z481⟩,⟨(R Z1282 u91 91),(R Z5054 u60 60),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2196,Z5988,Z2196,Z2196⟩,⟨(R u121 Z2953 121),Z6876,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z676,Z4544,Z676,Z676⟩,⟨(R u65 Z1695 65),(R (R Z5374 u26 26) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2367 62),Z6244,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3328,Z7093,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,Z7351,(R u65 Z68 65)⟩,⟨Z956,(R (R Z4789 u12 12) u26 26),Z956,Z956⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5726 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R Z2637 u59 59),Z6604,(R Z2637 u59 59),(R Z2637 u59 59)⟩⟩,⟨⟨(R u7 Z337 7),Z3877,Z7580,(R u7 Z337 7)⟩,⟨Z1115,(R Z4935 u60 60),Z1115,Z1115⟩,⟨(R Z2053 u36 36),(R Z5823 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2830 63),Z6779,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z523,(R Z4247 u60 60),Z7791,Z523⟩,⟨Z1447,(R Z5233 u60 60),Z1447,Z1447⟩,⟨Z2238,Z6040,Z2238,Z2238⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6915,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4596,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1740 100),(R (R Z5392 u26 26) u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2423,Z6316,Z2423,Z2423⟩,⟨Z3385,Z7187,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3737,Z7408,(R u100 Z185 100)⟩,⟨(R u28 (R u20 Z981 20) 28),(R (R Z4822 u12 12) u117 117),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1948,Z5754,Z1948,Z1948⟩,⟨Z2666,Z6672,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z3987 u12 12) u26 26),Z7610,(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R Z4975 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),(R (R Z5848 u60 60) u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2884,Z6812,Z2884,Z2884⟩⟩,⟨⟨Z594,(R Z4294 u26 26),Z7837,Z594⟩,⟨(R Z1497 u94 94),(R Z5283 u60 60),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2275,Z6100,Z2275,Z2275⟩,⟨(R u62 Z3192 62),Z6965,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4636 u109 109) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R (R Z5412 u26 26) u117 117),Z1765,Z1765⟩,⟨Z2482,Z6392,Z2482,Z2482⟩,⟨Z3446,Z7233,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7280,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4695 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1854 100),(R Z5559 u109 109),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2542 121),Z6460,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,Z3787,Z7490,Z289⟩,⟨Z1049,(R Z4871 u12 12),Z1049,Z1049⟩,⟨Z1977,(R Z5777 u60 60),Z1977,Z1977⟩,⟨Z2735,Z6731,Z2735,Z2735⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4030 u12 12),Z7654,(R (R Z461 u12 12) u26 26)⟩,⟨(R u96 Z1223 96),(R Z5030 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2159,Z5930,Z2159,Z2159⟩,⟨Z2929,Z6855,Z2929,Z2929⟩⟩,⟨⟨Z652,(R Z4405 u117 117),Z652,Z652⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5334 u26 26),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2319 u61 61),Z6200,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3302 126),Z7037,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7318,(R u1 Z40 1)⟩,⟨Z909,(R Z4744 u12 12),Z909,Z909⟩,⟨(R u100 Z1870 100),(R Z5584 u60 60),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2608,Z6524,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z319 71),Z3833,Z7543,(R u71 Z319 71)⟩,⟨Z1088,(R (R Z4892 u12 12) u60 60),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z5804,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2790 62),Z6759,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z485,(R Z4115 u60 60),Z7718,Z485⟩,⟨(R Z1339 u94 94),(R Z5199 u26 26),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2212 u59 59),Z6005,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u121 Z2957 121),Z6883,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z680,(R Z4558 u109 109),Z680,Z680⟩,⟨(R u65 Z1703 65),(R (R Z5378 u26 26) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2390 126),Z6260,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7377,Z88⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4793 u12 12) u26 26),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5736 u60 60),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2644,Z6636,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z341 7),Z3881,Z7585,(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R Z4943 u26 26),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2057 100),(R (R Z5830 u60 60) u109 109),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z2836 63),Z6791,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4270 u26 26),Z7821,(R (R Z545 u79 79) u91 91)⟩,⟨Z1461,(R Z5264 u117 117),Z1461,Z1461⟩,⟨Z2242,Z6049,Z2242,Z2242⟩,⟨(R u121 Z3047 121),Z6923,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4606 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z5397 u26 26),Z1746,Z1746⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6332,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3412,Z7206,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3752,Z7420,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z4851 u12 12) u109 109),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1952,Z5758,Z1952,Z1952⟩,⟨(R u20 Z2679 20),Z6685,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3996 u12 12),Z7618,(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5005,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5855 u60 60),Z2083,Z2083⟩,⟨(R Z2900 u64 64),Z6816,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4300 u26 26) u117 117),Z7842,(R Z598 u92 92)⟩,⟨(R u62 Z1510 62),(R (R Z5290 u60 60) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2279 100),Z6120,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3197 126),Z6970,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z4644 u60 60) u109 109),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1791,Z5535,Z1791,Z1791⟩,⟨Z2489,Z6414,Z2489,Z2489⟩,⟨Z3469,Z7246,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,Z7287,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4702 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1858 100),(R (R Z5564 u60 60) u109 109),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2560,Z6472,Z2560,Z2560⟩⟩,⟨⟨Z295,Z3803,Z7497,Z295⟩,⟨(R Z1073 u117 117),(R (R Z4877 u12 12) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5783 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2743 u61 61),Z6741,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z470,(R Z4038 u12 12),Z7673,Z470⟩,⟨Z1235,Z5037,Z1235,Z1235⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨(R u57 Z2945 57),Z6866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,(R Z4414 u60 60),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5338 u26 26) u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2351 62),Z6216,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7055,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z7326,(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R Z4774 u12 12),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,Z5711,Z1879,Z1879⟩,⟨Z2613,Z6572,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),Z3854,Z7561,(R u71 Z326 71)⟩,⟨Z1100,(R (R Z4898 u12 12) u117 117),Z1100,Z1100⟩,⟨(R u71 Z2023 71),(R Z5809 u60 60),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2813 126),Z6763,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z489,Z4212,Z7725,Z489⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5203 u26 26),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2225,Z6017,Z2225,Z2225⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z687,Z4580,Z687,Z687⟩,⟨Z1718,(R Z5383 u26 26),Z1718,Z1718⟩,⟨(R Z2396 u109 109),Z6272,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3372,Z7143,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,Z7385,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z973 20),(R (R (R Z4797 u12 12) u26 26) u60 60),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1926,(R Z5741 u60 60),Z1926,Z1926⟩,⟨Z2652,Z6652,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z3885,Z7599,(R u71 Z361 71)⟩,⟨Z1129,(R Z4947 u26 26),Z1129,Z1129⟩,⟨(R u100 Z2062 100),Z5838,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2858,Z6803,Z2858,Z2858⟩⟩,⟨⟨Z577,(R Z4278 u26 26),Z7825,Z577⟩,⟨(R Z1471 u61 61),(R Z5269 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z6060,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨Z3114,Z6933,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z720 7),(R Z4614 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),(R (R Z5401 u26 26) u60 60),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2459,Z6352,Z2459,Z2459⟩,⟨Z3422,Z7218,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,Z7438,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z989 20),(R Z4856 u12 12),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1959,(R Z5763 u109 109),Z1959,Z1959⟩,⟨(R u100 Z2695 100),Z6705,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4011 u12 12),Z7622,(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),Z5012,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5863 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2911,Z6822,Z2911,Z2911⟩⟩,⟨⟨Z606,(R (R Z4306 u26 26) u60 60),Z7848,Z606⟩,⟨(R u63 Z1568 63),Z5300,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u100 Z2283 100),Z6144,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 Z3202 126),Z6986,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z799,Z4656,Z799,Z799⟩,⟨(R u100 Z1797 100),Z5542,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2504,Z6426,Z2504,Z2504⟩,⟨Z3475,Z7261,Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42121 ok42121)
