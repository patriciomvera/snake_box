import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s42302 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277119) (lf 6493929530858903093260) (lf 155653)) (node (lf 11611185315) (lf 1117010364661170262) (lf 11611185315) (lf 11611185315)) (node (lf 8412670170696942895236) (lf 7896071256936496496698) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727093284) (lf 1103496267982045206) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1207006484530044932) (lf 3162479) (lf 6272613642368306118676) (lf 1207006484530044932)) (node (lf 1351104630041640972) (lf 1117004865827602456) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 105561572900928) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 1103496269055787046) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 954848892238331932) (lf 7231871356900223533078) (lf 117108525670547)) (node (lf 12685058213) (lf 9150395803058917769260) (lf 12685058213) (lf 12685058213)) (node (lf 6107619411) (lf 1035947769519194202) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 5534653800828964536328) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397517) (lf 1035930177937129530) (lf 7453250308979743342630) (lf 88521223397517)) (node (lf 35738356244535) (lf 954862084565925940) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224362949183415074970) (lf 1130484879725854732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 7674584199774221926408) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3260747) (lf 7674584201973245181964) (lf 1204363)) (node (lf 161635054829607) (lf 1035953267681312868) (lf 161635054829607) (lf 161635054829607)) (node (lf 7047028805) (lf 918836587021303866) (lf 7047028805) (lf 7047028805)) (node (lf 7047274535) (lf 1130525562596212762) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187975) (lf 3473785) (lf 7674593213570546450452) (lf 1187975)) (node (lf 8707709974640019669132) (lf 136347495776280) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 109958679838792) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 1130531061228175402) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10256632915856673923090) (lf 981879286095626284) (lf 8560172038198548529174) (lf 10256632915856673923090)) (node (lf 12819292327) (lf 8043645201829859950636) (lf 12819292327) (lf 12819292327)) (node (lf 186922681647124) (lf 1035953267077333092) (lf 186922681647124) (lf 186922681647124)) (node (lf 2056381) (lf 6051198663690790535176) (lf 2056381) (lf 2056381))) (node (node (lf 8117414157133615890572) (lf 1035933476740448320) (lf 7674728333653995716650) (lf 8117414157133615890572)) (node (lf 105565935583414) (lf 98963563561012) (lf 105565935583414) (lf 105565935583414)) (node (lf 52232909938767) (lf 1130514566540247052) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490073) (lf 7674611221371986198536) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 8781442889593360089100) (lf 4630683653)) (node (lf 15637733513) (lf 9329164394) (lf 15637733513) (lf 15637733513)) (node (lf 15638077641) (lf 102262098444346) (lf 15638077641) (lf 15638077641)) (node (lf 1108013067185963174) (lf 1130517866417356832) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 11879587985) (lf 102263641554968) (lf 8191237155624174780436) (lf 11879587985)) (node (lf 1369155863667154988) (lf 8043618171436002656284) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 909391) (lf 981901274516242516) (lf 909391) (lf 909391)) (node (lf 811059) (lf 1130511271360757822) (lf 811059) (lf 811059))) (node (node (lf 1261025489527668744) (lf 963869285364187188) (lf 7010555466210603302938) (lf 1261025489527668744)) (node (lf 2039989) (lf 8412697176895033917484) (lf 2039989) (lf 2039989)) (node (lf 14967038163) (lf 1130480481410842632) (lf 14967038163) (lf 14967038163)) (node (lf 1040449) (lf 6493929528659879837704) (lf 1040449) (lf 1040449))) (node (node (lf 53330676293657) (lf 1035937874518523976) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559201) (lf 8043681236124437119030) (lf 12953559201) (lf 12953559201)) (node (lf 123160269340878) (lf 1103475377126588436) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260709) (lf 7674728314962298044424) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 8191029990041315360788) (lf 40133852209157)) (node (lf 1342130966965354539) (lf 1116987273641295896) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12175328519692063694914) (lf 8265123235300205346880) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835916005) (lf 1130514568150859812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 126452897726488) (lf 6125039690877872898070) (lf 10403111059)) (node (lf 3691405347) (lf 8486484144393913319452) (lf 3691405347) (lf 3691405347)) (node (lf 12396716473473078755400) (lf 9150566962934502342742) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1859763) (lf 1130517869235929162) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 1008906381418037302) (lf 8560289137286418513952) (lf 120409073885339)) (node (lf 9224227824150620029098) (lf 819754095341912116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354475983060) (lf 1130500272620437512) (lf 136354475983060) (lf 136354475983060)) (node (lf 3350935) (lf 6125039683181291503624) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 112159246762060) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1008906379606097974) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1130488178931875862) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 6051198665889813790732) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 8559964867118130970636) (lf 548883)) (node (lf 12148121765) (lf 1035947770391609434) (lf 12148121765) (lf 12148121765)) (node (lf 6912811075) (lf 864793390553235514) (lf 6912811075) (lf 6912811075)) (node (lf 130307766132933) (lf 1130531059885998102) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112710479126669) (lf 3408241) (lf 7453205263087864905748) (lf 112710479126669)) (node (lf 103915460059301) (lf 1117009263874179096) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 918844283602698312) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574799) (lf 1130531060959739942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 810733704834072708) (lf 1116978478555529244) (lf 8781397859094644441110) (lf 810733704834072708)) (node (lf 1499191) (lf 819749697295401004) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1117012562409291866) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 6124949611188743929864) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186389) (lf 1116994971229945914) (lf 8191237165519779430438) (lf 103914386186389)) (node (lf 69823350956063) (lf 963869283820683316) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853149) (lf 1130491476795719692) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 6494001586253917896712) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3440973) (lf 6494001588452941152268) (lf 1597587)) (node (lf 15503581351) (lf 126452897759334) (lf 15503581351) (lf 15503581351)) (node (lf 7047028745) (lf 8265123232001670463546) (lf 7047028745) (lf 7047028745)) (node (lf 7449927719) (lf 1103472079396962336) (lf 7449927719) (lf 7449927719))) (node (node (lf 1695883) (lf 3219847) (lf 6494019607249497178132) (lf 1695883)) (node (lf 12819243183) (lf 136347898544152) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132620) (lf 9150539935839179931724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211025) (lf 1130507971886301232) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782145171) (lf 1035922481355735084) (lf 8560226081394077073430) (lf 118209782145171)) (node (lf 105015642841255) (lf 9150485875051465343020) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916741) (lf 1117018060370149476) (lf 14295916741) (lf 14295916741)) (node (lf 1941725) (lf 7010429355525432049672) (lf 1941725) (lf 1941725))) (node (node (lf 6375612447) (lf 1116998270033264704) (lf 7674755369545411149892) (lf 6375612447)) (node (lf 1581121) (lf 1116991672091082804) (lf 1581121) (lf 1581121)) (node (lf 69825364418591) (lf 1103509461450686476) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277083) (lf 7231916385199915925512) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 8781587004781436207116) (lf 11074084997)) (node (lf 1908901) (lf 9329164400) (lf 1908901) (lf 1908901)) (node (lf 1044949476249731208) (lf 102263038017594) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129454243941) (lf 1130534359092019232) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 109960223064088) (lf 8191291198819703324692) (lf 1204243)) (node (lf 1369155863667154988) (lf 864776897476165660) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16040730831) (lf 1026937270790029396) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 1130525565012131902) (lf 2056437) (lf 2056437))) (node (node (lf 32437539397651) (lf 1035926879402246196) (lf 7231871362397781671968) (lf 32437539397651)) (node (lf 34638576115755) (lf 9150611975841031946284) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108007568553951382) (lf 1130485978969063432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 925793) (lf 7674521149379438624776) (lf 925793) (lf 925793))) (node (node (lf 10625756967207516225560) (lf 109960223506504) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 565315) (lf 918834387998048310) (lf 565315) (lf 565315)) (node (lf 53332689952801) (lf 1103486372243030036) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 7674755336560062316552) (lf 3260711) (lf 3260711)))) (node (node (node (lf 145140366901257) (lf 3424613) (lf 6051225691885624573972) (lf 145140366901257)) (node (lf 102816082649251) (lf 1116991671687872536) (lf 102816082649251) (lf 102816082649251)) (node (lf 981897982156300482) (lf 1008911877164236864) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712016073) (lf 1130525563267301412) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161240211) (lf 136348502523928) (lf 7453205264187376533526) (lf 14161240211)) (node (lf 12282388643) (lf 1035913683316555804) (lf 12282388643) (lf 12282388643)) (node (lf 114912724066449) (lf 1026938370301657174) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007269) (lf 1130534361910591562) (lf 2007269) (lf 2007269))) (node (node (lf 981886983818403978) (lf 100064618741814) (lf 7010528450110397169700) (lf 981886983818403978)) (node (lf 9224227823600260169882) (lf 837768494254080052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1130511267736879112) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7231844327605877866504) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1035944471588290644) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 9150611981338590085174) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7010429357724455305228) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 6125012663782550487052) (lf 1138821)) (node (lf 15369281669) (lf 119855828156506) (lf 15369281669) (lf 15369281669)) (node (lf 6912925763) (lf 900822187572265018) (lf 6912925763) (lf 6912925763)) (node (lf 9003074085041039229124) (lf 1130494776270176282) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 6346382602072256233604) (lf 3424627) (lf 6272631656766815633428) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 119855223881752) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9150593976835685220424) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 1130500274902138922) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230220957683957892) (lf 810742500255236140) (lf 7010555464011580047382) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 7527109346167288709164) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 900825487650652224) (lf 8560289140584953397286) (lf 121506840682645)) (node (lf 11732417495893935570974) (lf 1008905280094470196) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832804045) (lf 1130494775330652172) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 7674593206973476683784) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3211601) (lf 6494019602851450667020) (lf 872488965)) (node (lf 1368229) (lf 1117019160485757030) (lf 1368229) (lf 1368229)) (node (lf 57729796874249) (lf 981886980865081402) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643239) (lf 1130496975696117792) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 927837190414745734) (lf 85770966892568) (lf 7674638249566820237332) (lf 927837190414745734)) (node (lf 16040452267) (lf 8043555121041219354652) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (node (lf 7584161841) (lf 1103496269726875696) (lf 7584161841) (lf 7584161841))) (node (node (lf 117659959222406) (lf 94567329153068) (lf 6272613645666841002010) (lf 117659959222406)) (node (lf 9076653868811560468630) (lf 8043699245025388494892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1117019159479058534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523735135) (lf 8191020976244990836744) (lf 8523735135) (lf 8523735135))) (node (node (lf 4228112407) (lf 918844284475113544) (lf 8560289157077627813956) (lf 4228112407)) (node (lf 4362477601) (lf 837769593363054646) (lf 4362477601) (lf 4362477601)) (node (lf 105785658223678075989245982) (lf 1130485979774369812) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490077) (lf 8560081958509419560968) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 6051207677487115059220) (lf 13221601413)) (node (lf 1908873) (lf 963856087935844376) (lf 1908873) (lf 1908873)) (node (lf 50032947060803) (lf 900825487046672448) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243913) (lf 1130496975964553252) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5570207763) (lf 116557561364504) (lf 8781695095570539806740) (lf 5570207763)) (node (lf 12953460909) (lf 9150485866255372320796) (lf 12953460909) (lf 12953460909)) (node (lf 1071978771065200842) (lf 9150621005030519259220) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056439) (lf 1130514570298343492) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 98965375664180) (lf 8781415878990712094752) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 1035922480751755308) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711950551) (lf 1130491476527284232) (lf 16711950551) (lf 16711950551)) (node (lf 3187075) (lf 5903651732698609958920) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454621) (lf 1008918476045942860) (lf 123708011454621) (lf 123708011454621)) (node (lf 811075) (lf 963870384271835190) (lf 811075) (lf 811075)) (node (lf 15101321425) (lf 1103496267847827476) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 8191291192222633558024) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1269899) (lf 3408231) (lf 7010456383720266088468) (lf 1269899)) (node (lf 837764100167843978) (lf 900822184887795736) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981896882577490058) (lf 9150611986836148224064) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1630363545429098570) (lf 1130534359360454692) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 29139004497941) (lf 774704907143184412) (lf 8781370837496880168982) (lf 29139004497941)) (node (lf 1482805) (lf 1116978477548781596) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1117010363385987158) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523817079) (lf 1103512764549021776) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236565) (lf 100064887291958) (lf 7010555471708161441828) (lf 18143888236565)) (node (lf 12685107357) (lf 864790092018352180) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224275482) (lf 1130517864806744072) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 8560009900915381501960) (lf 3260681) (lf 3260681))) (node (node (lf 15235113123) (lf 981902375571374166) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 1035927978309894198) (lf 117111478853765) (lf 117111478853765)) (node (lf 1035953273856082082) (lf 1130496975025029142) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 8191020978444014092300) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3490121) (lf 6272613637970259607564) (lf 1138823)) (node (lf 1368103) (lf 123154362925152) (lf 1368103) (lf 1368103)) (node (lf 1468229559387799624) (lf 8486421110491804434490) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 9003074085041038983332) (lf 1130511268944838682) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 8560027921910960783380) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 125352782102552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1026930674659786824) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040902830) (lf 1103496269324222506) (lf 16040902830) (lf 16040902830))) (node (node (lf 47830433718291) (lf 954857688062918700) (lf 8781442895090918227990) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 837764096207568940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8043744303020015894674) (lf 123153758945376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056411) (lf 8559919828922833928200) (lf 2056411) (lf 2056411))) (node (node (lf 8117288054694580748428) (lf 963875882433953856) (lf 8191147095726255112234) (lf 8117288054694580748428)) (node (lf 106115691405487) (lf 9150611980239078457396) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 1130500272888872972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 6494019600652427411464) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 8781415867995595816972) (lf 1409392645)) (node (lf 11879637129) (lf 9329049706) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 1026922976736215098) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941351) (lf 1103489671583268896) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940557) (lf 98965106622488) (lf 7674701299961603538964) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 810733703289798684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 647243) (lf 1117004865827897420) (lf 647243) (lf 647243)) (node (lf 974947) (lf 1103509463866605616) (lf 974947) (lf 974947))) (node (node (lf 18143619751945) (lf 900818890580885556) (lf 6493992588950267789338) (lf 18143619751945)) (node (lf 16711688375) (lf 918828890439909420) (lf 16711688375) (lf 16711688375)) (node (lf 7986733143) (lf 8456634474) (lf 7986733143) (lf 7986733143)) (node (lf 14093884494345342271550) (lf 5903633718300100444168) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18144022470681) (lf 963880280748900424) (lf 8781695136252470034526) (lf 18144022470681)) (node (lf 12953575601) (lf 8043645207327418089526) (lf 12953575601) (lf 12953575601)) (node (lf 122610245099727) (lf 1103472078591655956) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277089) (lf 7674701293364533772296) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3277151) (lf 7010438369321756573716) (lf 1122439)) (node (lf 58827831877675) (lf 85770362912792) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 9150539929242110165056) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 1130507971080994852) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 119856096296984) (lf 7231817313704694988822) (lf 10134659219)) (node (lf 1466419) (lf 954848890426392604) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292552) (lf 116556689178708) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056419) (lf 1130525565414785092) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501156891) (lf 900819990092513334) (lf 8191237162221244547104) (lf 10404369013426501156891)) (node (lf 105016045559963) (lf 1116987273641852972) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711852233) (lf 1130494775062216712) (lf 16711852233) (lf 16711852233)) (node (lf 3285391) (lf 7453178234893030866952) (lf 3285391) (lf 3285391))) (node (node (lf 123158188531868) (lf 112159515033676) (lf 123158188531868) (lf 123158188531868)) (node (lf 15235375299) (lf 981884781841825846) (lf 15235375299) (lf 15235375299)) (node (lf 15101304993) (lf 1103509461987557396) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 8781695088973470040072) (lf 3178801) (lf 3178801)))) (node (node (node (lf 42333143932933) (lf 3342697) (lf 8559982885914686996500) (lf 42333143932933)) (node (lf 26941055131661) (lf 105561572507672) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 105560633327680) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 1130507971215212582) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 819740903416971292) (lf 7674584207470803320854) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 1116978477951549468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229187940496) (lf 8486511200076538052698) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800679) (lf 1130534363252768862) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279039888305635348) (lf 963872584167505978) (lf 8191237164420267802660) (lf 1279039888305635348)) (node (lf 12685058221) (lf 9150485879449511854132) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1130531058946473992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 6493992579054663139336) (lf 3195149) (lf 3195149))) (node (node (lf 29140078338053) (lf 1026938371845161046) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182341) (lf 1116992771199991862) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 1103489670912180246) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359035) (lf 5903633720499123699724) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 7231799293808627335180) (lf 286725)) (node (lf 12148056227) (lf 117656804900950) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 8043645209526441345082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132963) (lf 1130517865746268182) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1207006484530167821) (lf 3244399) (lf 6493974571253223391252) (lf 1207006484530167821)) (node (lf 1351106279510409228) (lf 112158642372632) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 1116998269160849472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 1130517866820010022) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339626117) (lf 963856091224653852) (lf 7674593214670058078230) (lf 99516339626117)) (node (lf 12685058197) (lf 6863008545114027376684) (lf 12685058197) (lf 12685058197)) (node (lf 6107586627) (lf 119854284488794) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 5682227753418909384712) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638235) (lf 102263641948218) (lf 8781415882289246978086) (lf 103914654638235)) (node (lf 35738356244511) (lf 9150539922645040398388) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305051) (lf 1103464381473275916) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 8191093033839028895752) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3342667) (lf 8560027917512914272268) (lf 1335435)) (node (lf 1324114369164140578) (lf 125353654616164) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 4899512329) (lf 9150539925943575281722) (lf 4899512329) (lf 4899512329)) (node (lf 7449927779) (lf 1103509462390210586) (lf 7449927779) (lf 7449927779))) (node (node (lf 1433745) (lf 3506553) (lf 8191102047635353419796) (lf 1433745)) (node (lf 8707709976289488437388) (lf 8456585240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1117002666804641864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211049) (lf 1103512761998884906) (lf 7584211049) (lf 7584211049))) (node (node (lf 10256777031044749778962) (lf 1008900883591462956) (lf 8781532967083465801750) (lf 10256777031044749778962)) (node (lf 12819292311) (lf 864785693569187884) (lf 12819292311) (lf 12819292311)) (node (lf 1531270608053633044) (lf 125352782151780) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 6124985639985762959368) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 105562445267008) (lf 8560289142783976652842) (lf 2214846491)) (node (lf 105565935583406) (lf 98964503085108) (lf 105565935583406) (lf 105565935583406)) (node (lf 69825364451415) (lf 1103496267310956556) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 8191120055436793167880) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 7674728317161321299980) (lf 4630814725)) (node (lf 1450149) (lf 136348502524016) (lf 1450149) (lf 1450149)) (node (lf 14027399305) (lf 1116994970223198266) (lf 14027399305) (lf 14027399305)) (node (lf 1108016365787996326) (lf 1130525562998865952) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14027071633) (lf 102263909990424) (lf 8560172037099036901396) (lf 14027071633)) (node (lf 167133284016172) (lf 837755299711893532) (lf 167133284016172) (lf 167133284016172)) (node (lf 7449862223) (lf 9150566961834990714964) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1130514569895690302) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 963869285632622644) (lf 8191210137324945391642) (lf 1269787)) (node (lf 2040001) (lf 8486484153190006341676) (lf 2040001) (lf 2040001)) (node (lf 14430134423) (lf 1103463281693196296) (lf 14430134423) (lf 14430134423)) (node (lf 991345) (lf 7010438362724686807048) (lf 991345) (lf 991345))) (node (node (lf 10625612834976808796184) (lf 109960491827272) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953460897) (lf 9150485880549023481910) (lf 12953460897) (lf 12953460897)) (node (lf 122610177982670) (lf 1130496974890811412) (lf 122610177982670) (lf 122610177982670)) (node (lf 3162407) (lf 8191237149027105013768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 145137145552900) (lf 3514795) (lf 8559964871516177481748) (lf 145137145552900)) (node (lf 1342130966965346338) (lf 94566456066072) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 120410416455883) (lf 981890279399964736) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257893) (lf 1103496268921569316) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013723795) (lf 9060565016) (lf 6493974572352735019030) (lf 12013723795)) (node (lf 3959840787) (lf 981870489130188828) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573325) (lf 981902374967394390) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 1130525565817438282) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 1035927978913873974) (lf 8781695102167609573408) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 819754095744565300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136353804878024) (lf 1103486371437723656) (lf 136353804878024) (lf 136353804878024)) (node (lf 3416479) (lf 6272613635771236352008) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 963886877550231636) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 8486529194683838267446) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 1103469879702585366) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 6124985642184786214924) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 8781325796003048243212) (lf 548899)) (node (lf 15369347237) (lf 119856096477274) (lf 15369347237) (lf 15369347237)) (node (lf 5839118409) (lf 864793391492759610) (lf 5839118409) (lf 5839118409)) (node (lf 130307766132901) (lf 1130534358420930582) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 95118293049477) (lf 3482023) (lf 7674566191972782178324) (lf 95118293049477)) (node (lf 95119232770189) (lf 116556688949272) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 9150539933640156676168) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 1103512761730449446) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954848892909928580) (lf 1116978478823964700) (lf 6494019608349008805910) (lf 954848892909928580)) (node (lf 34638307680295) (lf 9150404810258172526636) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916739) (lf 119855224062042) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 6272523563778688778248) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186381) (lf 1116994971498381370) (lf 8560199068592405823526) (lf 103914386186381)) (node (lf 34638576148511) (lf 9150548929844295155764) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 1103472078054785036) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7010510420318724866056) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3457357) (lf 7674593209172499939340) (lf 1597603)) (node (lf 15503646887) (lf 126453166194790) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 8412697184591615311930) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1130493677161185312) (lf 7986798631) (lf 7986798631))) (node (node (lf 1433735) (lf 3416479) (lf 7010528441314304147476) (lf 1433735)) (node (lf 16040468655) (lf 6641602571436743295004) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 9150548943038434689100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 1103489672657010736) (lf 7584210993) (lf 7584210993))) (node (node (lf 100065692762246) (lf 94567328989228) (lf 8560289131788860375062) (lf 100065692762246)) (node (lf 105015642742935) (lf 900814491930394668) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 126451354255462) (lf 14295916693) (lf 14295916693)) (node (lf 1941693) (lf 7231790284410349322248) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 105562176995392) (lf 8560199085085080240196) (lf 2080595991)) (node (lf 35738356162593) (lf 7084387493895012302902) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 1130531059214909452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 7453277314084833198088) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 8781695091172493295628) (lf 13221568645)) (node (lf 15637717129) (lf 136348502573176) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1116994970625966138) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1103473179177041956) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 109960491499544) (lf 8560226080294565445652) (lf 1543675923)) (node (lf 11879702701) (lf 864776898818342940) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 9150611997831264501844) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1103509464806129726) (lf 2007267) (lf 2007267))) (node (node (lf 50029725442067) (lf 98965375549492) (lf 7674593220167616217120) (lf 50029725442067)) (node (lf 34638576115739) (lf 1035922479409578028) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101255893) (lf 1103466580228128776) (lf 15101255893) (lf 15101255893)) (node (lf 925761) (lf 8191029983444245594120) (lf 925761) (lf 925761))) (node (node (lf 10625756967207516209176) (lf 954875280248963148) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 1130507970007253012) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 8191264170624869285896) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490069641) (lf 3457381) (lf 6125012668180596998164) (lf 13490069641)) (node (lf 6862972516324592599178) (lf 98964502642712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 1008911878103760960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117020816129425608) (lf 1103509463061299236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 136348770959384) (lf 7674566193072293806102) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1035913683719208988) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 9150611998930776129622) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007253) (lf 1130525566220091472) (lf 2007253) (lf 2007253))) (node (node (lf 8043618171440365453450) (lf 1116992772206690358) (lf 7453250307880231714852) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 9150422829054728552500) (lf 12953559227) (lf 12953559227)) (node (lf 52232909905947) (lf 1103492968507588616) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 7453205256490795139080) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 116557561593940) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 1026920779055136822) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 1103473178237517846) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 7231790286609372577804) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 6272586616372495335436) (lf 1204357)) (node (lf 125906229502117) (lf 119856096591962) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757857346) (lf 9150485882748046737466) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 9003074085041039229092) (lf 1130496975293464602) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7526974222789667537028) (lf 3473779) (lf 6493992585651732906004) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1035953265466703896) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 8486529204579442917448) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584177088541573198) (lf 1130507971483648042) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 954862087519248516) (lf 819749699509993516) (lf 7231916392896497319958) (lf 954862087519248516)) (node (lf 11437260579116744491030) (lf 8043618180232095678508) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430134419) (lf 123152819372128) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 7453115184498247565320) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 103914654638221) (lf 900825487919087680) (lf 8781650069469870669862) (lf 103914654638221)) (node (lf 11732696719620923932702) (lf 1008905281033994292) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 14832803997) (lf 1103475376589717516) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 8191102041038283653128) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 7010528436916257636364) (lf 1409359877)) (node (lf 11208532105) (lf 1117019160754192486) (lf 11208532105) (lf 11208532105)) (node (lf 12101532530700077006856) (lf 981886981804605498) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 135805726957799) (lf 1103478676466827296) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9731940489) (lf 85771235328024) (lf 8191147083631627206676) (lf 9731940489)) (node (lf 12819226791) (lf 8412526031313100505116) (lf 12819226791) (lf 12819226791)) (node (lf 663631) (lf 1035940072937799756) (lf 663631) (lf 663631)) (node (lf 62129454063665) (lf 1130517867491098672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619768341) (lf 819754097556504628) (lf 6493974574551758274586) (lf 18143619768341)) (node (lf 12953510069) (lf 8265060173910305767468) (lf 12953510069) (lf 12953510069)) (node (lf 1761367) (lf 126452293828710) (lf 1761367) (lf 1761367)) (node (lf 8523735103) (lf 8559955857719852957704) (lf 8523735103) (lf 8523735103))) (node (node (lf 6375596055) (lf 954873081225707592) (lf 8560289160376162697290) (lf 6375596055)) (node (lf 12953575613) (lf 9150422830154240180278) (lf 12953575613) (lf 12953575613)) (node (lf 123710025195735) (lf 1130488178797658132) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 8781442887394336833544) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 6124994653782087483412) (lf 11074183301)) (node (lf 1044931881714614408) (lf 1026906483658555416) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 58829979623499) (lf 8265060184905422045248) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 1103478676735262756) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812127763) (lf 117656804573208) (lf 5903651740395191353366) (lf 1812127763)) (node (lf 106114751766673) (lf 900805695837372444) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 1117009263874359380) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1103496271069052996) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 837769595577647158) (lf 7231916398394055458848) (lf 50031738707987)) (node (lf 1414164371814563866) (lf 94565517049900) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711868617) (lf 1103472077786349576) (lf 16711868617) (lf 16711868617)) (node (lf 3195139) (lf 6125012661583527231496) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454609) (lf 1026932874287022156) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 1130517865612050452) (lf 15101321377) (lf 15101321377)) (node (lf 3244331) (lf 8560226073697495678984) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1400971) (lf 3178857) (lf 7453178241490100633620) (lf 1400971)) (node (lf 837765199679471754) (lf 102261695397912) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 1035933474525855808) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630363545429098538) (lf 1130496976098770982) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46731190542357) (lf 810733703893778460) (lf 6272631657866327261206) (lf 46731190542357)) (node (lf 169328347856932) (lf 85770363551772) (lf 169328347856932) (lf 169328347856932)) (node (lf 941365585509941392) (lf 1117010363386036310) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 1130534362313244752) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 864793392365174842) (lf 8560081973902582349860) (lf 18143888236557)) (node (lf 12953559221) (lf 864790092957876276) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224209946) (lf 1103503963624030216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293449) (lf 8781370829800298774536) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 981902375839809622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 100063075188790) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1103478675795738646) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8559955859918876213260) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 7010483400919983849484) (lf 1204359)) (node (lf 56628540137507) (lf 123154631360608) (lf 56628540137507) (lf 56628540137507)) (node (lf 1468229559387799618) (lf 918836585679126586) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 3375481) (lf 8781388850795878055956) (lf 647199)) (node (lf 8707709976289488486564) (lf 126450951569432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 1035937872975020104) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407076245678) (lf 1130517867088445482) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 30238650343447) (lf 954857688331354156) (lf 8191210135125922136086) (lf 30238650343447)) (node (lf 11437512784544503480342) (lf 837764097147093036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1744981) (lf 1117015861346893920) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 5534689829625983565832) (lf 2056379) (lf 2056379))) (node (node (lf 8117414157133615939732) (lf 963875882702389312) (lf 8560081977201117233194) (lf 8117414157133615939732)) (node (lf 106115691372719) (lf 1026919679543509044) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 1103486371706159116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 7010528434717234380808) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 7010555458514021908492) (lf 2483134469)) (node (lf 15637815463) (lf 136348502524010) (lf 15637815463) (lf 15637815463)) (node (lf 15638012101) (lf 1035930175990972474) (lf 15638012101) (lf 15638012101)) (node (lf 1108016365787996386) (lf 1130511269347491872) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 10805715081) (lf 98965375057944) (lf 8191210134026410508308) (lf 10805715081)) (node (lf 1450033) (lf 7527091322972686172188) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 112158642667596) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1130531061630828592) (lf 974931) (lf 974931))) (node (node (lf 1261025489527685140) (lf 900818890849321012) (lf 6272640667264605274138) (lf 1261025489527685140)) (node (lf 2039991) (lf 9150539918246993887276) (lf 2039991) (lf 2039991)) (node (lf 6376054807) (lf 136347898544234) (lf 6376054807) (lf 6376054807)) (node (lf 1040505) (lf 6051207670890045292552) (lf 1040505) (lf 1040505))) (node (node (lf 35736342732825) (lf 981894679258415176) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575585) (lf 864791191127326774) (lf 12953575585) (lf 12953575585)) (node (lf 1008928926708973774) (lf 1130493676355878932) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178789) (lf 8191210127429340741640) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3293535) (lf 7231799298206673846292) (lf 1237127)) (node (lf 58827831861283) (lf 810742494416699416) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 954868682575216704) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642313) (lf 1103489671851704356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 123154362794008) (lf 7674539171474529533974) (lf 10403094675)) (node (lf 3691421747) (lf 9150539909450900865052) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220488) (lf 1117009264277127252) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056403) (lf 1103509465208782916) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148690) (lf 918834388870463542) (lf 8560172043696106668064) (lf 10404369013426501148690)) (node (lf 105015911276715) (lf 94566456623148) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950537) (lf 1103475376321282056) (lf 16711950537) (lf 16711950537)) (node (lf 3293443) (lf 7674539163777948139528) (lf 3293443) (lf 3293443))) (node (node (lf 123158188531856) (lf 112159515082828) (lf 123158188531856) (lf 123158188531856)) (node (lf 1017928978064244931) (lf 9150566945342316298294) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101206689) (lf 1130531059751780372) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 5534689831825006821388) (lf 3211569) (lf 3211569)))) (node (node (node (lf 42334217805837) (lf 3359083) (lf 8781343814799604269076) (lf 42334217805837)) (node (lf 24741897609229) (lf 109958679560216) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1116998268758081600) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1103489671985922086) (lf 15906676909) (lf 15906676909))) (node (node (lf 83417800140907063963435012) (lf 837755301926486044) (lf 8191093041535610290198) (lf 83417800140907063963435012)) (node (lf 169328347742228) (lf 7527082324569524437036) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728595) (lf 1008926171754922074) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1103512766159634536) (lf 8523800663) (lf 8523800663))) (node (node (lf 1279038238836817932) (lf 981886982408585274) (lf 8191264186018032074788) (lf 1279038238836817932)) (node (lf 12685058205) (lf 918833287546896436) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 1103512759717183496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 7010501413119470108680) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 1035945571099918422) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 100064014762038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727339044) (lf 1130511268676403222) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391803) (lf 6051207673089068548108) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 7674521151578461880332) (lf 548869)) (node (lf 15369281699) (lf 117657073336406) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167501956) (lf 8265006138411358617658) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425541) (lf 1130525562327777302) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9887797121271134789636) (lf 3285391) (lf 7010483405318030360596) (lf 9887797121271134789636)) (node (lf 97318390292645) (lf 1026937269984591896) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 918844282663174216) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574827) (lf 1130525563401519142) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525670533) (lf 1008892087498440732) (lf 8191102048734865047574) (lf 117108525670533)) (node (lf 12148056213) (lf 7527091331768779194412) (lf 12148056213) (lf 12148056213)) (node (lf 6107586579) (lf 1117012562409242714) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 5903588682303826657288) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506840682651) (lf 102263910383674) (lf 8781442903887011250214) (lf 121506840682651)) (node (lf 69823350956091) (lf 954862085505450036) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1130485979237498892) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 8560027915313891016712) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3375437) (lf 8781388846397831544844) (lf 1597579)) (node (lf 15503515811) (lf 1117018060974129252) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 8043744288718243676218) (lf 7047094345) (lf 7047094345)) (node (lf 6913024039) (lf 1130531060154433562) (lf 6913024039) (lf 6913024039))) (node (node (lf 1695889) (lf 3539321) (lf 8560036929110215540756) (lf 1695889)) (node (lf 11879702699) (lf 136347495825432) (lf 11879702699) (lf 11879702699)) (node (lf 8117504253868195217548) (lf 109959619412040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 1130534359763107882) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777044239291973655) (lf 1008900883859898412) (lf 8191264178321450680342) (lf 10256777044239291973655)) (node (lf 12282290327) (lf 864785693971841068) (lf 12282290327) (lf 12282290327)) (node (lf 1531270608053633044) (lf 1117018059967430756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 6272559592575707807752) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 105562176880704) (lf 7453340386469849055280) (lf 2214846487)) (node (lf 105565935550638) (lf 1116991671688364084) (lf 105565935550638) (lf 105565935550638)) (node (lf 52232909938719) (lf 1130517865075179532) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195163) (lf 8560054936911655288840) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 8191237151226128269324) (lf 9463472261)) (node (lf 11879620745) (lf 136348770959472) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035209) (lf 102263037968442) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108016365720846502) (lf 1103509462792863776) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027202705) (lf 105562176487448) (lf 7674755343157132083220) (lf 14027202705)) (node (lf 1369155863667154988) (lf 7379562406379015110684) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14027448523) (lf 981901275455766612) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 1103496270666399806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 32437673631771) (lf 981883684142137396) (lf 7674728324857902694426) (lf 32437673631771)) (node (lf 136352328237236) (lf 9150566939844758159404) (lf 136352328237236) (lf 136352328237236)) (node (lf 16577716439) (lf 1130484879457419272) (lf 16577716439) (lf 16577716439)) (node (lf 991329) (lf 7231799291609604079624) (lf 991329) (lf 991329))) (node (node (lf 10625756950164884652056) (lf 1117002667811340360) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 869299194305052832) (lf 918834387058524214) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1843297) (lf 1103478675661520916) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 8560172030501967134728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989885655097348) (lf 3375461) (lf 8781325800401094754324) (lf 1188989885655097348)) (node (lf 102816082665643) (lf 1026919677798285336) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 9150566950839874437184) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638257865) (lf 1130517866685792292) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 9329000472) (lf 7010483406417541988374) (lf 14161207443)) (node (lf 12550840499) (lf 1026906484464451612) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573321) (lf 1008923971389489238) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056518695862450) (lf 1103509465611436106) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 837755303000948874) (lf 1035927979182309430) (lf 6272640672762163413028) (lf 837755303000948874)) (node (lf 9224227824150619963546) (lf 9150404814656219037748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136354475983048) (lf 1130507969201946632) (lf 136354475983048) (lf 136354475983048)) (node (lf 3449251) (lf 6493974564656153624584) (lf 3449251) (lf 3449251))) (node (node (lf 3422871587) (lf 1008922873824018516) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 1026920777712959542) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 1130491477466808342) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 6272559594774731063308) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1161964990027153412) (lf 3211591) (lf 5903651734897633214476) (lf 1161964990027153412)) (node (lf 12148056197) (lf 1117012563415990362) (lf 12148056197) (lf 12148056197)) (node (lf 6912860233) (lf 8043681238323460374586) (lf 6912860233) (lf 6912860233)) (node (lf 128108474179749) (lf 1130491477735243802) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479093893) (lf 3359091) (lf 8191075026037589147668) (lf 112710479093893)) (node (lf 130303739125925) (lf 119854284357656) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 9150566955237920948296) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076833871) (lf 1130534359494672422) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 954862087519248530) (lf 85770967695388) (lf 7453250300183650320406) (lf 954862087519248530)) (node (lf 30239992635415) (lf 819749698637578284) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 1117012562812010586) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 6493884492663606050824) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 102263642112058) (lf 8781559997477323096102) (lf 88521223348365)) (node (lf 69823216705591) (lf 981883682330198068) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 1130493675819008012) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 7231871349203642138632) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 8560036924712169029644) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 126452897808486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8486484160886587736122) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798886) (lf 1103473178908606496) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695879) (lf 3359103) (lf 7674611227969055965204) (lf 1695879)) (node (lf 11745452199) (lf 6862963500321660567580) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 963882478899740748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 1130511270421233712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117657878806662) (lf 1116987274648551468) (lf 8781695096670051434518) (lf 117657878806662)) (node (lf 135802505322663) (lf 7822338316140471222316) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 1117019159479009382) (lf 14832804037) (lf 14832804037)) (node (lf 1810621) (lf 7453151213295266594824) (lf 1810621) (lf 1810621))) (node (node (lf 4228112411) (lf 105562445430848) (lf 8191291225207982391364) (lf 4228112411)) (node (lf 4362592305) (lf 7527109351664846848054) (lf 4362592305) (lf 4362592305)) (node (lf 105785658228184424664121374) (lf 1130534357749841932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 7674638242969750470664) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 5682272796012252938260) (lf 10000375941)) (node (lf 1450121) (lf 136348771008632) (lf 1450121) (lf 1450121)) (node (lf 50033081294923) (lf 8043681241621995257920) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731273498697) (lf 1130494776941264932) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812111379) (lf 112159246352408) (lf 8781587009179482718228) (lf 1812111379)) (node (lf 106114751783085) (lf 7896107269240841109532) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 1026937271729553492) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 1130531062570352702) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 1116991672695062580) (lf 8560036935707285307424) (lf 50031738724379)) (node (lf 34638576050203) (lf 1035922479812231212) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711868629) (lf 1130488177992351752) (lf 16711868629) (lf 16711868629)) (node (lf 794689) (lf 8559964864919107715080) (lf 794689) (lf 794689))) (node (node (lf 106113677893777) (lf 963882479503720524) (lf 106113677893777) (lf 106113677893777)) (node (lf 614467) (lf 8412679167994082541622) (lf 614467) (lf 614467)) (node (lf 1585320401457250336) (lf 1103489670777962516) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326247) (lf 8560199052099731406856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900799099506311300) (lf 3506533) (lf 6272586620770541846548) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 900819985864507416) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 1026926275271098432) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 1130531060825522212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 9060728856) (lf 8191075027137100775446) (lf 1220629)) (node (lf 12550824099) (lf 1035913684658733084) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 1035945569556414550) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007221) (lf 1103509466014089296) (lf 2007221) (lf 2007221))) (node (node (lf 981886983751221386) (lf 1116992772475125814) (lf 8560054952304818077732) (lf 981886983751221386)) (node (lf 12685107381) (lf 7379562419573154644020) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1130514566271811592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7674566185375712411656) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 1117009264881107028) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 1035927976967716918) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 1130494776001740822) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 7453151215494289850380) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 6493947545257412608012) (lf 1335429)) (node (lf 125906229436549) (lf 1035951068658057312) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229558850879554) (lf 900822188511789114) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 9003056068993060733092) (lf 1130500273828397082) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7674584206371291693076) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 125351842578456) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 1026930673720262728) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503584177088541540430) (lf 1130511270018580522) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1237015) (lf 837764098019508268) (lf 7674638250666331865110) (lf 1237015)) (node (lf 11437512784544503578662) (lf 8486340038001930223660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 123153758896224) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 7674476113383164837896) (lf 2040055) (lf 2040055))) (node (node (lf 103914386137229) (lf 954868683179196480) (lf 7010555475006696325162) (lf 103914386137229)) (node (lf 11732696719070832541726) (lf 8486529193584326639668) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 14832738461) (lf 1130496974353940492) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 8560036922513145774088) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 7453250294686092181516) (lf 2483101701)) (node (lf 15637733541) (lf 126452897923174) (lf 15637733541) (lf 15637733541)) (node (lf 14027399365) (lf 1008908578226700346) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 1130500274231050272) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715085) (lf 94567060045848) (lf 8560081965106489327636) (lf 10805715085)) (node (lf 16040452263) (lf 810733702350274588) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 1117004865827848268) (lf 6376005711) (lf 6376005711)) (node (lf 7583965233) (lf 1103503966308384816) (lf 7583965233) (lf 7583965233))) (node (node (lf 13745439023113) (lf 837768496066019380) (lf 7010483408616565243930) (lf 13745439023113)) (node (lf 1499317) (lf 918828889500385324) (lf 1499317) (lf 1499317)) (node (lf 6376054867) (lf 1117019159881777254) (lf 6376054867) (lf 6376054867)) (node (lf 8523604031) (lf 8781316786604770230280) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375858207) (lf 954873081494143048) (lf 8781695125257353756746) (lf 6375858207)) (node (lf 106115691421873) (lf 7379562420672666271798) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195727) (lf 1103469879568367636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 7231979435594699227144) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 6272568606372032331796) (lf 13221666949)) (node (lf 1400875) (lf 85769423388696) (lf 1400875) (lf 1400875)) (node (lf 50033081278531) (lf 9150503900445091135552) (lf 50033081278531) (lf 50033081278531)) (node (lf 66528037642341) (lf 1130500274499485732) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3422740499) (lf 117657073008664) (lf 6272586621870053474326) (lf 3422740499)) (node (lf 12953460881) (lf 918820093407363100) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 116556689129556) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 1130517868833275972) (lf 2023635) (lf 2023635))) (node (node (lf 10404224882845128286226) (lf 864791193073483830) (lf 7453367399271520305184) (lf 10404224882845128286226)) (node (lf 1414162721943142426) (lf 1116987273641803820) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101239497) (lf 1130493675550572552) (lf 15101239497) (lf 15101239497)) (node (lf 3219847) (lf 7010456377123196321800) (lf 3219847) (lf 3219847))) (node (node (lf 105563922071696) (lf 1026932874555457612) (lf 105563922071696) (lf 105563922071696)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1103503964429336596) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 8781587002582412951560) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1663115) (lf 3228009) (lf 7674539170375017906196) (lf 1663115)) (node (lf 1417261) (lf 105560632983576) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1035933474928508992) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 1130500274633703462) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 29138736029701) (lf 810733704162213916) (lf 6493992586751244533782) (lf 29138736029701)) (node (lf 169328347856916) (lf 1116978477548830748) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322190992) (lf 117656200806486) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 1103509466953613406) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 900822189384204346) (lf 8781442902787499622436) (lf 15944730714125)) (node (lf 12953559213) (lf 8043681235024925491252) (lf 12953559213) (lf 12953559213)) (node (lf 1558295504352788506) (lf 1130525561388253192) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 6125057697579801018376) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1008923973335646294) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1116992771199942710) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264581) (lf 1130500273559961622) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506487) (lf 8781316788803793485836) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 7453205258689818394636) (lf 1335431)) (node (lf 161631833481250) (lf 1117015861950873696) (lf 161631833481250) (lf 161631833481250)) (node (lf 1646665) (lf 918836586081779770) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1103496268250480666) (lf 7449944167) (lf 7449944167))) (node (node (lf 18120032286) (lf 3408249) (lf 6272640663966070390804) (lf 18120032286)) (node (lf 8707655931444491223180) (lf 126451354222616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 9150620998433449492552) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040706222) (lf 1130525563669954602) (lf 16040706222) (lf 16040706222))) (node (node (lf 47830836387863) (lf 963864887317676076) (lf 7674728322658879438870) (lf 47830836387863)) (node (lf 12282388647) (lf 7379562415175108132908) (lf 12282388647) (lf 12282388647)) (node (lf 46734814781461) (lf 1035953266137808996) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 5682263782215928414216) (lf 2056429) (lf 2056429))) (node (node (lf 8117414157133615939724) (lf 1008911878707740736) (lf 8781442906086034505770) (lf 8117414157133615939724)) (node (lf 105015911309487) (lf 1035926877858742324) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701911) (lf 1130507969470382092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 7231889363602151653384) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 7674638245168773726220) (lf 4630618117)) (node (lf 1368201) (lf 136348770959466) (lf 1368201) (lf 1368201)) (node (lf 13490495625) (lf 1035930176393625658) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266394278) (lf 1130514567882424352) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456905) (lf 100064618266648) (lf 8560145015501272629268) (lf 11879456905)) (node (lf 62126769446957) (lf 7379535384781250838556) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 1117004866230616140) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 1103512762401538096) (lf 974899) (lf 974899))) (node (node (lf 1261021641035644936) (lf 954862086109429812) (lf 6494019610548032061466) (lf 1261021641035644936)) (node (lf 1581237) (lf 9150548925446248644652) (lf 1581237) (lf 1581237)) (node (lf 7986667543) (lf 136347898544240) (lf 7986667543) (lf 7986667543)) (node (lf 1040497) (lf 6124994647185017716744) (lf 1040497) (lf 1040497))) (node (node (lf 53328528777241) (lf 1008916276754251848) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691323553) (lf 864791191529979958) (lf 106115691323553) (lf 106115691323553)) (node (lf 123160269373654) (lf 1103473178103300116) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195173) (lf 8781505937789120135176) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3318163) (lf 7453160227091591118868) (lf 1368199)) (node (lf 1342104577746755618) (lf 918828887084204056) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 12175256455500821782594) (lf 963875880890449984) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 13282160193960349040712) (lf 1130511269615927332) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 123154631229464) (lf 8191048005539336503318) (lf 12013707411)) (node (lf 3959857203) (lf 954848891365916700) (lf 3959857203) (lf 3959857203)) (node (lf 12396716473473078771788) (lf 8486484176279750525014) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2056371) (lf 1130534361507938372) (lf 2056371) (lf 2056371))) (node (node (lf 102814874558611) (lf 981884783653765174) (lf 8781532972581023940640) (lf 102814874558611)) (node (lf 105015911276699) (lf 1116987274044571692) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867253227720) (lf 1130496974085505032) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3318163) (lf 8191047997842755108872) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1117004866834595916) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 981884782781349942) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 1130534358286712852) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 5682263784414951669772) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1206988891270258692) (lf 3441003) (lf 6051252713483388846100) (lf 1206988891270258692)) (node (lf 26941055082509) (lf 109959619084312) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 105561572851776) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1130511269750145062) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980732527781374738436) (lf 864776899690758172) (lf 8781388851895389683734) (lf 83418980732527781374738436)) (node (lf 12685058227) (lf 7822230229749414133804) (lf 12685058227) (lf 12685058227)) (node (lf 5839167571) (lf 1035947768177016922) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 1130534363923857512) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279039888305586188) (lf 981886982677020730) (lf 8191291207615796346916) (lf 1279039888305586188)) (node (lf 12684992669) (lf 9150503893848021368884) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 1130534357481406472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 7231862342004387381256) (lf 3293453) (lf 3293453))) (node (node (lf 10773132750418740527108) (lf 117656804786262) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7822338331541218279556) (lf 1116992771602710582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134550210374361710628) (lf 1103492969447112726) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440955) (lf 6124994649384040972300) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 8191029985643268849676) (lf 286739)) (node (lf 125906229436579) (lf 1008926172627337306) (lf 125906229436579) (lf 125906229436579)) (node (lf 5839069251) (lf 864793390150582330) (lf 5839069251) (lf 5839069251)) (node (lf 130307497681093) (lf 1103509462121775126) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 95118293082253) (lf 3309935) (lf 7231844334202947633172) (lf 95118293082253)) (node (lf 97318390292621) (lf 116555749425176) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 9150503904843137646664) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 1103509463195516966) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 1035913685262712860) (lf 8560036930209727168534) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 8043600165833586163756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 119855224012890) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 6051162634893771505672) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 102263910432826) (lf 7674728331454972461094) (lf 86322065875085)) (node (lf 69823350956087) (lf 8043744285419708792884) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1130488178260787212) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 6272640657369000624136) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3391821) (lf 6272640659568023879692) (lf 1335443)) (node (lf 12282355879) (lf 1117018061242564708) (lf 12282355879) (lf 12282355879)) (node (lf 5436416009) (lf 963872583295090746) (lf 5436416009) (lf 5436416009)) (node (lf 7986864231) (lf 1130534358689366042) (lf 7986864231) (lf 7986864231))) (node (node (lf 1433739) (lf 3187075) (lf 8781397857995132813332) (lf 1433739)) (node (lf 11879702695) (lf 8456634392) (lf 11879702695) (lf 11879702695)) (node (lf 8707800064226900869260) (lf 1117002667207360584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 1103486374122078256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777044239291965458) (lf 1026915282100977708) (lf 8191291199919214952470) (lf 10256777044239291965458)) (node (lf 16577388711) (lf 900814490990870572) (lf 16577388711) (lf 16577388711)) (node (lf 186922681532436) (lf 125352782200932) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007229) (lf 6493920521460625080328) (lf 2007229) (lf 2007229))) (node (node (lf 4228128799) (lf 105562445316160) (lf 7674728336952530599984) (lf 4228128799)) (node (lf 105015844192430) (lf 98964503134260) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451407) (lf 1130525561656688652) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 8781415865796572561416) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 8560226075896518934540) (lf 10000343173)) (node (lf 1351817) (lf 9060728944) (lf 1351817) (lf 1351817)) (node (lf 15638012041) (lf 1116994970223247418) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 1130531060557086752) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252833928) (lf 105562444922904) (lf 8191264177221939052564) (lf 7674638256168252833928)) (node (lf 167133284139057) (lf 8043645193033766928412) (lf 167133284139057) (lf 167133284139057)) (node (lf 14966989007) (lf 8486529211176512684116) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 1130517868430622782) (lf 2023669) (lf 2023669))) (node (node (lf 50029859676187) (lf 1008905281637974068) (lf 7674584212968361459744) (lf 50029859676187)) (node (lf 1531963) (lf 1026915280154820652) (lf 1531963) (lf 1531963)) (node (lf 14967038103) (lf 1103464381204840456) (lf 14967038103) (lf 14967038103)) (node (lf 991297) (lf 7453160220494521352200) (lf 991297) (lf 991297))) (node (node (lf 10625756967207516225564) (lf 1117002668079775816) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1597507) (lf 9150503894947532996662) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 1130500273425743892) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 8781532959386884407304) (lf 3227943) (lf 3227943)))) (node (node (node (lf 145140366778372) (lf 3391845) (lf 5903651739295679725588) (lf 145140366778372)) (node (lf 102815948431523) (lf 98963563118616) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416439491) (lf 981890280339488832) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638241481) (lf 1103503965503078436) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013756563) (lf 9060614168) (lf 7231844335302459260950) (lf 12013756563)) (node (lf 12550856883) (lf 1026906485403975708) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 8486529212276024311894) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040053) (lf 1130531063375659082) (lf 2040053) (lf 2040053))) (node (node (lf 981870491076804746) (lf 100064887128118) (lf 7674593222366639472676) (lf 981870491076804746)) (node (lf 9224218816401005428890) (lf 837768493851426868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136354475966664) (lf 1103489669972656136) (lf 136354475966664) (lf 136354475966664)) (node (lf 3514795) (lf 7010483398720960593928) (lf 3514795) (lf 3514795))) (node (node (lf 6644097059) (lf 1026937272333533268) (lf 6644097059) (lf 6644097059)) (node (lf 97926681079912863791333380) (lf 1026920778115612726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 1103472078725873686) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 6493920523659648335884) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 6051225687487578062860) (lf 1106053)) (node (lf 15369412773) (lf 1117012563684425818) (lf 15369412773) (lf 15369412773)) (node (lf 6912925769) (lf 900822187169611834) (lf 6912925769) (lf 6912925769)) (node (lf 130307497435301) (lf 1130493676758532122) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552966797) (lf 3391859) (lf 8560009907512451268628) (lf 112711552966797)) (node (lf 130303739125901) (lf 1117012562409111576) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 981894678385999944) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324303) (lf 1103478677137915946) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087049461892) (lf 85771236130844) (lf 8781415873493153955862) (lf 954862087049461892)) (node (lf 34638307581975) (lf 7084387488397454164012) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602707) (lf 8486529217773582450784) (lf 14698602707) (lf 14698602707)) (node (lf 1117028512710705334) (lf 7010393326728413020168) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 103914654638229) (lf 102263910547514) (lf 8191291208715307974694) (lf 103914654638229)) (node (lf 69823216705567) (lf 9150566944242804670516) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101304989) (lf 1103473177566429196) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 7453232278088559411208) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3178833) (lf 8781397853597086302220) (lf 1089541)) (node (lf 11879637157) (lf 126453166243942) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 981886980462428218) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777123) (lf 1130494776672829472) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695919) (lf 3383707) (lf 7010555462912068419604) (lf 1695919)) (node (lf 12819226795) (lf 7822194192156302082076) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 9150566957436944203852) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 1130514568956166192) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870385950048390) (lf 1116987274916986924) (lf 6051252716781923729434) (lf 963870385950048390)) (node (lf 135801968320663) (lf 7896125292435443646508) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295802005) (lf 126452293779558) (lf 14295802005) (lf 14295802005)) (node (lf 1126034063100707004) (lf 7674512142180183867400) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6375596059) (lf 918844284206678088) (lf 8560226106682844512324) (lf 6375596059)) (node (lf 4362592289) (lf 8043618185729653817398) (lf 4362592289) (lf 4362592289)) (node (lf 105785658228184424395685918) (lf 1103464382010146836) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440925) (lf 8191147077034557440008) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 5903633724897170210836) (lf 11074117765)) (node (lf 1908913) (lf 774704900767711256) (lf 1908913) (lf 1908913)) (node (lf 58829174317131) (lf 900825486107148352) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642343) (lf 1103475378200330276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3422724115) (lf 116557292929048) (lf 8560289130689348747284) (lf 3422724115)) (node (lf 12953460911) (lf 8043681221830785957916) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 1035944470044786772) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 1130534361105285182) (lf 2007219) (lf 2007219))) (node (node (lf 50029859659795) (lf 1116991672963498036) (lf 8781397864592202580000) (lf 50029859659795)) (node (lf 1414164371814629418) (lf 9150620983040286703660) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101255881) (lf 1103469878763061256) (lf 15101255881) (lf 15101255881)) (node (lf 3162371) (lf 8781325793804024987656) (lf 3162371) (lf 3162371))) (node (node (lf 123705863938193) (lf 1008918475777507404) (lf 123705863938193) (lf 123705863938193)) (node (lf 680003) (lf 9150548930943806783542) (lf 680003) (lf 680003)) (node (lf 15101321437) (lf 1130514567077117972) (lf 15101321437) (lf 15101321437)) (node (lf 3162411) (lf 8781559980984648679432) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155211) (lf 3539301) (lf 6493947549655459119124) (lf 1155211)) (node (lf 837765199746654346) (lf 981884780365135896) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982156300426) (lf 1026926275673751616) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 58830516477995) (lf 1103512761596231716) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 29138736029715) (lf 9329164312) (lf 8560009908611962896406) (lf 29138736029715)) (node (lf 12550824083) (lf 85769424027676) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 1035945570495938646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 1130531063778312272) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 100064618856502) (lf 8781415881189735350308) (lf 1286173)) (node (lf 12685107373) (lf 864790091615698996) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275530) (lf 1103496267042521096) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 8191075019440519381000) (lf 3227913) (lf 3227913))) (node (node (lf 12013887651) (lf 1117009265149542484) (lf 12013887651) (lf 12013887651)) (node (lf 125908377215173) (lf 1035927977370370102) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 1103475377260806166) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 7674512144379207122956) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 7010456379322219577356) (lf 1597573)) (node (lf 8412526040113556504708) (lf 123154631311456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229559387750466) (lf 8043699252721969889338) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 9003074083391570215076) (lf 1130507970409906202) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980976582794) (lf 3539315) (lf 8191093040436098662420) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 1117018059967332376) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 9150611991234194735176) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902862) (lf 1130514568553513002) (lf 16040902862) (lf 16040902862))) (node (node (lf 30238247673875) (lf 864785695783780396) (lf 8560081966206000955414) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 837764095804915756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 1117015860944175200) (lf 14698569875) (lf 14698569875)) (node (lf 2040041) (lf 8190984947447971807240) (lf 2040041) (lf 2040041))) (node (node (lf 6936696433977169445004) (lf 954868683447631936) (lf 7453277332776530870314) (lf 6936696433977169445004)) (node (lf 106115691405495) (lf 1026919678603984948) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 1103478675124649996) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8781397851398063046664) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 8560054939110678544396) (lf 4630585349)) (node (lf 1450151) (lf 126453166358630) (lf 1450151) (lf 1450151)) (node (lf 128107132035269) (lf 1008908579568877626) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143526567) (lf 1130507970812559392) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 94567328481304) (lf 8781442893991406600212) (lf 11879456909)) (node (lf 16040583343) (lf 9150395794262824747036) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 112158642618444) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488242360368) (lf 1130525564072607792) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 18143619768329) (lf 864790093830291508) (lf 6272631660065350516762) (lf 18143619768329)) (node (lf 1581239) (lf 9150503889449974857772) (lf 1581239) (lf 1581239)) (node (lf 5839151127) (lf 136347495825514) (lf 5839151127) (lf 5839151127)) (node (lf 69826438225983) (lf 5682272789415183171592) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1318945) (lf 963880280480464968) (lf 8560289163674697580624) (lf 1318945)) (node (lf 106115691421857) (lf 7527136373262611120182) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025162959) (lf 1130491477332590612) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244321) (lf 7453340364479616499720) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 6493929535256949604372) (lf 13221798021)) (node (lf 32438613270563) (lf 1116978477548142616) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829174300739) (lf 954868681635692608) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129454227529) (lf 1103486373316771876) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5570224147) (lf 119855827861528) (lf 7010456384819777716246) (lf 5570224147)) (node (lf 864788446912544912) (lf 8412670146501176623132) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192777) (lf 1117009263874408532) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 1103503967650562116) (lf 2023603) (lf 2023603))) (node (node (lf 10404368998033204142098) (lf 864791193341919286) (lf 7674728328156437577760) (lf 10404368998033204142098)) (node (lf 105016045559979) (lf 94566456573996) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950549) (lf 1103473177297993736) (lf 16711950549) (lf 16711950549)) (node (lf 3252619) (lf 7231817306008113594376) (lf 3252619) (lf 3252619))) (node (node (lf 123156108116112) (lf 1035940073541779532) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235326147) (lf 981884781439172662) (lf 15235326147) (lf 15235326147)) (node (lf 15101305041) (lf 1130525562193559572) (lf 15101305041) (lf 15101305041)) (node (lf 3457325) (lf 8560289124092278980616) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155085) (lf 3309929) (lf 8191048004439824875540) (lf 1155085)) (node (lf 26941055131685) (lf 1116998268757737496) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1035933475868033088) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 1103486373450989606) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801155093) (lf 819740903148535836) (lf 7231862349700968775702) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 85770363600924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322158224) (lf 1117010363788755030) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 1130531064717836382) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 954865384912748602) (lf 7674728330355460833316) (lf 18143888187405)) (node (lf 12953559197) (lf 900818889037381684) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350219) (lf 1103509461182251016) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 6272631650169745866760) (lf 3178765) (lf 3178765))) (node (node (lf 29140078338083) (lf 1008923973604081750) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311429) (lf 100064014712886) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1130507970141470742) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 5682272791614206427148) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 7010501415318493364236) (lf 1597575)) (node (lf 161635054706722) (lf 1117015862219309152) (lf 161635054706722) (lf 161635054706722)) (node (lf 5436416069) (lf 9150503897146556252218) (lf 5436416069) (lf 5436416069)) (node (lf 61029942616103) (lf 1130517866014703642) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187979) (lf 3449251) (lf 6494001592850987663380) (lf 1187979)) (node (lf 8707709976289488486540) (lf 7517061144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 1035937873914544200) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 1103509463463952426) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 47832447000599) (lf 963864887586111532) (lf 8191237156723686408214) (lf 47832447000599)) (node (lf 12282388631) (lf 7527136367765052981292) (lf 12282388631) (lf 12282388631)) (node (lf 186922681647172) (lf 9150621013826612281444) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056413) (lf 5903624711100845686792) (lf 2056413) (lf 2056413))) (node (node (lf 8117414155484147122316) (lf 1035933476472012864) (lf 7453340383171314171946) (lf 8117414155484147122316)) (node (lf 864796144299327662) (lf 9150620987438333214772) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690001951) (lf 1130511268005314572) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424537) (lf 7453250292487068925960) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 8560081960708442816524) (lf 2483200005)) (node (lf 1908903) (lf 9060728938) (lf 1908903) (lf 1908903)) (node (lf 128106595131529) (lf 1035930177333149754) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984270166999206) (lf 1103496268653133856) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14026940553) (lf 100064886702104) (lf 7674728321559367811092) (lf 14026940553)) (node (lf 167130062790700) (lf 7527109337371195686940) (lf 167130062790700) (lf 167130062790700)) (node (lf 778319) (lf 9150548947436481200212) (lf 778319) (lf 778319)) (node (lf 811091) (lf 1130534360165761072) (lf 811091) (lf 811091))) (node (node (lf 1261025489527685128) (lf 954862086377865268) (lf 7010528444612839030810) (lf 1261025489527685128)) (node (lf 16711688373) (lf 963864886713696300) (lf 16711688373) (lf 16711688373)) (node (lf 12618104422856248672278) (lf 1103458883646619656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040481) (lf 6272568599774962565128) (lf 1040481) (lf 1040481))) (node (node (lf 53330676293661) (lf 1026930675263766600) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559217) (lf 864791192469504054) (lf 12953559217) (lf 12953559217)) (node (lf 123160269373646) (lf 1130494775867523092) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227941) (lf 7453367386077380771848) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3342687) (lf 7674521155976508391444) (lf 1122313)) (node (lf 1342130966025822242) (lf 954857684640038936) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 12175328513094859710530) (lf 963875881829974080) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 13282196226605860044872) (lf 1103492970386636836) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14161191059) (lf 125353386082328) (lf 6051252714582900473878) (lf 14161191059)) (node (lf 3959873587) (lf 9150548916650155622428) (lf 3959873587) (lf 3959873587)) (node (lf 12396716473473078771784) (lf 981902374027870294) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1859795) (lf 1103496271471706186) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 1008906381149601846) (lf 8560226086891635212320) (lf 120407060603027)) (node (lf 105015911211163) (lf 8043600170231632674868) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159665344712) (lf 1103478674856214536) (lf 123159665344712) (lf 123159665344712)) (node (lf 3326211) (lf 6051252706886319079432) (lf 3326211) (lf 3326211))) (node (node (lf 2617548835) (lf 1117004867103031372) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1008906379203444790) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 1103466581167652886) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 5903624713299868942348) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1207006483456303108) (lf 3457387) (lf 6125039689778361270292) (lf 1207006483456303108)) (node (lf 1351106279510458404) (lf 112157702848536) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104516) (lf 1116998268758130752) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130307430383788) (lf 1130514568285077542) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 83418980840616371454885892) (lf 954848891969896476) (lf 6494001593950499291158) (lf 83418980840616371454885892)) (node (lf 12148170901) (lf 810742498443296812) (lf 12148170901) (lf 12148170901)) (node (lf 6107603027) (lf 1035947768579670106) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 5460866824533992112136) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 1008908580441292858) (lf 6494019617145101828134) (lf 88521223397525)) (node (lf 1564735) (lf 8412670159695316156468) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1103463281961631756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 7453223270889304653832) (lf 3326221) (lf 3326221))) (node (node (lf 10773348923200854310916) (lf 1117010364392734806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 7527136375461634375738) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603336999258325028) (lf 1130514567211335702) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 6272568601973985820684) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p42302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5475f82a90e360b441d15295829239c474681df0eb209d4390871d05760a6c946871b055e4acc0378273003a4aac25780b0a51b1c6c04e925b0f0a0ea43ab83a10f8e0c2410e41498e360524159927786420e9a0a4d27702de4aac0a48e49077607520a4d2b30eb20a4475f82471afa0a2c7528e8d03c649dc0b792831c4e013c955806f012609d438d925f251a0e841d482bf24a61f6477987510932122c3a787cf1dba3ba412e803707960524006527da4fa1f0a949c1ab024149de94a830925661d641238d7d252639241458ea525561c6c93b83a303aa0acc0c68e8d1bba2ac401987c30ea21dac0318135257949de9499276a57f06049415295a526392438d9260a5274a54959875905163a9495b82b31d1a078c055871b251a0e841d49292a51b4acc3ac828b1d4a078c184928d257b0c8c70552bb857e483410e52b9914e1f0a95bc71b249d4ad645487a4a5671d6495882a90e360e8c3ac82d125631c8438e871b053e0a8c03982af25594aae3ac87210e3a1c6c04f80a307460b4c955829f255f0a8c956c1eb04e54aae3ac871b01460e8c1698ebf075209d405c80b51de6392492f9252a3bf11d438c849109163b7477984b30792107c9538ef9099616fc2e185c50a66477a954c8a710154a9e25981af013a1e043c287510eae20bc40784d90b32104a952c157013a4a8e3d292a191521e0a94fc5d30b7d4a7638d82a925370ef41d148218f5222144105299813a4a3e92a87b2a5071c6c38c924b80e205a23acd2651d4a1d6400c801b00b20284055923b1afa4a247138e4924964a3a3acd2651d4a1c6c94192891c921d6475f83b907420c2419183211c163a340f18243049a08747388d7d0f8600d409b8751252f1dac03152898e360eec1d14759a4ca3a943ac82771ce209e46d6804f00de4a0c38d87191c92497c1238d7d251e05bc048924702d20c2419183211c4e382c74680d303c64a22947c71b074e0e8c19183210752382c746813703c64a3a941c75924ca3a9438d80a3014e0acc1548e8d1d7e078c13b82791ce236b4027809102de4a0c1d083a9077639249499295848e35f2949d28f027204dc6ee8e0b25230364095528fa4be070c3d987b70ea21d5c3c087c30ede027410f840d00d14a0e05180a724ca3a943ac82a91d7e09dc73882791b5a013c04882b31d1a078c18483231c16091c6be928d1c9206040c69282a51b08743e187510ed6497c9448137251700040315289826e0484943c21d250b1e6444287c8a507389c06981ab1bba091c6be813500664a06090927f80c61e5493ec8a70ed549ee3da88a90f1d49e602291f8a4ef0eec7245275915e2232932c71b00e64992939c1e324e3499c10e526f8eae49b63c2809ca4d7122c23751ff80ea47fa934c75d0f95499e3e5809d0eba1e2292ec71b0e324972932c2af04dd498e38d832324c30eec1d0525f8e361c640d181a51c4e382c038925ca49f0e8c921c337074d2ac60f1821c8eb31c6c38c924307420ea4923924f014e02bc15982a9055e3a3475f8ea503c61d6415f87d90ea21f3c12e925f1df216fc9308e2702a2068c0a28e4903a22ac2930c71b0e3205a40b681d101c239240d28e0aa4bf1c6c38c81b3035e382c713925d81c205b23acc3a90e321d6472492531de6475477c84bf24b70afc92cc09d24af1f6492ac8a70f01494e15f87d924a31d443c084b301391d6638d8719057e1f643ef87510eb21e043dc809d097e3be42df85c5038e05bc92581691c4d493e921924d8e360e9a925c16f02e205cc6ee8dad2493013404852478e36491605183a6a4870cec91e52418a5e043a91ed23d247f1cec3fb523d96ba1cf45ac523b8e361c6491cc07102d91fde3a18b5a8ed31da43fb5235a46a1fe2911c3770b2a488a91bc14d02f11f9e45587e68fe322bc3f85235915e1f92919c4ff0a4148c608f831691232244362483d913e20f23d0c11f0ec715c44278763108e14fa3b3c7670f41213641c8849915e21323b2c8490ade1d94428522f907221164578844a45b0bd43f6876710821482915c2f50f5f1ebc3f4c89f0fd148a62808570a44f15442e141cf804e00a42f840898b2a02240e7819ca44b07c4158826ca4470734044819ca4431c0490fc11f0a7d472e36c86cb239548761bb872ea4370abc1355219855a09b227cc5910cf20fcc25144ef89de029427c521789fa147a90ac01300520ff2909c363241601cc0f582af04d90a260f5828904d54846001821f241f0b0c906c7c3114e1f621b3c71b06de0d9a905c71b06cd48261ba872ea40f016405d806ca40b2044901c8850f31480605480ad005947fe2658472a3fb0c1408451fb8e2e159a8fcc059018647de221806ca3eb02ec0ea51f3899e02c28f8c58d095147be26385baa3db12c426e51eb817647a602c843d00d9215e4538856a3cf163425651e58baa478e26384f6a3c31c6c62251df882613648eec80b23b7229c41751d985561a7a8ebcd6d0ada35d210ac07507a608528eac5d523a7131c2df443980b202fc21c806c842b121c262846a840f0854103802ca3a316548e7c37d0e5d473636d86cd23970ddc8e4c5950e5d471e0f6826a8ceb114c33a51c5913a219e4558866a387163439751c188a615d2276c4e509da02c2456c8af115946fe285850d005946f616f8381069d46ee0f682ad0459) (ReplayFast.packedGroup 6 0x16fc58a439ba562051493192c90da21b6432292fd24ba05241cd9319169a09e46c38da50d5a109c99f93211a810e6e97e871923aa2c5413c839b14112c566c88d871b4e2b86998931094131c6c38c8b43162a2d2c5a88685262d051696486d10db2191497e81490e3205149978e731c26357426092ff1b2a00c499d842708463a6c74a82151d2e2b8406191d507364ccc74e856d14112b866ca8e130e421c7c38c819d1c6205cc9a48ae908a62b821cdd2fd00b61c8438f85db03b6075c1cd9291033d4d260d18173268f027403f93378f02229c3bb52ffa5fe05149978d5d00de4cdc21384231d363a5405c849900a2025297fc14525924cbc6ae8149098239cc93192fd0e421c7c38e92b10536082c0379337009e109c2118e9b1d2a02e424c9333080a024c057852f09e2176c0cd4145a4c6016c38d814500e60abc137827325620054059806c828b498c96486d10db2191497e814924ba39cc70984c125fe02fc9908145267d4d1613e82c2a68701bc0228090828b1a9c750824b1ca2077c10f87c70eae1e149a0814515d21a145764145828a02729a0c71b187e1a1461d533f8e361c6467f8c3d029a2baa990c05b00da4c7e390871f008a011c0cf52ff8292130493192c90da21b64322805b24ba1c6c38c8e9b0d5a33fc61e8c9b262e107c05192ff1d29498e96486d10db2191497e814924ba1c8438f871b0e32107499092b124ca4c7c6ca8e731c26130499d8d5d08863a6c3568cff187a0534575926303394cee01892cd00ce087c3b5800b0ea2202c20a531fa5fa4c84958841d25921b4436c86450292497498f933b267b09e45a6cb4b16a21a145a6533b9b22350498884c125994c8620e92c90da21b6432292fd24ba0524990933726324cec935c4c524d54cee260875ca61f1d5c0a8926c8ebb4cec98887cb259a1d746b68813261d4cee38d87191c2239fc33683cd187633f420a8151267320543b0c09d0ec21e2a966c7c30f961d443ae876b10264b3299bd2c9265e01bc36886d90c8a4bf40a4925d1ce63574260932b01724ccc057926b1d2e0f3420a880b10261d443ae876b0f96019c99ac003043d4cce97e8e1300b61c6c1d380b10612131c1108e9d26631f1c0d7926ea65f1c6c157932d86460e9a995c71b0e32384c74d8d5d09821ab467f8c3d02a24ca604e87810f0a1d443ab876b101e4b369668066a643107496486d10db2191497e814924ba1c6c38c931f08864c846958cff187a34cc347843d262e0abc7098e9502a20f24993c09d082a1e14992c899101d4c5e97e871b07460e9c1d48309058e1f643a887810f8602741109316a6470a2c13753218d5a1a9c2238eeea63f10742219318a63b1f2c42e8812a6331b4436c8645262a4c6498887c30f8e1d443ab87d90f0a4c6c3568e1f1dd613040d7809ca6371c6c6958c3d04b20b0a98cc71b1d06384474284b70d5a06bc6958c3d013a09643c492d105854c5638d8719262a12dc3568d2b19fe30f412c82c30fb21d443c087c3013a4c4498bc1511c214c5638c8e83262213043e5875d1026105420c83cd0a663b8426585c2a6270774139531183c6087a987c3cd08294c362e18533261718a4984c3cd08354c1e23a8094a4d701bc38c926aa5ef06340ea52c784b230f2930c3cd0a76106a92ed2f700de4b2473a8149249e3a4495b80af24ba4b1c930525d83c6497498252f99a0e1a1c681525da5fa385426087c70eae1e1404e925d035e38d497c8eb6a49f1c6c157924ea5e3009c139526189821c6c04e87850eae1f1c97d830924c20e9c1578e9103c6087c30f8ebb0492094497852fb8e36087455881dd1d220abc13952618e360c2493052c780de497496392bf1c694bde0a484c1259239d438d8719256236649328e9125ee0e84983809d074e029c057925d1c6a4bec6fa92c703664a0c75b81d10b7d4bee0f1871925fa38540d786291d6e087c8ea92fb1d6549760d181a51c2a49746fa530783c61e143ab87c7260b18a410f52ff809601b297bd2c902924bfc7598e752562499474881e3061208743e387570f0a130497b809ca607030c980c5db03b54bde38c92f725fa38540d781a31d6e475471a52ff9cea4ac49328e9103c60c2410e87c70eae1e146cc84b7013a4bdc97e8e15035e068c75b92fb1c694bf6038925ca5f712dc3e28755103a4be42658eaf0cda11e41e6845ea5f31c6494f52f78e3637d419b81a503660e8c71a8eb701464bd62e981daa5e72d345a9868b16b54bc671a8e551ac24b046fa52ef8192034c91d8e12a5db018c0008120a5a712dc96952d5a5aa12dc6b852eb80fa0afc974c77925cf22a43ed52e580ea131405852e3a5ba027296cd2d901394b8644c8796a5bf320463c868b18e94b763cb92db91321e1296cc78725af480c09052d59ae24b4e04e86ad0f120b14968c75d0fc14b3e0d581af1c094b360028414a59719b46ff52c985661c6c93b52c79c2a06ac6fa52c59c2606ac6f8524980de063492452c3914e1e52960c035026e4af603192b3813a495692a876a8f5322143d44e5d9cba108c6aa47598e364b020a4c7210e3a1c6c3ac92b300de052492f82b3257a0a6c960c1ed04e54af692f92958e360ee419083a0a4bf05247388e8d03be1d6413a87210e3a1c6c94a925f1c924a7475f829b055e0e9c1d192ab86120ea495d52958eb2)) (q (ReplayFast.packedGroup 6 0x11ca6cfc0750e3249ac26282151b3e11bc13e8d2b88ea02025a5c7191bfe37a46a481df098218a410f92cd084e108c70182151bf52a6e13b8b508eab4b2492e81451b562a6c92682550da21c6c1d0830902921c8438e87190db24b1403a86450eaa4d2c987824925120a6c72680af04ee11cc5a58029263248ec7084755a5921b4436c814924ba36ac38d8a9b07420c240a2924d0c8a078c55887c50eaa1f4412f936b057a18a469552c58db21b4473f81e315621f143aa87d104be09dc73082490c7a4d5c773524d8e364b149268e96a58b1c6c1d0830902921c6403a92ef015e0abc2398e7300521304314923b04424b1493352ef8e360e8a926c2af07452a6e0a2871b25de2a6c9ac8df095374bbc6d592c902921c6c36c86d126ba191454d93591ce52a6e38c8075066e0eec92680af055e11cc71883c7098218a40d28bed1536047c9b0d33908354d7638d8e9726b30abc92152ef828a497496481490db21b441dd930f0c7a4d2c9ac92ef26cd4d2e74486a70c3a34aa987c14502924b249878ded1c5e1304997530fa4ba09240a2814925924d2c13b8de926d24bbe0d284c126c136ae0a492ef0cda4d7498784bd24ba4b249b081a503564d2c13b827926d20eec6d582491c1e4afc6c64dab8db21b4431e936b057a34ac30f8dab257e38929b5cc7325be1a1c63e5369a6ce0924715534b83c61c6c9a553678db21b4431e93571c8d4d8638d809d0f021e143a887570fb21f1c558830907420ea435582c6a5df4d749878149097a4d8493292ef1c62069404e87850eae1f1c9b18d5d04a2091c7508e510c3e4d960ef821ea6c7069404e87850eae1f1c3c087510ed64b0409b8e5100c609240018ea10c3e087a977c14924ba051425e930f26ba4d849b1926525de4b2438d86d90da24a241dd80a3015e0e8418481d502de4d9495f817f1b2a370c13e8e510492091c31e8ea11aba1a9c30f813515394d9638c92c51c2602743c187850eaa1d5c3d2879702ae049c2b685330b863a729b1d26526ca069496293631c614d96946925903be1a9c72882491d414d8e932923b01b6370c941816f0e360eec95f83a11b2a0c2401c807d0eee1de43a887550f861f6c11082c30d061a1c5ab5361a6ba052425e814524ba1c8438e827525624d8414d82491d421a9c92c81a5258a4afc7185361a56201bc13a935d261e052425e925d0e360abc1399289004e077491d928d26bf06940d58e0ca6bb4c3c0a484bd028a4974964871b26ba37c403982af04de09cc9448275004e07746f2923b1bc2068c946535d8e421c7412a866d03c64d641248de9053609dc5a8825f16ae1a1c9adc7d125ce0b0a9acc6d90da218f470493578d4e187c695535584ee36329a9c047240d4d465fb8bf30d0e2fb29a6c03300c54c3e0a492c924ba05149878e730cda1c8438e934d1c5e0eec9a882490536393413b8b570e822c8a9a8c6d90da218f474486a71a721d0496f534d82924b2492e8145261e39cc3368ded097a06949978e890d4e496413b8e4d048e356409b8a9ea65f069412882491ab24b04726530f9bda12f438d8073055e09bc1398275004e080491d8e4d1c2206ac9448e2f2582356492c82510d4e3a220a2d32f02890b063148e7e828b051497e814924ba4b2498782c125f24d3473f84c126321a0c345933ca69f22a43bc533d8e361c646858c4904b2054492cd25905854c66964925d02921874744934f02924b2438c84c124ba4c6416187d90ea24cf4681534f8d5a1a1c741926b2562364413c8b56a69b05143148148a697097c3e787d10ea21d543ec87c515620c241d083a9057d4cc61848ab085834bf40a292c902920b0497cc6291c210b060a4930f028a497496492f90d5619b438c861d1d12340c355866d097a4c6499e87510fb24cc4160533d8f021f3c130933382a2027298cc2770492393297cc149261e19b425e814524ba078c97c93190ea21f6435582c726631d0469c53198f021f3c04e815104c54c5e39d8c42a5f31c6497c52758d8a49d4432530f828a052496493078c5239ca96dc6870d06341a963c0b924c7013c0484b5183c64c44504c25f0f8a1a2645487d087374b6c3e34145a5fa052492e92c90db21b443228145073628245a1827704ea1c6435686a7268209646978cfd16a21a2405c926b24c602740a892919c1e0924712526380de1e0c3c287550eae20743e393111cfe39341e6845f009e4c1a5a8ce831c3e4c44260930f0f8d2d0e38d92c71a5528261cd814525921b4436c864525fa052492e8a091c22078c98887c30f8a1d443aa87d90fa2097c3368e1b24d6387c356931a94130514504839b25921b4436c86450292497438c8b511686498c94886ad26823a0c0f1931109821f143aa928d0fa2054412f92ff8d0a3402948c06f0e361c6499f8d2b19fe30f4699808f0d1e11bc0579316a4c71c6c38c8ee1098239fc35681e3251a33fc0a88c3c96a305141cd92c90da21b64322814924ba49ac2608b431cfe078c98887c50eaa1f4412f825d162a1c643428d0102a24a325a1c66d0d5634aa58ace7f241e4c42504d2c90da21b643228b4d02910e6e0a292c90da21b6432292fd02924974958839b09824cf46c88d871b124c440d192668737052426092b1028a4b2436886d90c8a4bf40a4925d0e361c641cd80a3014a0e8c50481d304f2) (q (ReplayFast.packedGroup 6 0x22643e393110c36187c34c8e2685c71d0c69c40fba56e03ec3c7835305c63aa41218e590e824dda171c0fb0f1e385c97e8df704ea335474982e30ff222bc3f2827704f236749b88dcb01961e345b0c2dd05e503ee3c782e30ff222bc3f282df16c20c24728827519aa3a4c07d827704f63aa46ce824d1aca02dc97e8df700e21c6438d816d257e006c0148e37034a4b0425780b108e60aac9b7cec3097a3b3a66ac0710e36335207dc07104ea1c6c72c82f3048e090c6b28ea901f6367413c8e9326bf07ac13840fba6e64bf46fb93711b96032c09a934d26be03ea728c71b15452d86184878f0e36385c551d36d074d1e3e13a871b15461e3c184838d0702290451f8c7d16c2384c138802703da3844187812b1bc12d86520837f04ea1c6c97e8c7b067a2e8c5b08cd584e22dbe013923a96c31b2436c871d1be2394418781fb1ce6348c11f861285c70b8c551835505be0b741a9838516c22dbc19a8bba954709d49ba8aa319aa0e149bc936f046209241218d4d1c22389470a8ab104f21f2c3e18d8710ba229c037804f0ee61f6416386b31c3e02e404a84991c324dee217803700cd4de670782771c2a4dde36486d90e3a093c309937717762f940fd8b60a6ef0cdc19a8b6f03f631b266ac6c90db21c745fb8cd51c1e09dc70a824f066a2e8c30981fb1a45335612183371c2a31f415e8d3895474dd41bf82750e421b2436c871d06120e341c08a41147e31f49bb82310492090c19e8e111c2a0f145d18aa3061e09e46f08d87025602d40279249004e02546d9821701ee18441f98cd4a6ef1b2436c871d1c1e0cf413b8ba31c2a07ec691824f0c254dd61bf878f071a0e0463e8c7b26e939b60fd86551cd94dd6551833d17464bf403887210d921c6436c871d0e3605b406d8d15078a093c3098d2303f636ec7154d1584aa0f0c95f8b431b3209ec72a4c7b80e21c8438c871b04860d0c1e28d3b02d207443a28d148f1f0d4c1c283530f1e2eec1a1873b17e91e3e19b833b0e7631ea1a9cbf7066e0cec63e87471a750b8e1a8835305c60b7c16e878d8f1e4adc3c6536f849a091c70a82771c1d1e3613a8e171aca4bf46fb936f1b3a02cc9a193710302372c71b813325fa37dc0599343030238dc0d293711b9604843ca8799114e22143c687c901f62ac401f8e79046639629b7c27b04f239641228ea88f1f1c6438d936f1c2e01c497e8df702da036c6e5813526e6018c3b5876d114e22a43e1878f156239e407d8d9d04f609e472c822f1d5103ee03887190e364dc46e580fb02de05a29b8c0710e321c6c9b8537380e21c6438d8031006636746e5937181b6061c0b5536f8e364db41d18b61866e0cf45b052b7a56e4db615b82a902894dae16f838d06a1492605a9248a6d304dc09a8db7257e36029b3c2b726c7132434e535f8f1e22a43b6535d9c2619b470d51d7a3ae35329acc4cf0d394d5e26480b0a6ab39cc110821d0c42077c750824b1ca14d2e30d8698a65f133c2df532d879a003298dc71b26594c6606d923a9b7736ec0998de8a61f4bdc15b92b6a5e7016c97952f785760512979c323025537ee16e8dfaa5af4d7c6f081a31bc94b1671881a3034a384c97e8df0a5634b5c3c387c9013a1a44111525d813a4a843e8524f914e1f3a5a1cb4326aa3652926c073055e1c6c137827304ea0774946520f87520b1a72ec629044136ae44c87c6969b37c46e18d5d169704d40904b4384fa09e47284b158f6e1dbe44c876e8eaf19b473f4755826e070a3a8c09d25ba049a1d0c7191685051696481490e361c6436c86d124ba05146d587511cfe37b403a86450982493c739875507420c2458a8e2f251202bc2398029247638440d580d3013a1e143ab8797024e2d0e299853b0b863a1258ac4c1034a4cbc74486a70c3a2d0c92c47558ea24b240a4925d028a493c73984c10da21b643228ded0eaa1c6c1d483bb1c5e0694997925b1d120964353861d18791d463aa8dab028a052492e92c90db21b443a88249048e18f45a58dff1ada3b9c353861f153a04dc71e9289055e3a5c5a18b149697091c12481f50e361c641bf862916962d34958820924d634ac6998cff187a2e74347925905ba05446fdc2f3246a0d426cfc8af0ff134ae35686a71ddd2d2e314924f16961a9c9a082591d412d2e6998a9d16861a3c6ae8df11d424d8c09a84291c62370c99d92890776365405192f68ea31d546d5925d25920524390871d0db21b443a8863d169639b492786a70c3e0a6c7288b4316992d2e36c86c90e3a184c12987211696493c14d8d2b0d4e1a0c7508277169934ae03a92f304ee09f46ca8ea10c5202cc0228d1d012a17dc2488e949697077c1608ee71696087c353920e969709d413b92651d2d1d461288dab0292497496486d90da219143a88e611aaa13043148b4b1cca1ab42138d33193619a439d8d309697355438c926b042a363472e933a8ea305240a28dab16964b240ef8d2b1ada0b042608035043e1f0c9668751084e1dac7708063026e38f41dd93029a5705240a28dab169618a40ef92c90da21b64322821f029213043e187510fb21ddc03a925d0e32367c6fd926b098a08546a0846f1ad209f401e8d2a9bf7052492e8d710d5a0b0c98d827524ca35726cfc7c30ea21ddc3b580750e3200d49668063084e108c09b8d9f1c823b5494483d3015e) (ReplayFast.packedGroup 6 0x1b64368864097db01f40328be58ede1dea5efc7cf01392f5e91d80db03412eee152827294131c6c50447fb91561fea5b3c1a5038604845abd2e10f6d05a639080710e321c6c0b4871f2476036c0d0807725fa4da46d881391bc92d4641b88050efd2d1e42e877c96471cf463e4a3f80de02dc14892628ec31d8441b4a0983da0ab4139475b90ba1d6a4c1ce050e6e382a495c427109f027492a806490774a640e347cf910a1e1a348c8ab109d0e0e3c4809c8597385c97e8df6851722ac41d40fb85ba0bd207ac2dd06a103be07d82cb256e03bc97e80f51bee0e0c71b81a51d521a44390871f0e321c6c0b68169004e00a406d81a105163a4c3e7892b1d9e260c25784bd08e63b0a4c1c09d24b21e0c35388a91d9a1f4411f825f03c639e2495ce371bee1c7c36886db0d3a13242678ec71d9217742a485c90a7633923e7ce930d221c6405784731d861f3c15a8e790f1a2d423e7cea91d9e0ae425e92590d4e08fc766428ba5fa37dc0d287190e363354139828b011e02bc1588e5908de3b3c76184bd24b24b043538d650eb3094476643838d2203d497e8df71d521c6438d816d02d24afc013802901b605bc6ce8dcb007201f43bc87771152229c3c187db0f9e0e0c13980af056211cc1618ecf1d861ab425e8ec7013a47540d98ec887073a4c12f81e303c239e41188e58844f3aa439087190e360ea41e2816d02d24afc06d816f1b3a372c01c92ea81eb4bf434887210e321b64368871d0e360e0c11380f512560f141a1816d02d24afc01381d1053e0a8c13982310492082c05782b10c7a16fc63d87590e320e345eb8bf517be2f945f693510b36192c8dc47598e321c6c8f08c2f188630d461c8c3b0b36192c77b42278d221c8436e86d10e3a0cc4113875904620cdc14d8a3e87071a4439086dd0da21c741d48a3f07060cc41138759168d0e0e1d4871b070503be95b871b1c2e282407783a907072eec73691e081df03ec95b8a09059638540778e13130638440f1825f07061f3a077c72105964adc70b8a0912560f140778e1501f61c641588e2716462d5c5fb838b25a6387c8ea8e210986496a5abc71916ad24ae38d892a941303bc1658e15256e385c07d8309044e384419b8a090562389c5b38e0d034e0eac260925a96cf389c70a871916460eb463e8b57871e1cdc71091d525a6387a591ce271c2a1c6438d91e10e6e38848ea8e1f14e71ab46204a3f8e362c5c5ab83851645282670981e314122ac2077d2b7059603ec51f80ef1c2128fe70b86910e361d644c18a3f162e2d5c1c28337164528fe390871d168d260e70b87210e3a2d1c07a492b9776301a07ac71b1a2a2c5a077c0fb05961a4410c80ef07520cdc1a180f48d231c8438e807300de0a7c49540f58596385407d80f525de1f0c1c1c8a70fb20afa07ac0f505964adc70b80fb0e421c7438d838d061e2d5c51f8d3b1bc204ac01382731c260a6c5a88249041638943258d2281eb0b2c95b8e1701f61c8438e871b162e260c5d88c43061e3784095802704e6384c14d8b510492082c712864b187103be70882cb256e385c07d87210e321c7438d86911c1a0e0c8f08c2f162e2614603838717624bbc3e587c7066a217444c8b6714e61d6c3e982611c2609cc01581dd03d60a8c05a81d5031a023c6d98471183603d40778e1b08a200321c1c6911c1a4adc639805b1c220b2c70a8e1701f62eec1849317070a0e0c52092ef0f9621743c4809d095e02c434e80c31c4e12dc70f52ef8e364bba98bc71b13460afc3ee88990f8e4bbe558821d2626384a348d2b71c220b2c70a8e1701f61c6c0d383ab180e31f415f925b071a1f7425788990f8e088434e86911c4d31ce7088e170dba1b4438d8de106620c3c5dd8bb0968f08c414d42cb81f60b2c1dc80fb05962c269b692ee85970b2c6398e1716120b445dd8b47070a34e436486d90e3a090c127833b1c4a184c69d86551a452d1e639824f168e3892584cc731c2e0b2c5ab8385071a2c8c19b8b0898e70b2c36e86d125fa08dc1988c7317760b4468acb57071a2c225ddcbbb07020e3463e4bbb97ee0e145dd4c73849e3b345a38c6d8e821d2c69c4b478db21b24121871d049e184c5a382370da231b463c86490c8231ca5a3c2d106862d4c5a3865516a90b2e38d8b1705a20b2c6208c0725de345497e871b1882478436486dd0db21b4438e82370486093c1988613176230e41c38ecd0c92190461d4d15a3c21b2436c871d0e36385c1c38bb10486093c19d8e250c26310c32a8c3886a722643e38ab081f70d4c07d8d149cdb0e1c5d84d15a3c21b2436c871d0e36090c127861318721d046038343067a310c5b38e6d18810d4e07d91e10d921b7436c86d10e3a1c6c95b835325fa4c5c7548d15180e0e1c5d88331066a08c411f8b671caa184c0fd8c389a2b09d466a8e9125fa37d475487210e360cdc1e28bb11a2a0c3c1188e74a62f1c6c8f0935f180e0d0c98b535f8e360af462043539c2a03ec95b8e170e3626148f082750e421c641a980a3015e4d7c707827704fa384c6c382710562005471380910e6e38842df8c41057a301c0e883c4a6bf03ec95b8e1506a61c6c4c2827504624d7c70880af1c260ae40f187f984c61f4c44c87c70f1f4c443c6c61b0d2d0d4e38d80fb130a09d41378e1304ee383c11882491c2238940f182630fa6)))) (q (q (ReplayFast.packedGroup 6 0x4c4473e5403835e4f3474a8031097e50029fcc2b1056a0aac0578e971d5e4fe473f53fd897e18849d053f983c61c6c34b861b043e499c3e385a7113231243e987ff04ba0af41c9532da72e0ad405780a70ada06bc38c932d27f211bc2398475078e0f4c3c693fca803108c9e353ff905e136a9fec1af254e3b5425f93fb88464ca29fccee11cfe12d40f193ef8f1a499a9f3c3ad058d4f66069939ea72f4d8c9cb53a78e3601cc139801d27cd4e5e9f5932d27de15b40d7928d27923b8406984b5013a1e043c188a711521dac41787a50fa2055434e8ee101520294213939727b20972996c56d035e1c6499693a700ea133400f8472a7df4d8c9f753f79d5e3a5c1bf87210e3a1c6c06180b91c7a0f149facda1053e4fce13c8b0ea7cf1c8438e871b00e609bc13980b103d64f9a9f7c05b251a4e9c9f593ef0d394fc625a842709be166420c53ef8ada3b840d784b5013a1e1444c880f0f0622a43e887a50f02229c417876b00b602a40528427272e09749ec8155019200249f4c41327bf14cc09653d982de1c7c38e827527b2024404b805109454f6677084b50e3e1c7438d84a91b4201ec610859b09b14e9e0d793df27b14cb677084b527ad4a360a8814d02a64a349d393e9056e4cb476453e99c0a1c6c9968ec9074e0e8c18483a916ce4a2472153e3895e1a729d3c14d02a24e9c9f184d327d20aac15b82b127323a4c25f8ea9006209e48ed807ca7db007c05853e3a74e1c7c38c871d27c601d4266846f08e611d41e383d3095a01dc9f793e9a7d64f8e9d3856d251a054c0a6871b27923b0c15b83a707460c241d48b67251238f29d3c56d0e321c6c1a693e3003a006400f80ab015a09cc9d3528d82a6054438d928d265a3b2415b83a706563a149b182b70e360e9c18483a327c24fac77153e19dd612c49f092731d394f8677584b10e3601cc137924d05a23ada996c71b069a3a7403982b127ca09cc77181dd03d639a401a932d26c63baa996c4b1013a1e0c454875326594a3602d93e30ada05340a88719097e4a3426984c926ce4e649f08ec2a51b05442b6805b27c612fc946871f0e321c749f48075099a11bc2398475078e0f4c256807727da4fbe15b92a727314fb60a8856d097e4fa49f5c4cd0d394fa638d8ec3056e0e9c184832b24e639fa98dc2b70d394a3694693e51d260adc98d528d8e363a5c7618073055e282413783a304e639fc13a81dd251a0b4475753e781720a8a9f2c71b00e60ac4139802b0e32133423953e3869a15b40a681510e3212fc9ec93df09a613249ee8e97279a4f8603a846f006211d49a353df897e15b438f87190e3a4f5c03a84cd08de11cc23a83c707a612b405a92a701620ac474d53d9897e15b438c93d909a613249ee8e971c624f3403a846f006211d49a453dd89924f6e158869ca7b312fc2b6871f0e321c7438d93d700ea1334237847308ea00ac1e383d3095a01dc95393cd056209ca953c427254d4f5e38d8e971dc201cc1588273084e07ac73093c5813a00d49e253d58bb613da9e9cef90a76382a9e8c6db0da2152438c8e931be23a74752853b0e6e338a613c71b184d4f3e6d6926b1de54e667648ec71b3a15b49cc53cd9d3a365474d856d24d63a5a9e5c78b01394e961a6871b27494f26702856d1bfd30c63428c3093071c6438d93c91866056c0698982a7934a8c1a68df11d3a1cdc29d85b0a78f02749e2c781114e4f0e3b58066a78314bc2b353bf88ea11ba9dece3102e2370a9ddc427026a01929dcc47509b14ede09a8122a76b04dc09153b3805e019a9d8c0ef26ba389a9d7cda11b5a15b49d6c66d08c12b8e38c87370ada2b8a9d5c781114e1dac9d4c0370846019a9d3c4731d2d348e2e48d22957b05cc55e53a58cda1ccc62253a3869a0024005815b08b6098a613c53b0e6e309a9d0c42926514e7e29d875096cf04dc5b3539d898212e4774539b8f0202729ccd26b1d854e5e0018066961f0eac1a68b0ea72b384c9c9c1e324cd495e92b82c6a7230d34614538f8e323a4c74b87370ada34029c6ce7d1b2200dc0b9807ea71718a498843af8e6e0d341d78392a4cf499c10f538990ba1f2c10f488f9156223c362538780fa2d1e5a387ca97bb1c6438d8bdd07020e1c6194bb98e321c6c5dc8c67071a300a8fec05323f94e161a68390a7071dbc3ee53818ba23b1a9bfc13700d14df629985c50b794de601a8062a6ef04dc3cd53758c361a829b8cea518fa39c29afc3ab058d4bb62e484de8f371e6c42e87cb043a001c00192808f371dcc3cd92ec87370e6c1104bdd8e321c6c5ee8385175d4a3e04e928f03914cde25d809c8f333aa41878df48d1b069494187210e321c6c038816d01b61c7c0db81a1016e03240b781e302421e543cc88a7110a1ecc3c387c9038a027411185c50e321c6c038816d003612bc34680b10b7e0aac25f8ef8a62f4b843d352a1801a02749508752a5df1e2412e87d590ba1f52956c71b1caa3a4403992aca5474a8c7134c7d83d631f2969c05b0a8e04b2951c34d1d494a661528e72a4c703649794815900a205292ac06f0e360a1c13751e185561a728edd337013939b63c1809c9b670d3404e92a302a9348e04e84df23b61e020b5c071019205aa68ace91069a3aa2672c073141131f638d8073050a09c263dcb15038531ce39d8d2698732fbc1c68d32986b) (q (ReplayFast.packedGroup 6 0x30dc9358215098a11bc2398475003e0f1c0589405018618a49c68e2ea54f12fc0d78627013a1e1444c880f0f02229c41792a70c521aa49f852a78c4e39d4356933d1a71344e3e3880f00ea1c642cd83af186e0854262846f08e6007c1e380b1280a13ac34586871a252bce0a784bf035e0d2c4c68627013a1e1444c87c7101e1e04453882f075a224c61b83af035e0274579926f8e3639e4767c3b907452bce3c4885d110e18a45794c3f86120e9a449c0750e32224a61bc71b1d063b1c0f18629074e0c24111498d829e1b441d686d90c8a0d2c0d7871b069a2634576c737282d2ba6a0a8c44895b0f4c05b84ac931b3a340f186d10e321b643228075097e02743c087830f0a229c45488990ed620bc3e8880f04ba263475f856b04f20f4c6d6849108e1263638c8075097e188c1d78ef31127131406293ed08e50ebe21383ae8c471c6c61f8621049e3bf21d7c0750e32168c2cd841309b20f1c23a8470869712fc0d7871b06960ebc6728e9305660e9c184832b27b237c21d7c14f0696189c1d68075097e06bc38c83af0c4602bc15784731cf20f4c31493fb1d81188e1d7814f0696189c1d6871900ea1c6c139802b08e211d423984c504de09d436886d90c8a12fc0d7809d0f02229c3bb882f28264fdc248808f0c46166c449933f09ba18a474148938d0a1a1c9a0814d15d1189e0a48ece875f0d2c0a784bf035e3a947398e930c4e49bc1d74627875a01d438c80af08de11cc23a83c707a64a9ca0143af8f8e1c6c1d383091cb90d2e1d68075097e06bc38c834b015e11cc1e983af19ca3a5401b9400875f0eb403a8719069602bc239802b0e360ebc152827104ea053c3688719075a1b64322807508e60f4c23784bf035e1c6c04e8781114e1dac2b587370c4649aca0b809d0f02229c3bb80750e3211bc23a814d010636446cc86291319188e38f871d0e3612b4047941915d915ae9d48edc875f053c61b8ea486970eb40a784bf035e1c641d78ce5013a0d2c10a93ab1d290d2e2b5856d19ca3a6c75287370e360d2ca0794111d210d2e6728e9b097e06bc04e878910ba221c752873706962bcc31186270c3a1b147508893111621fc11d8e910d5a19dc69c4af38d521a521d7c14f0da21c641d686d90c8a01d425f81af0e3602743c088a70eee0ebc39b8c3704de09cc015847308e213145799419829a505e6228c3f282b1a0c624541380620202579c47504ea02743c088a70eee1b4436c864501064fdc0478aed95ee2bcc3418aeca7ef36946c8842727cf18a49944c378e6e053c25f81af013a1e2442e88870f02229c3bb86d10e320eb436c864500ea1c6c7398629187e1a540a686a91d364f342628031277e01fa1d7c0750e321c6c752826f04e609d401581eb08e239c423a91df006a02046d643ad8ada0ebca0a856d186e3a5c1d7814f1dd212fc0d7834d0e6e4f9c1538eaf013a1e1c4428801075a0e4a9f3c14f0ada3ba439b8c371d2e0d349f3532d8a6604c261bc14f097e06bc1d7856d054a3abc0538a091dd20abc76187370582263604e878910ba221c3558694875f30dc0a7856d1dd212fc0d7932d1d2e504c4c68ec3013a1e143c38899110a1f1c40092c9075d263674b871b069a1cdc4c7898d016203149fb5413897e06bc04e814f0ada4cb474b8c370e361e1444c87c728263b0c1d3830915624b2473f54138f0e221440080a51dd206bc1a6873707260ea4a098eaf07564c0471e5413a7ce3ba4a07c71b188a1b643688c4904761a0c31d8c3ea7cf4f9c774532d829e15b477484bf035e503a61bc14f0ada30dc9968e97282650569b68ec2a82715b47708ee90e360d3439b9415054e504aa0ac56d1dd21cdc1a693e78db21b4438d8645058230fa996c4bf035e3b8404e8781114e1f6477482af054a3b0c75786ad27cd30de2b6814f1dd212fc0d7932d281e3a5c04e87850f0e226444287c710020ebc02e8c3725923b0a61bcee11dd21c6c1a68737131e02c461b80c128273abca08c6ad189130de770871f0e36177471e85c9186d0ebe38d8e7f075e3b0c998d331074d0ebe0d7871b069a1cdc1d7898f131a0e4c71e80b101820eb4757540f8e3601cc50482731cfe07741609266a65b053c268528d84763b9a0a7c719251a4cb40a78075099a4f942398e9d07a63b6401b8423281e3bac9358da727d60aac15a8eb71d0a09e40f1825d0fa7019c3b787d2a81f12cc34e82b71d921fe60d693c6829f4cb49468ee3029e1324a0782b5056e0ac47428ec91d3a078c0d6941108b21fe2a08c4c927dd503e9b1814ea81b12e49d0414fa65a3b8c77584b1029e02bc15a82b705623a147648e9d03c606b49f7540b8fb24f9a0a7c14f0d39502625883cd27c3109c20a414fa65a3b8c77584b10e3602a41e6842728123b241d38309029e3a749f092cf06563a149fccab126964b329f0c427265a3b8c1e684b127f23b8c2589338829f1c6c1d38309074628241398e8503ba07ac734803500ce1dac453874f001a053c9f05409884e0f3425881ad013a1e1444c880f27f34d2c20a53978e3609cc0f593c51cd14cb638c81af0ada4e5c05380af056a0adc158932d27f23a4c761846f090e11cc1e39408a7f34cb4269939705620ad405780a70ada06bc946871927f211bc2438473078e500ca04c6970c36501e25f926f280b203c3e384150846) (ReplayFast.packedGroup 6 0xd340a7871927464fec9c693f10b7e0aac9cc53fb8e32109c9be841308a614cc13185c303c6133c74653f18e324e342e185bf0a66106c30d86a127331744779538d898e133c779537d8e32109c209937d09b139f60d6814f0e321c6c9cc8075099611bc239847500560f4c73e8ac527ca09c413a84c109663b749e7856b006e2f940404ac580ea1c64265847307a616fc237837f02861c8438f8e95098212cc2118ea51d3649ac9f591d509ce36540ce82ab1c620f140b98e9107562b1273ec7190996170c299807508e60f4c1e3938d14124f9404e87810f0a229c44c876b101e15ac209841b084618a473e538d8e32132c03a8473078e4ce49c65399829e4e649ce93f1035a053c04e87810f0a229c44c882f101e4fec6728e9719ca1c641e6938d098e501474d8e910d5a109c26f937d08254e3638c85c30b7e14cc20984272719501667284c71d36502430e823b1d414fee9f8814f27f601cc0d6809d0f0a22643e3880f0e36500c73f82c1043e08840ee800b06120c3c139841b1bfe02ac9965403813a1e1444c880f0e320f346c69241015e170c2df85330826109ca00c5d11d054906039878311521d4c3c088a70f761dac38d826f04e609d400a802703ba07ac7268035001a07f403380cd05e2108c6df92411cf936361e68073013a1e1444c880f0e321c6c314841b0a66170c057827307270774933414b80e61c6c1528c7d09d209bc139827503ba02743c188a90ea61e044538777072600d492a8e7f1b220f340a543938f0622a43a98781114e1ddc73083931b19052e0a5807ca7f706b404e87851132203c74b8e7327ef1c641e68629083650242998e9b098e170a9f8c14f27323ba49ce8ea5035a02743c08785114e22643b5880f26454fb62998750a6471c641e69323084e3bcc9ecc4c727af17442df532380e61c6438d841300ce14cc01880350b8636b473880af26454dc63c288990f8e3a940398a091d1a1c6c9b882a503be09cc10e801d004e0c24187812b1c154ee615a869ca7334ea49cc53ab861e1e6a9d4c4b909663a5c9ee8ee0a73306b404e87851132203c38c84cf0b8614cc2df8623079a106c209861b084e1a84158938d8ba23a6a311ce9727ba4f5a228c4cf23c10eb6069834b861e1d420a7c14f06960eb42288ed91d92188c0d18e43253a0512311cef90c4613040f192558c52499a76cc1ad069a3be476c8719098201d404e8781114e1ddc92a8eb726524cfc775926b098a1a4c6d3533f8e361ab4624933d8d16310292aced91df2130404e8781114e1e1444c880f0f8e49543c188a90fa220bc15388931dd64cf49f0861d04763bda99ec0750e320f1c005847104c611d4a07868509b5495677c84c10db21b4438d8e850c8a078c314822313021064184830f0a6604c47024451829e0d2c77c83ad098201d474e8a091d0a18a42288ec9035a4ca476cc7190846109c76c82151dd5344e3438c40986f19144c6c629187513a61529254875b053c1a58ef91dc612f41d68ec909d2188e9648e8489d3053c1a584511d3a051438d82a9253a0e9c7218309034649ca228c71b00e6282415792651d0a09cc1d383a304ea077418483a9043a1f2c3e1885d114e1e243ec809d057e068c75b929d1c850eb60a7834b1df20eb467293a51d390eb60a7834b1df212f40d6809d0f0622a43e88e85075a3a74336834d03c6098a1d6c34b029e3be425e81ad013a0eb475b86ab013a1e04453940a875b01cc3c188a90ea61e04453877706961c6c152925504de09cc6d3827503ba0e4e018941300fa11440a5c14b00190d2e1a5814f075a188c1c9862700ea12fc0d78719013a1e043c28789114e226442e8777105e203c44384e925923aa41d78ec7186e4e62349c27913190ebe1d786ad072a1a4a274c14f097e0d2c1d68623072613a4313439580ea1c642138ae90d060e52574c42700ea1c6499e44e9854e224c0d784e9252a3b1a274c09d0f02229c41787851132203c03a8719084e1aa41cac4df09b6166423a8413078e11c21c9c1af069a01d438c8395015e11cc1e983c7054e095425f87210e3a1c6c04e8d130f021e143c387890e6e229c44c888510ba20bc4078801110e4cfc1c9938d24d60a7c58d84e90e362ba2274c695082a0af42118eac872b017412a871900ea12fc390871d0e3602743c087850f0e229c44c8885105e203c40083951a261cdc1c9933f271a49ac10a84c5053e11bc0588c49163613a415e8ead084630529c6c71b1d66312411f8d2aa67f1c6c622871900ea12fc6248683084e4cf69f08419078e1664953d3b908e1344e25f809d0f0a22644078781114e20bc3bb871b1d7e344c1d78c490d6608fc77e4d1380ea1c649e78ef3186f09e4262898da77e504a1cac3950e6e503a1cac893097e02743c3888510021e1444c880f0f02229c417876b00ba3bcc1d78427072a0c244c6861b045a07a47388aed806a019a4c6c4272651188e0a783ad06962634311862700ea1c64057847307a60f1c25f81af013a1e04453876b280e18a49d48e7c8c4701d438c80af08e60f4c1e38255097e06bc1bf834d0572027436886d90c8a1c6c57687851132203c36886d90c8a12fc7468edd0c46108c2d1841295e7224c94e8e40931b0d2c0a7898d0c4e1c641d68075097e06bc04e87810f0a229c44c8777105e1f1c5798d13254e))) (q (ReplayFast.packedGroup 6 0x2af2579c469029e1c640a585bf04c24c6c9c04ac3813a1e043c288a711321dac40793fb08252af676391d51c6d11a60a38719029e052c2df85c50b8614cc13084b3084e11a49dc862725923aa435684df106620dc44c8805101e1e2c20c809d02a24cfa234c4270966051c38c814f029616fc2e285c30a6609844c68627157a054404e86a908d12af636886d90c8a4cac61d498d884e12cc34e82b705623a4c73c81e3131a104c1e383cd1a263b0a4c6c81310ba1f2c3c6821e828f08dc0a3475d86560e9a0a9c61b0eb9051e0a58261029e478431384c102a630fc40788990f0a02740d18147131a38f471b82a915e5263638c91d5253a3b1a0a3c2610296478431384c102a6053c61f880f11321e1404e814702a2068c40588a70eee050c390871f0e321c6c225898d1cfa01dc018807f08a62af456191d5033930fe26087190b8614cc2df8c3f078e0f3468982c1280a1062689c719188301d42394c3f89821c642e185330b7e106c314940082a709840a591e10c4e130438c814f0b7e17142e18533084e054c2348c3f0c5239e494e809d034638ba61fc14b029e1c642e185330b7e171413091e10c4e109c0a9846909821b4436c8645266630ee26093410ebb10648ee84de88d3130438c87810f0a229c44c882f101e1364209841908ea0f1c23482c082a7109c130814b23c2189c26086d10db2191438c814f0b7e17142e18533079a104c405880f114e2264417878509be136422993330e3631143438c1a829709840a784cf098e052c7638145015e1c6c130814f098e052c7678ec6829709840a784cf0c4e132c257871b084e052c0a9875d25923b0c754866d0d5a310469c8151013a1e04453882f181f1cfc26f475d829e133c263815304c2189c0a58427099612bc0a186d90da21c6c322875d0cda1aa404e81511836344c622475d9d5e0b0498a46a98f0a22644078781114e20bc2138719079a502420986290a6639d42de86ad27e1054e130814f09961d740a992951d85054e0a98261029e133c313814b0e3619b46228c3b0e36109c60786d90da2199431d41538eba053c26580af04c21c6c0a681530d523b0c1d383a3253a0c2419583a91c7a2d9c6ff46a9895e09840a784cf0c4e054404e87851132203c3c088a7105e109c38c83cd082614cc2de85c50d52137a3aec261029e133c313814b084e132c257814300be1b643688645187e49bc160875ca4df053c26786d10db2191413086270e3619b46228c3b9a2630ea61fc261029e133c313814b099612bc057871b02a202743c28899101e1f1c93781e30c5250241118c3f1d85052e130814b19ca4b24749414b829e133c263814b084e098431384cb095e02bc05481430db21b4438d8645183209bc13a92c502a2306c995c629267e39d260dc71b18354b16a018eaf187b1ab492c4c1980be3a4473986292655052e130814b19ca4a54749414b84c2053c26786270996131c25786d90da21914a038c211832052c2748e931ce64a749fb92c52671052e1308d9d02964a740d18d8898331c7c38e807708f212a460c4c218e360b0460dd3411879306638d8c1b18421a2c60c540784c2053c25780af0e3605440a69407279e052c2748ecf1d25052e130814f099e189c26584af02963652a03c261029e133c31384cb095e052c74b53cf80620f3423c807f0ef61de444c88a9101e20c49be53b380ba0a9c058498d8e321b64368871b23c2191494691d51c7a3924717866d13194a367708ef30cda2af28efc7191c6a47547594e7d8e3239f48ea8e3109d2362273ecda509d23a6a55ec6d90da21c6c61b8e8284c34a340a78261099639f41a684c109662af49dc8ed580ea1c64265847307a60f1c014801f0b7e17447418ed503c600dc21180670ed6229c3a787c3001a2ac406983090256380a55ec0750e32053c265847307a616fc23781430e421c7c38d8edd23be4f3c779842323aa139c724819d15794a3638c814f04c2132c2df85c30a6601d423983d3078e11bc23a81ad013a1e043c288a7113220bc407937d0826108c2e88ed484c3053c60a82609da30eac6034c158e3212bc2df84b909664eca1d6c1ad0759098673e81ad013a1e1444c880f0f0622a43e88781114e20bc1a6814f0e321c6c13093a5251a170c2df85330b8a5014209841900160f2430e82631da21ccc7738683182a137c21b8ee0a80b109c9d9c5d11dc14a3673e8261274a4ecc1a6814f0e36131c770928d1d5e1ab43998c48a51b109c0d6809d0f0a22644078781114e1dac9fd93e10c3a4a329fdc00500cd4fc62e284dea767098473e81ad274a39fc4c2c2c1272509860a7898504c23ba49d1c4cf2771098673e81ad013a1e1444c880f0f0622a43e887a5029e1c649d18261015e0ad42e185bf0a66104c2139398930b261473e81ad013a1e1444c87c7029e4ecc7748e7f099e1e3a9d9ce7d035a02743c28899101e1e0c45487d10f4a1e04453882f069a09541bf814f0e324e8c9fd938d27e2170c15c85330f1a106a4c2c14f280a0a9c13093591dd1098673e81ad013a1e1444c880f0f0622a43e887a50f02229c417876b069a053c38c871b27464fc4213937d082611d422984790a664ecc4c282610b8609d405284cf012a36b2a02c14f280a114477454059cfa06b404e87851132203c3c188a90fa21e943c088a7105e) (q (ReplayFast.packedGroup 6 0x1b6436893910c8a1aa40d6862718421ab460c8ea898431c646858d030d1633fa60cce7525f618a496646a9837a4e440a281bd2722306412a809d0da21b643228427258a4a8c7428e791d1a132c1a686a918414b1612a8147254639e49be8e8ca54702743c188a90f4a1e04453876b028e050c93780670c52000431392a302b54ab6754937d1d7d306638e8721037a02bc054871b0286134c2139391183209bc13981eb054609d4015809d0f021e1445388990ed620bc40792ad275a134496293231dd14eb6213871908e211d424884db0d5a15aa60cc6d10db2191460c8ea4a55b39d49568ebf2733077c92a5391815e109c0de871b099e4e440d78a131d0a3adc1d183a707520c249cc93f91d394e6605780a90e3609cc13792bb83ba09d495d5391a72202bc38d8a11074e0c24266809d0f0a22643e38ecf156239fa9c8ca11037a02bc054871b084e0e8c1d4939104de09d404e878511321f1c92d92fb815e1c6c1d3830901524bec73a53978b8e137a508c4cd015e284404e53919ce64d2c937537d8e321c6c1a6873718654dc626784c91dd53b660a38ef91d3a3b6499f8ee296af2d5c0e4533f879a4eb2989c7190e3630cc614859d18494a666178c31186506f611b81bc942706b40d78ec894234d2c405c7851132203c3c188a90f4a50249f084691d8506f60a781bc87370e6c04e41bd9016051c0de91e10c4e39e438c86d90da228420dec1bd10163b1c73c81470e321b6436884c90c8a3b74313480b837a202c2578a1323c21c6425785bf09824e62509ca13097e130477c4a13895e4782405c80b037a284c0d691e1013a1e1444c880f187e39f638c93990b7d284e0a387190db21b4426384cf271a3a0c508c6451db9202e0de81470e321c6c40591e11cfa3a147418e8d0e6e03146198a11142602c41a692989cfb06b440591e11cfa0272571c17315c539f60a387190db21b443228e7d1dbb18a467e8d010d0a33fa405c1bd101606b404e8787110a21640a387190db21b443228edd1d0a3a0c7468e898e6e16c4680840f0c3a323c2208e889dbb06b404e878511321f1c05780a9028e1c6438d8edd0c5230b4680834d071a1cdc74e931304453b760d6809d1cfb051c38c871b1df24dc439ac34d0e6a30ca405c0af035a06f426684c91dc20f3404e87851132203c9a584150852093c77741bd89663b7473c81bd028e1c6473e85c30b7e478429985c50c4e1c6436c86d1084e477431486451016340467e88a70d0a20bc26f4e7d828e133c26586271d8618a41e694091cfa4cce40693159152207276ec4b3037a3b7498a532b80e60a9405853158e32170c29991e1035a02743c28899101e477296dc07508dd477621391dc9dbb06b40de8147099e132c04e87810f061e1445388a9113220bc40e880f25b639fc74683cd1dba4df296dc4270da2133c36c8645015a06b404e87851132203c3c188a90f4a051c38c871b25b60d340ad8c2d01920024069862908264f7c70552db835a02749f39370a54f0304058529d82b64a560008066a4df02743c088a70ed6019c00192669cfb4eb422e8e9308f213a46ce4c0d8b8e16b22d8c7370b6106f60a387190db21b4425984271cfa478432281bd1d9239e431381af0c5202746808cfd0f021e1434288a7113220bc40784df0b3a47720dece7d23c2109c259814702861c640d6809d0f061e143c388a9113222143d2880f10b2477429981bd0182303403a8473003e00a405882a5025a260a606c7851132203c3c188a9103a1b4436c86450966051c93793e1181a0b04314845d1dbb4eb423c8e7309d23642606c7851132203c25981470da21b64322926f27c21e0c454881d084e1c6438d8ee91d1a4dc422e8621069a11dc77e8c0d08763b72937c719079a10447718ee919f31cdc68041bd8966109c8f087851132203c8ee8783115220743d28781114e20bc3b581ad0da21b6432281470e3233e40de807508de11cc23a83c709b64b6c9f041bd89a61c7c2ee84270966051c0de93e1058218a42308e851c5e1a0c9764cf989a61c7c2ee81470e321c6c77c8e4926e217249c841bd828e1c640028009079a104403281571c7a06f467c51dd882610641e383cd1a260b047744e7d884e12cc0a387190db21b4473e8ec91cf206bc8ee86270c8a18a404e8d0119fa1e043c28685114e2264417880f09be167420c51dd815e12cc2668ec31d9f4ce49a594089cfb109c25984d3035a3b3c268809d0f021e0c45388a9105e1e949378533252a39f405680a90e3204b48ee80290b8a4a9a73ec0ad028e39f294ac1ad013a1e1c44288590f0622a43d280af0152051c0a1871b13064f4c9cb82730a76077492a8deca4df1e1444c880f0f0622a43d28781114e20bc3b581ad014a02a421384b3028e1c642098419078e0014004847100ca056c0ab8475069a05bc26c93710b8a06f431481d71c5d3b3e0d684b31d9e02728eec0a50786076a767c4cd015e12cc3c18785115222643d2880f08d24d2c9f04e7d825a06b405780a90e36009c06480d904e6056c0ab834d277911a60d6814700120f340ad834d0c45098638c93d6829f1c6c1548ece8297027496e8122828f053c38c814b0b7e0984234814725924e0261dc06515e70014209414788d2051c0a58261029e2bcc31384c1187e203c44c8785013a068c0a28abd8e32) (ReplayFast.packedGroup 6 0x16c474984bf27522b1474e45b1895e4f6a234c1bd08d2051423482b702a61c6c1d385b126c60c24741832b2772380c9b880d303564e7a2d8c5b108d21c6c15b83a70612054c55887cb10ba1e2404e81af26e21a722d8c80b02a611a415b93670e360e9c18483a307523a6c0398a0924ca09cc95d8e8288d316c43ab81530c46202c04e8783115220743c088a70eee051c38c84691d8e189c99f8ec300ea49ac26286931b3911a62d8875702a6188c405846919ca02743c28899101e1e0c454881d0fa21e940a387190e360d346178c3312fa056c0ac8009000e03340b7825d04ea09e413b89831422282c9be868b1db2106c616c5330b85282e6ee8dad1ce2014c5054a118e361c640a3834d12fa30cc05284c7098a3b649d78737012237740298e7093071c6c38c8c33185e30c4779475d8d4e342a2d8c75d08d233940a98e9b1d261d5c7528623037a02743c3888510b21e0c454881d0f4a01740a381430e421c645088bdd17720f148ea89831db24cb42d84a1199ca1c64184832527a237c42e180d327d91d762348ce502a63a6c74987571d4a188c405809d0f0e221442c8783115220743c088a70fb2051c2638ed90e6e16b43a68749058d1d5e0a98623101611a404e878311521f443d282b50eae1d7476384c90d42186c31a93a11d991d7615a8153028e1c6438d834d12fa056c0ac8007019a05bc12e827504f209dc9b18dd31b4a39949dc8053014a02423abc2b519ca3a6c26486a10c3618d49d08ea08d531d5c746456b80e602743c088a70fb21c6c1cd9267061207745ee827104ea0afa234c1530c4611a404e878511321f1c3c188a90fa21e943c088a70ed6202c0a3875d0d5215ac1a68e792716189a2b5c6d10db219140a387190e3630bc619897d02b605646168007019a05bc345825d1bba15ac13a827900aa36b4505c0b901211aa636884690db219140a986231016051c38c871b0d5239e4749862700e618a467e92671a020774342827104ea4962354c14702a611a43ae86d10db21914311809d0f0e221442c87851132203c38c86a91d1a39cc5058c3f1d123a12505c0af098a49041e68e7e8d53051c0de815308d21d7436886d90c8a188c04e878511321f1c5058a11274e028c36886d90c8a051c38c8cff0c521aa46104cff828e054c3ae809d0f0622a440e8781114e1dac38c8e7d0ad63be410a93fd1dd23bf41e684371bed284638c871b1d4a39743148c2d071a3402505c14702a611a43ae86d10db21914311809d0f0622a440e880b0e3602a405784c7098a282c1398a1104dd282e7528ed90c524e3a3aec6d10db2191438c8e831dba3bca234c15308d2188e0d681a3157a284a234c4690c46202c0a387190e3602743c188a90f4a1f443ae8e79069a25f40ad8159000e05bc12e827504f209dc6c892c71c991d763c288990f8e13243c746239016054c7418ec703c606b4505926704ee188473282491ddd11a60a3871919fe13249ee8e93035a02743ae8783083a108c4548e950f4a207410a84690d3a188c0518df788ba345623a84f299ff202c0a9871b1d063a6c7638073056209cc13781ad1423077413a8a0a901706f440581451016054c0de93671d65263631e8d00901706f475481ad101602743c28899101e1e0c454881d02a63acc0a38719131a339474892ad27b23b624c6cebf1d6626342638c3e901706f475481ad013a1e0c45487a5037a3aa40d681531d66051c9ee8e911a2a202c0ad815908460324066816f1d5a371c02a852f0215054e2598152941702743c288990f8e051c92d821d06122f72438c7190d5a1cdc685478d911e21c20a9c1bd028e1c6436c86d10f1a054c964925f0c8a303c6108e750c521aa697f8cfc82a706f43c686a9084e051c38c8a1119ca33fc50581ad1426189c2e185bf0d5a303c29985c502a5282e3c68a1119ca051c0de8cff0d52109c38c809d0f021e0c45388a9105e20746fb86271d261ab499f8a0b09b64efc7614df78f1a2844672809d0f0622a43d28781114e20bc3b58147037a33fc35484271bee0d3493b4df78e323a943568d0b09be1cdc2e285bf1d3928460de878d0d52051c36c86d10c8a284404e81ad0c4e303c7544a118da21b6432284270e321e043c288a711321dac40787c723ba14cc2e1898d181e4f4c02d8a10981f1ab46104a118a663a349e98067000608741848130931b1b4436c86450e323aa473a8ebf1d6e25ee39b86291a011e36354931b0d524ee438c878d035a284c2e1853313191e3635484270f1a02743c087830f0a229c45488990ed61e9440787c724ee0d3473c926f1562019c034861b061200143508413015614cc08f81311bed202e0de809d0f0a2264407878311521e9412a81470e321c6c68a897b02b6032400480d308264f7c6fa478d8d52109c04e875d27ca0ac49ba880a8ebb39cc3c6926e8d5306f40a387190d5233943ae92c919fe28440d68a130c4e3a4c26586ad1d8619b46814a11828e06f43548ce50eba4b2467f84270e3202743c087830f0a229c45488990ed620bc3d2880f142249dc1a686270d5a303c6855277828e4a7267fc7190e36345494c8ebe94231c647498e911d4a1ab46858d030e6e1a2c74e940909963a5a3aec6a9015e1c6c2678a1114261d749674a118d5202bc38d92771421306675b853b1be91aa621381bd028e))))) (q (q (q (ReplayFast.packedGroup 6 0x37fc2688dce8c47380c6e984d1826a4d32256c4af028e133c23480af1d9d11be0a384cf08d2132425780af1c363b3c70f41bd828e03bc38c871b177206f470b82cb0c4e01c40b693730052036c6e5813508de19b47618473095e13142658ec71d92109c0d9884e88df06f431182a51d2506f65dc871f0e321c7426881bd19ca0a9c6198893184a134c03a846f08e612b49d94a6d8e321c6c038816d01b6032497e814701de12f43368ae88d1b051c23487190e3601c40b680db01924bf477c8b4d097e4b8a160c787013906f65dc84d1028e1c6438d81bd0b8614cc160807508e600ac01483c72476389c70892f90982106c409885d0f962eec0a393111c250b062688719037a170c29985bf1772051c07786dd0da20b0497e8c3306620a942e8854f0ba605a43468a35084e50143368e9a946b1c6c5368a7d071a29c2346c16925fa051c0778e0b1d4a3a34724830f0d190b069ce81471c4e384470d8c250c520f3463e841b1c1e204c0ef9388837b2ee426881470e3211a40de807508e600a41e383d32476386471392f90846130499341bd8da22ee436c864509a2051c07786dd0db64e740de8a3525fa30cc1988549054a2f745f8866d05823b8c6ff873719b92fc638c871b00e205b406492fd028e11a470593d3182928d636886d90c8a051c70f8e271c22388461280c50e6e18a403982a5146a02c20decbb9273a051c23484d101de1c6436e86d10e3606f403892fd02da30cc19880c901b60a945ee8bf1013a1e1444c880f0f2e47745a6853b259506f69ce81471c4e384470d8629037930ce390871f0e321c6c6194c25828e4ec2268c23709a1224e0a380ef1c3e389c449935c89a313446128cef815e02a40a380ef0e321c6c263938d0996387c770816d0cda009c1398e9a984b1b445dc86d90c8a134405781470db630944498ef31c3e3a0c775862925fa1cdc701854919bb14ec6774c25828e11a45dc80af01521c6438d8c2525fa05b401380c901b61666139859897bb1b4436c86451d3a30345ee4c25895e02bc054814701de1c6c7138e1126ba2d2e13981dd24a91666257814701de2d2c04e878511321e5c5a6866d1cfe37fc2cc8dce969b382c6ee85991d192d2e2578ae980be39cc6f8830f013a4b745a644d197722ba411b83958e3602bc054871902da009c13980db01924bf40a380ef0dba1b441988395099613443abc1b11c1637fc354c66d1be11346257814701de1344606809d0f0a22643cb86a90c52382c6ee8599861e2d2a268c6d10db2191425780af015206f47748e7f0eae37fc2cc8dce872b4bf436e86d106621b64322871b015e02a438c816d004e09cc06d80c900524a0c0b7842709a612bc0a380ef0db611a4268854908e211d45f8839527a202743c088a70eee20bc26d84d90b8a17249898259010630943418c2f9c924afc6d64c258e3234042ce8cdc97e3051c23486d10db2191477c8e9d1d0a38146eb86290b33078c187813525622fc21cac427028e03bc04e87810f0a229c44c882f101e13641ca85991c1630561a58e8c981b4c1c7524bdd9d4a39cc6f88737061e2fc2574c4af028e03bc7138ae919ca4d7426584691c42027439b87810f0a1e1c4538899110a20bc4078859072a3032574c1471c4e109c25780ef0e321b6436886451c2218a45ee935d099638845748cf897bb051c274933b1b0d2ba60a38e271c2218a426984af08d21344710809d0f021e144538899105e203c5744bb9828e1c8438f87190e360aac4058bdd1c2e3b1c038928302da006c06d8c15028e0b2c70b87190e3601c40b680db1b9604d49b984af099a133c7618ec9079a2ee25eec2ab0d3a2f7440581470e321b4438d86db015212bc2678469185e387c9b892fd02da30947014c2f828e133c23484cd095e02a45ee87190da21c6c36d8c2f1c363b8c97e816d1bfe30962a480c90a76338c612838d0ea130fe29d93b6985f051c2678469095e0aac7674bdd90160aac0a387210e3e1c6438d8c2f1c2e3b1c038928302da006c06d8c15028e0b2c70b87190e3601c40b680db1b9604d49b980ef095e13342678ec317ba3b22619c071250605b400d80db182b30540584c2f85561a740a384cf08d2133425780a910160aac38c871b013a1e1444c8797185e387c9b892fd02da380c06480db186314ec9db8dd2985f051c38c871b1d9e386c77192fd02da37fc06480db0a764edc6e74c15816e03040d04bdd88b62ee6213853b158b01942098a11a5521daa405c4c923c1188e0a387190e36385c74980710c451d5e0a387190e36386c74b8623a5e205b2234c1b1036a381497e8e20837b4ce4a044153849e19020a3c1bd028e05140a38469095e4c6a0a3c469037a051c39087190e36188c0a984bf0d261d5c405834d185e30cc3478ef923aa0f147248a098756300a405c46902a61304313415388d2054c15a93e282a72824405862308d212bc38c84bf02a64f5c764415388d212fc25c8153037a051c1a68a111daa3052508c2550e421c6438e871b1dc649ac14f8da7141709e45894a098c4611a425793b902a612e425f8ee11daa3baa405c469095e4ee4405862293072f745dc480b88d2054c0de84b9097e3abc76a8eb68c4711a42578623097e1d5c260880a903b0eac5dc480b8e324f5c77c475788d2054c2608ef28d27130475f462388d2) (q (ReplayFast.packedGroup 6 0x1144126879b8da21b6432281470e3235646be91d712f635d2228c45110160ebc03982a50e3609bc13a84e918fa09549d48795849a051c6b681471ae235546a0803b08f21e4e8ed808088a31e4c70b845108d11e4e2288a128c474e9474644d18952188c25143af875e13449d847359df21c7c39a4757859e02c239ac5dd0e6a3bca268c3af09a2093434647358e321c6c1a6937d18521724724468d828e1b64368871b1ab235946b68d7d069a19b461b435386a61ffa311c04523d516662b681470e321c6c39a8d6489a3051c1268d5c895b3a7475286d90da21914606938e88e709346a6446f84ba001c0f1815b1cfe15b474243af8556093c1cacc350d3106f60a38169849a35920a3c147259206f20a3c395028e06f40a281bd056e4faa0a3c147072a06f40b48144874322143c94169837a1c6c15b83a3074e4a241d4830926b21c6438d807102da0324941816f25fa05a41d08b670366390a1d0cde5035238120a3c395037a051c38d8e111c2a0e840399265055e09cc13a83a3074e077495543a1828e386c0de871b184a384c15b83a706122ac43e5869d0d322174264861b1026502470f4169837a4b240b48395037a11bc0a24169837a4b241ca81bd028a05a4257931b037905a60de83a126da1c6438d807102da0324941816f25fa06f41d183a725120ea41848169013a1e043c288a711321ecc3cb81c3024237921d0c395028e385470d8e110742098625784bb096238841308e1e8743051c0de871b013a49343c28c251c26226415b87c726610e560a781bd828e1c6438d81bd072a385c75482cb00e24bf40b680290192036c1d08ec308e611c425784cd098a132c23a86271d9206cc3ab43a1828e0e541658e170e321c6c038816d01b6372c09a928302de4dcc9a6876d11521de41d081b3034a3b2471b8abd257e367423c807e87430e540a382cb1c2e1c6438d807102da036c6e58135269a1dac45387950f02032404e8123095e12ec29985c31d910e560de81470e320e841ca805d19ca1344256871900ea1b4438d86db0b320ebc941816d0052032406d847308e212bc26284cb08ea1524311868d0eaf02743c08785114e226441787970eae380c6188eea8eaf109c354c6ad09b51a367058ddd1de600cc09a892a8c4705bc0a380ef1d6e37d460c8dc71d223afc7598737184e00cc09a842704b22fb459f808f1b310ebe0a387191bc2389c260809d0f021e143c488a711322174417880f110e0ebc68983c707a6386421184130a6614ec2e18e208b33051c97e8e27098202743c087850f12229c44c885d105e203c44383af1a2600a41e383d31c32108c9f443af828e389c2608e15098a132c70f8e21075e21c2268c4cd27710e5638c83a1028e0e54256c4690996170c2a38892872b0e84237871900ea1b74368871b0db612b497e816d066200a42398395098a132c7018e831de63bac2a4830f0e6e14ec5e844ad88de051c7138e1125f213049ca84ad1a260f4c70c842324dd12b60a38e2709824be43118e1088df051c26693e51a2600a41e9923b1c32384470980370846019c3b588a70f861e3a1d0c46f037a051c07783a119ca309497e84d10eae309438c871b00e205b406d92fd273a16642568dff1b9e00cc09a809d0f02229c3b58065084e501467785be895b1c6438d807102da032497e814701de1a3404e878511321e5c25685c30b7e14cc2e98169024512b604e8781114e1ecc3b5814701de4bf434687190e3601c40b680db250605bc2638cef095a4f3c3369369185e0eac0e14599984a1c6438d807102da036c06492fd273a051c0778599013a1e1444c87970d1a1aa433693d3276e3772354cdc3187e3a72346c6a91c1516666ff8dcf1dc604d429d814a89a33abc748866d1d7d0e8623781bd028e1e6c97e83a108d2224c1ca8cee874306f4237879b0e321c6c038816d01b6032401386dd0da24bf4198939d0b320e842e185bf0ba6153c2e88169146a109ca028ef31d06363453643a188de06f43cd807125fa1c6438d816d004e032406d8599273a02743c288990f2e0e8423781bd0f364bf438c871b00e205b406486dd0da20cc49ce84d10d1a335413a86d10db219145f8925b24b218a49a0838107351a363cc8df518321d42268c79b00e24bf438c871b02da009c06480db0b324e742688bdd130a1a322ccc71b015e16623cdc6d10db219149ce81470e32389c70a8e110c521e6c0d384691c1a475470f8c1b0d5a0e3c699479b8c52051c93393a103be4a42311c073028e1c6c057827303ba499c10f8469259a109c677446f88de4ee4237862325fa224c38c871b00e205b406d869d0562134473f8dff1b9e0c3c09a879a9127051c38c81b1034e11a494f8de489a30f3425c87190e3601c40b680db01924bf404e87810f061e1445388a911321dac3a987970f8e134444983a19bda36fc1d093b691271c6438d807102da036c06492fd03c600340198db1109f0c3c55844d18e321c6c038816d01b64bf46e184d11be1188e23781471c364ee40de81471c2a1c8438c86dd0da2384431185c30b7e151c2e8854f0ba637841988e1f078a3834187842707562ed2311c1471c221a741588e1303c612e423493ee895b370c6f88e9b00664eea237c71b01521c64237816d01b64bf40a384cf08d21324257809d0f02229c3b58623095a) (ReplayFast.packedGroup 6 0xd340d685b111521e0c51a928c8b630d343e893a504ba09e46d6456b9c6236541d58173158e1cfc565446f828e1c6c6be8d5d1aa219b41a68ed082b306f41ca8721078a11bc5388a091002056439a8e84888b3a449d28ebe872b1c7439081bd088a01cc158871b04de09cc0f582a30ffe02d400e81ad0b6202c4267839512f6094415881471ab2475c9a5856a92f7051c1288d608fff111438d82b100e609bc13a81bd035a1ffc7578e3d075616c492d47ff837a111438e872100e60ac438d826f04e607ac15181dd003a09d40d681470b621ffc26780b101662ab46b047ff8e420f140d6871f0e3225ec55680b3016213242ee8a6d1d0638bc3ff8e8494db06b4536878511321f1c9a5821e955b051c6a883ab24b525ee0a3871f0e321c6c6b08e351d6e02cc2b680b10992177475985c918c230a41c28cfa8b4f38bc9f98d9088df1c840de83c514e225ea222c1bd035a051c39087190e3a11146b68e7f1d2e078c1a68aad0b4e11bc26791d515d111be0a38d6d008a0d340d68ee308de22a43c187a51dc2051c8fc8d6c8f4b12d404e446f828e35b405d87a50fa211bc13a9343249205bc5718dce8b4f3a5c75787210e321c7438d829f1b4209e4589825d16361f444548783013a169c77191d509663b82556ce97069a051c6b68eaf0e421c641e28e3d0756166405980450f2a133c4c2c5bf0b8601644c247958e321c6c6018c0b028e35b402c8ee30b46166c60089851809166674b8eaf0e421c7438d93f4888b06f438c8795155a47542228abf141649e438c91d5028e16646ba4a0b869a06f40d687210e321c7438d829f14162aec13c8b13162e15b422c8e85013a078c9774a0b828e1c6438d91d71416350255fc34d0e3247540a387210e3a1c6c6b08eb70ada091c14d8e55162609ec93c8d98888b030c38c91d5099206b40a386d90da235747488e9d00b212ec2b68b0f008a01b42228abe961f051c6ae80c31b2a02743c08783114e22a43bb87a5161e176c0eb4b0f82de055c1238001168601f2556c79509921c649eb8a7094fb06b4390871f0e3a1c6c14f819d158e0d340f18aad14fa2c3c6c48279162e097422c925c961f2c441a68a7d0e3e1c7438d83ab161e301c5a1845300922ffc21c84aa9623051c38d8d5127e63502556c34d028e1c6c6b08e351b3205cc556827b048e3952563c1ad0e323a446ca8e3102e60eac560c1c715922b1c3dc845917bd29c639081bd078a06b438d8801141229c41a68b11158215b472183ab180e116404e878311521e943e8846f04ee091c7344ac1808a1c841e286c90e321b6438e871b18060eac21c824704a2185c71d8e2b1582391a588c0450d921c6436c871d0e363adc2b68439048e094475686171caa3aec560c5f7185529c603b8721078a134c0d68e911c623a749e6881d09760274184878511321f1c9aa4a098e421c7c38e871b053e0674504834d14e229f42b68e4327e6369a53ec7190e36300c58983ab04f23622538c7190e3638d46cc8eb702e615b45604a098e323a446ca8e311d3a05cc1d5856d158d20060a387190e3635746b08d5123ae0d345044795837a1c8438e880114fa39cc1a687951256133c5388ae995d2091c14d4a719cea39cc74187210e3e1c7438d829f0952364423c827916211e5653e8e73069a06f473a880100b21c8438c871b078a1e5471780b3008a0eac601856d14e23a1253ec1bd10021c6453e892b1663133c94f4ae9808a01bc05d80590e3e1b64368871d012a128c036843f157f190434b492b957e011403780bb0e421c7c38e8247053624ac04a4ae3819a055255fc7210e3e1c6438e871b053e12a455f834d15762b8c7598eeb04f215b45894abb8e421c7414f87190e3636646d3856d15762c4a571c7190e3611e45888c1704f215b475b4abf8e421c7414f87191d22365474e8e9b0ada11e45988abb848e2d0a53ec1bd100201643908719078a1e54059804502b229c626785bf0b8626162a7806c82b302cc0d6897b069a078c536878311521e943e8825d04ea4d0c4c2816f02b2055406993c894db28d499b8eea946b12c404e4985808a02cc037871f0e3a4d0c04a9321087a128a4bdc71f0bba1c647488e311d3a3a6c3ffc3ab0ada172463047958e4206f41e2871f0e321b74368871d095206743ff84cf0b86151c19887948fff1c8438e829f0e3e1c6438d85dd12f60d343ff856d1582305c6148c03162601ec0df8d8892f71c7c2ee8e911b2a38c474e8e9b08f20eac2e48c52900306b40a38d591ae235746b084b1069a078c04e87830f0e22a444287a50fa2200412e827504f209dc6a08d5500de013c4bd9249016a351404880cd02de05524bdc34d035a051c38c8d5108e60eac26785c3270a0c3c2a38d4889d3051c390871f1afa475c6ba8d5126fa3574274819d15c6350239ac56d26fa1cd23cac7210e3e1c7438d84a9033a25ec1a683af130a0c3c7418e2f0f2a36424c2c71b1bca380c3ca8d8492f73a6c7188e731b2a37c423c8173061e2aea495d1eb09451ffe38d8da71c863bac3cac17308f22afa239c71f0bba051c38c871b23ae35d46b88d510b9230a21d7c7190e362ec45d78453175906f60de814708e506f60de81ad075d11463a18d0a875f11449ce871b075e01cc1528273003a09bc13a84e918fa1ffc3ca8893818a221e26380b08fff))) (q (ReplayFast.packedGroup 6 0x303c314815118351a4e0a38d65048e39640ef92670c3e1d622b5c56b0b631c645988e7914263b2425d856d028e359436486d90e3a091c2d884391d82185c9ee8e591d52051c6b287210e321c74749829b04ee2d042fb87588873012c21c45b1828e35941238e5903be3b1c933861b0b620ac434c45b19d5239640a38d651d2609dc92c86b30eb10e560ac81bd1d861c841e28e37072a16c40a382511ac916c63138ea90db21b4431e8ecd0d4e0ec496f456b828e3594764856d04a2189c75486d90da218f476686a718410e5673c83950ad6134c38c938123a515ae71b81a31d8e28d43c28899101e12c4256c4cf0e321a5c30d85c30a664c221cace3703463b2425d839527ba132404e878511321f1c3c78e92872b38dc7548ec90ada1c841e2871f0e323b1c2ee85c9076231820acc1bd028e1c640d6839502b212b48ea856b1ada3abc7748ee1096e1ab404e8781114e1f6441785b10d1f02ec02c81d503b64c7c2e286928b63483c757456b835a06f41ca81590e3212b48ea856b0e6a12f42d8868f0eba02ec97a475d8e3247540a38d710d5a1d7405a92f48ebb051c6b8871f0e3a1c6c6a084a908f230741c28cba8d1f1b64368868f04a218f469592de875f0ebc1c28bc88e6b06b475f8ef3096202743c088a7105e051c6be80bb00b209440ea81db1dfa4c7c2e286b30d2701b420e84de8ad71c648ea81ad0db21b441d4856b097a16c434782510c7a34ac3498e83058e1f8442e878914691a4e19b86930c5234ca349c71b0d260e3499e8c1a8d272fbc34593508d1f051c6b8868d813a1ab492b45b1836e051c36c86d11ac239d48ef82510c7a3aec30f86a50e6634ca2d6c1470e3635746b8834d0cda29ca2b5c3a90e3247540a38d7d1d7e3bcc05d8247096239c4346925b1b5a09d413b93431d4a074439a85be895b0e540de8147095a35b47748ee30e6e09447748eaf1cfe1b64368875c895b1a3c0ac8395037a051c3cd856b095a16b46ba82511d0a1b64368863d1dee1a9c30f92df18360e1469945ad897a06b436c86d10ada1cdc34981470b6202d40ea81db02de06342e28d450b5a033442f8157100a1eb22d8c5b1014602740ed87870b8a221442c85ac8f57051c6ae91d726fa35d23cdc1ad028e1b743688d7d1d1a3be402c80bb097e15b44c1824706120cc473891f503be076c0b7821d0b8a1f2c42e87ab10b6055c2d580c927bd1a3e1ca81bd028e1b64368868f1ada39fc7578ee91dc61cdc128875d8c7a3b9c353861f1a651a3e0de8159072a051c36c86d1095a1a3c3ae8d591d0a1a4e128863d0d251d76347856b0db21b443cd8251066e18f43498ef70d4e187c61c8c1a8d271c642b687371842341c3418d008d1f15ac1d481ad028e1b2438c86d90da21c746be8e8d1df2091c25f856d0d1a36b40228251066e18f43098efd0d260c3c3478e0a8d272f545ec864917a51a3e0a38d7d00b201cc38d812b004e09c413a925323f23bca346ce710c4709f492d456b9d7e3adc2b68737028e358475f8e750e321b6436882510c522632256c1590ad60e540de84ad0d1a49e4495456b837a05642b58395141612b22d3c277162515ae0a38d611d222afc49541598e4206f41e28395035a051c38c81591ada3abc7748e3d075615ac2d38ee30c4601140598985095e1ffa311ce3d0e421c7c38c8da1033a16c40b980af15962b242df868f0b8a20ea2d3c1471ada016471e8ee9035a1c8438f87190e3612fc39b809d18ce302c3c0814d114e2b2c3d9931f033a071c05985c923ee3b822b5ceaf1c7a0eac7748721078a1c6c74b834d180e302c137c6851811056639081bd078a0e540d681470e320564311856b0d26169c6a88e49008a02cc4c284c100e61c6c05784c704de390413a8c3c8b4f051c38c83ab0eba356402280b3130a3a3436c86d1098e3a0c32285a68ebb0eac0d687190eba12f43e78045016626143ffc0730e3602bc137827524b51f3e0d684bd013a1e1444c880f07561c649868073028e1c6c05784c704de09d496a475d875606b40a387191afa011405989850e6b01cc38d80af271a09bc13a92528d2706b4390871f0e3206742d880af0b7e170c2e285330d2638bc39a8e488d2706b41d5875d1b2205cc349475d835a1a4c0b98dad0e6b12f404e878511320f34314880f08351a4e38c8ac08ad71c840de83c5072a1a4c3ae87351d1a13042b58e848ebb1c647248e430ada1cdc128875d1c8d1cd639083c50e6a1c841e283ab0db21b4432286290e6631da39ac1ad1df212fc2b6809d103a1e1418488990f8e091c10e81df1ce11a4e0a387191afa35448eb8d7507561cdc63346238e420f140d681470e32358473a8e350d263afc2b58eb70c460114059898500e61c6c0578b4a8c4706b438c809d0f0a226440785b1015e4c322d8c0730e421c7438d92af04dd15ae0d687190ada1cdc6338a91038216b4222c09d0f9e21620acc721037a0f141ca81ad0db21b4415c844502b211bc02c856b00de02cc05884c70c8a16c41a6928d146a1e0c45487d10e6a078c31147358e36097413182770cda39c472483ab049630243598efc8b633a947188e9b0756169e35692de8ad706f41ca8721078a111438f871d0e360a7c0ce856b0b4e056439081bd078a1c642d884c70b7e171453e45b1837a0e5439083c5088a1c7c0ce856b03c6) (q (ReplayFast.packedGroup 6 0xda638d836886cb1c6c1b243618e360d820b3c07102cd05960388164829f112c0a74781809647aa3bec05d23751de60a38d7c8ebb051c6ba475b828e35c23acc1471ad91cde0a38d688e6b051c6b04693828e3572347c1471ab1189e0a38d508b63051c6a445ad828e35122d3c1471a9916660a38d78833306340cc456b852a1cba274c2b726ad13462f483da895b31ec031447381b204aa237c88b0fad11a63978679067a085a0ccc0b500de024c04881d5033219f41ba829a88b719e43974199816a01bc049809103ae19f414a91c2832f0664396819688b311640b981711fd9116680e8175211104ae02d812a88af0eac15f43afa5ce1f421c7c5d523dd0d4e3a481c88597174c0eb41d98ba60762137c5bf0b82143c2c0426190ba200a113c1ad06a64e1204ec09d08f20f343c5845d02db20144114159914e1e8a0a7c14f010905465588279270d02160ac815125fa051c0428d6d1d863abc6ff823d048e39fc730830f03be08743e5885d0efa05b495f92831b4205bc13e803b00f905b60a88159010a051c6b6823d1cfe091c73081df1d864bf46ff830f043a1f0c45387d90dba1b441988eaf028603bc390871b078a38f41d58bab057e096413a8cd51d2d02160a180ef25fa01c439086c90e321b74368871d0e3609bc02c823d04a2091c1988261257e02ec941816d054605bc0bf801319aa0c1c03682cb010a2d0c1c783a903a2089c38c81b124b612bc25d84590b7e3a141878b06871f076c2ad8344810b1c7439082a30dba1b4419887191cea371c6cc8e551d221e6401f827b03be087458387cb08a621743be8084859737b46fa8e091bd236146d88b4303be00e403e877b0ef2226445487bf0f8e1f6c0ff821f0c920b0a130c14304c20b2c73c8e371d9a39640d2923b03be050c07780c901b6372c01f862124ce087c22b839284c31c841e292fd0dba1b44198814301de260c22c845b071e01c438c871b02da032406d82611c5e38ac6db830f03be00fc10e8393801a1d6c3e542618e321c6c038816d01b64a0c0b781b125fa09841d5809d24b61e0413a88a719aa1ecc0e181331b7609dc6e142619cea371c72a879903be4a1c130438fa5fa37946fa8de9034e0eac92d827504ee33546f8426f828e3594137928302fe05bc95f92fd028e1c646b08d491a8235140d88039071e01f43bc88a90f0628d404e8d71097647546ba438f828e09d413c8cd51ab909be97e81471ac235246a881b107564c646a280cb0266051c97e8d490e324a0c0b781c30f6e1ee444c88850f2e1e1c091809d0a6612bc25d85c31ae9098606581330241056611b815882d300a4201415982a24bf40a386dd0da20cc40ac816900e21c6438d816d004e09bc95f814301de4bf41e1824d04c109be38d8bba84c3260c0a3871f0e3a35646b68d491aba0c3c229866d04c235f440584a882b3051c0b48151049a0562130c3af176d05660a180ef25fa01c40a3871b1ab235b46a88d49034e0c3c0ac8d7d0cda35741528b6f04e505660a3871b0556202c6b884b1013a1e1444c87c702b2088c0ee81e304e635720acc2ab269505460a3815102b208f46a6415982a2051c0ac823d1ac905660a8823d04de0d34130815902a233941c783930462051c6b087210e321c7438d8d550536169a1cac05d064a04aa1c9c1472746475a1c7c1471ac235b438c8d7d0f5647542d6426f82a233940a3823d1ab9098611b8150837b00ac201415982a233940ac81bd1d863a4c13086270cda189c6728e931d52051c6b287210e3a09041198ecd1cb20a6c353827716a5098615a93631c6e1c841e2871f0e323b1c9dc84cf0bba3b242b685c919f61d0463041bd8e4205641e2815119ca051c38d81bd1ada3abc71e8e970b320eac1a680450166302c6038795274609bc77441bd82a2056439083c5047a33940a38d6110024e8c237415982a2051c1308151028e06f40ac8151047233940a38d7d274a35720acc151054e4d640ac4271884a4c9a0acc151028e0564130c2391ac905660a8814702b206f611c8d6c82b305440ac823909d105660a88ce5101608e40a38d5d069a11ca0a8c719037a054470b8e1b1c2a09840ac91d51c3e12c41388e270d5a389c70881471a9a1b64368824704a2383c31e8e2503be187c6999267071e306a138c719166105661308151037a385c71081591c4e1cdc1c98e271c2a051c6a686c90db21c7412382710872383c71286131c321a9c2fb8d268727389c39b8e1b1c2a051c6a680ef0e3e1c7470f88710d5a114c2688cba82b3385c0ac8e111c4212fc234856a82b3388425f8e1708d238540a38d4d1c3e1e943c088a7105e05641388e250d661a3a138c14704a235320acce1708d2385471087a50f02229c3ec81471a9a0ea40ac82c684c305447088e1b037a385c70a80ef0e3638340d383ab072a09849d88e2700e612f404e8781114e1f6492d935f04ea1a0c1c9827084c3385c13081a7013a1e1444c880f09590e560de81511c2e1c841e28e111c2a38340d38e21097e02743c088a7105e1f641d581471a9a0e549af856b1c4e09443538e248ad7132434e86970562186c9ca43959c4238340a38d4d1c3603bc38f87191c3e17742e48c6108a647b40acc6b304a238920a8c1bd02b23b0c73c8ea9072a06dc2d8862726de15ac55e86930c4e39e436c86d10c8a) (ReplayFast.packedGroup 6 0x18be31786e4943f2b0450f4ded8f8e17e26f4c06f00e601c4809913102ee41b26f2c38d135937860188bd589722f526eec07512422d9c4924dd78e8a285a6e9c7451249373e03780711b4f369c6d2cda5210a05d480d4dcb8e76243a6d3cda7226930663768c189b8f0724435c86b0f6d370e03a80710a1e16026dfc74512c136ee37b82df05ea36de42e83169b631d0c4c34dad8e8a25fa6d3d07102ee405a6d2c17102e63fa26d0c051012907be0f781f10dc9367637281f124153666615837d0125118625c83cd08364ccc2304d958ba617026c8c1df0e9d12f625e930a9b1b034c0a54d89897620226c3c1b524d936160ef81fc9afb0d7c0b24d798b1a123c3974d75842a15f429685d70acd0a16152828503d609aa208c0d3035639b493687510ea636ac20882229ae301240364d4d9a9a320a6b4c73b1ad135b632c8655193535a63a18d329acb193c329864b192935863a1873b1949320e6078c830e7a1d0463f4c839a7a1d2c6414c0f8e861cec3a38c8093a7143c60749bf8bc217fa4d7c9bf135e0f8c4e949bf87ca0f7c4df4d5d88f211dc7f54d5982da00325ddc0c3016a3fba18dc4b3084e2eec20c431386261af418d4d49877635226aac053021d35463528c9a9a9b15440ed4d4981460e926a2c1ab01a605526a0c86b0ef534ae5f2807c9a0309247e94cff80e60abc0584cfd8196034c7ee4cfb80ae00b267cc1e104f60972677c70b0dc90ebe15f83af04b9097e0f0827704bd3396260861d0829337635682c698fb03840974125834a4b8c0924c7b86be0abc1cf4c7786be1e1a630c54b0a9e0ff2629c293187f02dc04a4c39872e0b9c1b04c378b2a023c0d04c358bbe17ea619c4fd0a4130c6287857c8227036c0b2410d8226004c0864c2f855e0e9243ec5b508d910162fc881710f90fee1fd8017080930ae05c809498531fbc1794c2785ca482a612c28b10ce17e435f851e984314242984c1d87e614c260dc70d0a9130661b9872e982f48d407d4c158b12303e0b0857c8bd717ac0164c0d90a220f429048318f3620c2605c1050a6130262f585e90059301e284857a980b0dbc3974c03820e0c1a600c7cf10a50d5616e835497ff178433b457589fe15d25f8c2af06be0e9a5f6c4bd10112f7e03780b50161128e395872d09451e362c385808c5b1e343164bdd97be06ac5ee4bdf97be435c0d9914297bf06c40d681b521b92f760d781ad22352f561e6842917a710545ddca1100cd2ee65dc8f43036a3d2a5dcc1b103663eea5dbc0c3110d2ed629d882d240a049a5d8c3ab070609841c84baf8b1e06825d6c0e102552eae05280a30d392dbe306843b07fd2d9e28785830b6615ea5a9c165249603a42bd487f84ee078443f4b4d815e13ca548c0c115210e4e1c9821e969706b49384a91831a2a42427cdab109d2d0e1e180c126012d062c9872e966320542094b1383261cba588c4c7088613da587c10f0b260672583c81910a215ba574c46f04fd2b8e3f087ec9597077c9bc927d04392b261848896958f00840954ac18e92291255fc3bf0e5d29f61d183a506e229f255ec05b016112b61d484ac9577177c2ff4aad869a06b40aa4a918786075253ec2e7241529ce1e4841294e314cc09644e980b613a2536c1c500fe4d3c3da4a35843e002c20a4a13899e22a2505c2b723e5282658a81c4931b11f403f498580560ffa4c1c6e70e5d25ee29d8126925720249ff48af804e085a455c5d109ed22a615b869e914f151c098489f84ea025244cc3090ea1225e1a383a6912b1644397489180ce49f4558488d8ede019a445c6ed0dce0d12442c75f0fc92206310884b26210a7605783a685330a74395829890ff4d6c12f487b856e0e9243cc3ed0cf2472c30848778c1a100243ac8010f2d21c61a383a9073d21ae3b7806290d302e424c809490c712fc40443d785861d2c15f43d587ae0f54372456b852e15aa42fc4a10e5d21763f887e490b700ec13e92ea90b34acc9a6478f826e1e3a0ccc04d033121566d5821c90974c7420a4841834a4b0241bc4b525d920b625d926090571c6c9094827834a4ed2411c1a526ed207625993e09037051c8eb4819913e22423cfc89f0f3d205e44f8868901f22ac413480b913221d23dfc8990f7d1e4644c87909013229c9cd474f914e1d3a403c8a711012016453881a8fdf201c3f7480390c62152400c86310951ffe43188408fc3218c41647d790c620623d8c8630f611f46445887e8f9f222c41547cb9116205a3e3c88b10d51d7e457875e8f8722bc43d47bd900a21e23dcc80510bd1eb640288368f57217443b47a5910a21623d1c8850f711d4e45487528f3722a4404479991521ef2362c8970d891e5e44a86c48ebf2234362400d8ebe00323a9c75300191d3e3a7800c8f2b0d340d683908f1f034c949478b80e648923c4c07324311e1e039921a851301cc144478581864792235c07508d502660378098812b01bc04a46138dd2184a183c6ed060d11b603a846c88e301d4238422d80ba08b2139c07304e509ae039826a84db01cc136478380e6471a1b1c71b06c515f638c857c8aff1c642bf45818e3216022bdc7190af504c602d813080db0164036409380de024a048c06f0121025e0378096825f016c097412d80b604b2308c6e90c21186637486188c2b1ba430a46178dd2185a298c6eb0a61)))) (q (q (ReplayFast.packedGroup 6 0x2a1627e8a65245e4882532c0f71865294e3b88811084e30ea51dd2cd043d28e61b7836294470114059806c9437029405186a0942f0f4c2354a0d819a05d40ab4a07812202544fbc371239127ce2b6815a93d706ac06981268a2314441ec86e48227061c08949d98362049a4e8c1d309d617724e1c7d10ce126263e8885292ff1f0c3f2493d86d630e22fac7e50fde1d7c45285f50e25238e471893d14a603dc56b493d81e203e454248e394ca2acc0798b7e917b017402d88d7118222f447188cd1c0622d247fc8b1119e03e445c48f3927a23cc07b88fe927b03cc078893c92fb016c0968021016125ae055801d04da0174496896b147627745068e03131125de38d836b0e5d259e1f18527107e210c3e387ef0bfe1b0417b495b87c6252e2f085f88d771aec35e922c924b163c2ee44058bc210143384169802605a2490c0510131247e2f085fb123730a4437421380de01cc33d821305410826037807305a2082414c49139072211429f491181da14822cdc9f313ee166c50248f180ea01c42c4857e91cb1cec3a18a4891b31e5c45bc7ff0a3d0d46563834306a223644ad894b12260cf447888b70b26239245bc911116e0b7c010801100e601c448d810f01ee0bd43f287ed0fe21ffc6e189770a4123c619e8911116e0b7c478891b12fa37d2478c96711cb2804490833d122222dc03888f111ca03c40a6904d023e247c3a2854b124925f603a807109f613fc2c0892092ef13fc48f87451bb9259e47d8dd292970b441ba806f00e60a7c14c867d0cf607d43a18a231472276c2f0833d12962d843f587c70bf617fc3a2865907ca286c4e1855513d525862fd895d8f8e1faa4adc3431b620d424a2c20b053124fe16d80f105e924d616d82f491cb0084008833d021123661a18351158e2364472895291f70ddc0378071140d239637b807500420044039833d118624d416d88e5021223ec07882f50fca1fb442287ff0e8a25fc49f8977140225f42a58979023e140429f905520ba15b470d493f80ea148461984ff12f22d9c4be48e586ee0e2c0e88dac91b30d0c1a88a17158e01bc0398071067a23641bb838b07860eec0e888e51b7e37a419e837707160f0c1dd81d111ca029c03a806f00e6008c49f895b128a257413e8fff061e409a4aed10b061e45fa4a2c23f045a08f44a2495b80de01cc8ca827d2065251630d81ad128a40d481b940d1e15251630d827d00763e648cd8bd5232d24fe19e837707160eec0e888e5014e01d40398023127e45a4704916b035a08fc116823d22da186ca068f76927f1d1413a80110046085c374823106ee0e2c0e883bb00de0084038893f08d2067c4e8810f1402258249fc5950b1225844e848e584b2375a46cc33d04ea0d0c1a88a17158e027c03780210022008c038810911ca0f0c1dd83c103ae372c49f8259128a236470d8e11120237c4375858b046211a470c807b13b123660108011021201bc0a6834d11b23fa413c90ae928b09644b3493f813e075c1e083bb07860084008810904ea01bc039802300e224fc49988bf01e237048368fe52152053403d827d12ba256c848858308d124fe0108011021201bc03980711bd2053470b88d91fca09f449f48d99202280446c80f1128924fe49f90ab21220c3c118909c9bd3404c86a913d227e0c3c13e913b046244da472c34306a2372c0108011067a0424563806f00e237a412c8e211c36387c7fb900d02662392710c33d004200440848de9014e01bc1a683a71b49387e13c827b02ee44cc121912e9c3701bc0388fdd04f209ec837824320d138667fb9011061e405a70bc06f00e640c40ba90a89c2b09ec13b903a9c270dfc1e24e1180de01c413d82772029383e80f827922e138362f085fa9bd301cc6f48e0d02e605d48404e0d9bd201bc0398fe502e2406250bc0a700ea0e9c0424a078b1e07440ce496180ea01cc4b08a071c06285a705c4530ce138268b490f3061e4592702c5e104b219ca6ffc4530add370e16f8dc2940301d40388585089d24fe5008a1f07764162480c901127e22ec07c88d0927f03cc078893e920322cc47a80f71201370e380811f14020c5a50fd04d1fb605cc8274a01a0aa0d3482648eb8e0248c21a8c98b06a237fc485814d141e23ac2c18a1e91d7262c1a88dff12160534507896d00ea01c46e1857f0b0228042cb84fb0a1227bc4758701023e03cc29f922f0a4137fe037807106ee38146ff819c9c0b163c50f4e0384b2114c8cf910d061e46026ffc1d1143d37de22986769beb03dc9164b0f85ea277e3f78842871701bc010801100e22c3a1a8c06f00420044038835112160ddc19e89df071624bc6fa83c3161f2c3c0cb4df580de01cc0388df1147a0964809827d227937c6037807300e2403c89b82792271277e19e894f12da07d46fd838d1499113e284858087170ddc037807300e20a6415083c30e5206721a8c351071605bc0378021002201cc038833d11d604244a780f11fba41a413d906c871705bc0378021002201cc0388243067a23ac084894f01e23f74837827920d90d464b682df125e0d441c5892f00de01cc6f888eb125e0dd40b783a900ea01bc010801100e601c41218209053e04244a7867d01e228f44ef907320de113c92d435180de01cc1a887fd0fd20b4414c81f516c20cf44a74df185a20a62560c5970ae1) (q (ReplayFast.packedGroup 6 0x469c1d4816f10b6410a744c4230382107427a93c109ae3a241248e789d1302b405084f722ed3a1639f8a4a9d0723b44744e7989ae107421184291cf22acc8d748ed8e7623b273cc1c1083a13d49e04bd39c621cba0e0c4d7083a02b405081c10852190e27b90ca8c7f190c369863e8383135c20e801f001e108c73a8ab3217e39e429681c107fe2f4c61cc24921292f4e61c84f51d063a143a2833d17a53a1633e92089d07017485081df00b6417c73e908b1bd20694411937927560c243b590b9257221ec10f8629219939f605081da8383017485084f5014217cc1f9860d212a00d40ef8e7d04ea07fc3df87990fba1db412790b1057e018c1d481c103b6422a73ec0a1001e02547f78e7d04fa39fe12790b09cfb1d144964e79883a13d42b34e75803e003c37586e908023732739c031257921de00f800f10ed39c620e8ab29cd306540484e658a6615726a0c0311a8201fa730c57b02cd396627a85649cab18243974c1d8a0e164460e4e4d8e8a23a2092c30f024925a62bc8dd689af135c27a89689c930eec0ed4e378cd6092470fc61b1efa380e0ef92669baf006c0b389f7247136fe05583b3074936c61818377068930e605680590e3216fc3ae4bd3925a25340fd8a2493af273420789d695af2b5c78281751ea12b5e0bb81711e0527063a28908932b18241ff49698e8a290a27ac71709e9148e4b4895e89eb0d0c27a8dbf0a46154c2a68ad70142076c00d800f084e390c72381331c3e1c1602c84251e65148e2918dbf0e0a047c1a189550e9a1cfc4d549558676257a382c3431871148e3828e49068602846df81db09ea134c02c89551382380c09c8559089226541ee8dd70e0213f44898522938302b402d89c09393002c0018bd292ab0d0c0508dbf03b602b402d89551383170487647059c6e39241a180a11b7e076c27a84d300ba01647268309023e26dc4cc89f51bae156422489c11ee23d841ee87050c420c3c1888db113923d9a726c3430142076c05680591c9a17047b74e4d868625546df4e49868602846df81db09ea109c7218dd71c8e047c4aac33b12a9391e02d8059084a3d32721c059084a3dc26dfc3431b7d38261b88e088f370f9c3cd876c9c83177c2fc4e3d884e016420f8f2a9c771d245234e37815a016c02c85c11e9525a626b8968822f046c08b92a09c6b007c0078609080136c64b189e913f613f408f8db09c57109c2128fd69c4f19ec3974e2191b6135c4734e1ba5664de2442c88505e537d648d8c349ba74e0c16149c990f6190a382c0ad0e0a17024e0c0a100b207040ed8f6e92931a7432144f5987613d470d89c11c6202b42df87190b8215342a285330142016c38b8ddd1ba613c44a489c9027204d48778429136603dc1a08938939330ec27a80ad1c36170429985450a9a16fc38c89c10e2e02847188ddd1ba613c44a483431bea423c21489c90e8226426fac05b1bea380a4a4cddd1c62017402c801f001e252478f8f331e4618841138e0308423cac2008c29133e070450a422780b6016478d805d1e4602ac00d801d07520dd41b58377076609ac0b28f291e4a3c741878226929325241b9837711e52526718872b0dce02ac02e805b00b200744a48f611ee23ce431080cb068223cc1be837104d60e8c7b18f6703c606c41878223250a049a4a4c05d00b6016400f800f132a380c09980f701e63cf47a6862108423d142008c29120f252446089069ba71c5c02d80590686374c7b68e119e9204cc7974ddd8036003c181810e9ba7016c00d800f1ba643ac09a8e1f2115270605685bf0e3217042a685450dce388438b8ab3068627042c38e110e5d270602e801f001e0ff47138dd322be455c8a58ddd0c4226cc4e08c29135d374e02d81371ba6380a713c0591eda3f4c7e084211c05384605580a10cfa0b5c02e8059068238441294e1b8142386c61d84f51c561c5c2a680591c4e2acc7e84e279c6a0d0c7134e35826e458421489b7023e0cec4ac4e31814238be0ed837703ad38ae27a8c3b00b202b405087171c4238ac27b8fd09c570d0c00d800f1c4e387c7124e2780b644ac87684291c05389609a8137211925be02d80591e9625bc7b74e218142386e1a181da92df04cc79844f5815a154c2e08c3b0e2e386c2ac80590eba1b9c050805b0036003c4b78f4b2256449c21a84f5223e00dc1a181db21da04e45ea9061224a042c0878489118125be05685530b8230ec2ac80590036003c7108e2506720cfc4b7810f023e3cc44f180f71281389605685c10142016400d800f03b63dbc0998e1f1e613886050801b001e04d409b834303b6423470fc341021d386e05680ab00ba186c34f8e1b232218748c94e1b8c4218a48dc496f92be1cfc4b74e1994061cfc4fa4e178e5e3846007801d0cf219f410b4c3786fa30da704c58902c2066a4aac95f03822552701c9bd119207044c84dbf9b7e236a6fac137027237c621490629bd304dc09c905e9bbb455c217915e9baf27d40e089989ba710a48944dcb98521002460c37b239122e61b583c4900322e45b088c08feb20043fa48ff91e623fa6e1c5890e5d370607b8a6513bf277c07d4995919e27940e089949b7f1d344624db18a7e48bc28f4dad91c2232420788d29877239c3a488da987327d43a68998985301745bfc5e70c812b5e4de874d13212ace05680a109ed) (ReplayFast.packedGroup 6 0x3c447df827b08f202024f0c0ab00b20074136867b1c6d273e2978e9485ff02ac02c801d05fe1c6c2cc82730e2e273c34942ff8c060bfc3978717139e2772301c01b001e1bb430149dd8156016400d800f003a0c0c6ee81090a5e0df41b8826b1f390bfe02c8d7705fe3f124e7c1e3096602b402d8059003e006c4e585b11a261d6491d92d7079a03524e5c9cb0dda273a4e5c1e300b6016400d800f021e0424375852f0e5e3d140c48db11eae1d6e18484108c071bac087414f815a016400f8d13029e1d622f8c0590e6a3ea46af82ff8a5e37743974119933a173c0fb80d7143a02ac02e80590036003c00e875b1ade3e447e9871705fe14bc7e081190e5e0c0c084816f06fa0dc46d8819504d60c2478a8fa1007a093c0a88fac8233035c02c81f7133a28747e982ff0a5e3f041e4854b00b63d242e98f6d034a1c5c02e8f910156007408c867d04da093c1248fa11f5a3e040f1827700860354205891c8233035c02c81f7133a28747e982ff0a5e3f04295854b0e2e016c7a4805d1f22173c05680a1003e003c2f885690c06041c18280931f023c5402181df023211b47e44119879212e423d88cd139a117408c8d588c07016400d800f0212180c4e58579030e3f2423d8f14939702b400f846d0b01180e4ee873b13c117c606b805903ee267450e8fd305fe152c05685c285ff016c02c8f490ba63db40d287171ade1d6c2e7841d0036003c6ee810f0ac61cbc17f85b30a8a150474a86e51f82180c2f889af935e272c1f089e68be3180c02e80591f2202b4055801f003a19f462085f104da3f2430d8fa109724e4a50ec41d00b2007c007842508423f043ad8e2481af108c06b43cf815a028424484f281af07dc4ce80d71a8217442e98e750b9e2874512854b0aae14bc1e788d29d2f1d1c46243cf91d21bd402e805b084e44748c38429081e102c1e74a25828e107400d800f1bba043c08586ed060a05bc3978e95084e016c88e9177034a2892473c0ab0142003c00e86790cf623344738095116a09b426a9043234209ec8bb4e95803e003c200867907f939d60a3841d003e003c7128e59884e455a6a0c147083a007c0078d41084e389471ad1ad0bb64562712c52f1c49350650e841d00ba016c21384291a82175c71a854b0aae14bc46988e9223e4624207840b0dea0f3e29b8713113607960f283ce9c6b051c05680ab0142006c007801d1c6a46c476b8ddd021e1cbc18284f3093a19f48bc9045116a09b4127827d04f6466271ac147003e003c712c40107fa19e47444d4180b6006c00791ad224e46dc29781a510ee042c8be816f144b28249bc4a1d828e107400f801b001e2874297840107fa043c08586e90cf2230250ec05b084e28748d6911d0ba604dc8ab4a1d8ba2176c88f813722b1280e8bb81371d19273e181872e92470df4491499d81ae13d4455ca1d0e862862432c9cf09aa286240fc7171d0507e646684d511cd07de20e80ad014207dc213842903f2432c45590ce83f307dc06b841d03f22acc21380a100ba016c82f90a111b604dc84581db07760cdc85c830f12bd07e620e81f70846109c02d81f90ba21c5c2e9908b1bd23a0a2fec01f001e0f46331840083f339d402c85ad00b6432483090c10bb6175c8468e25075a11d424b848703f2431c83b84b9079a375c2b4857b08ba14a440f88770ede4de484b43ad815a028427941f988ea12647f881731a8107de1e881f70aa213d20fbc3d100b23cc406b853300b20174791805b1e36350c2d6841d003e003c2a0854503ee16cc2a585d30b9e174478f8f2f034a38f438284b318c238d46eb872f1e3a034c1d687511e520c246df41f780b20174791805b1e36236c50e8e711e5e1c14259842510ca34041c18f3525a249a42fe862b08121c4c45187670282093c79382491e4207dc0ef899d043a0eac184887b1e5107de1d48337067a0afc4af894703ee07e408b45fd8bfa2852432c05b00b23c6c05081b1034a3ca47248f1e8bfb016402e8f2300b63c6c6a185ad1a020c4479a82d90c5d0f4602c8f31083a396402c805d1e46016c78d85d31e3e17447978e3d0e0a12cc212841f0e2e070420785370a7a0f3c02c871700ba3c8c0ef81e703ca3c84432889b0c1a17f43898a24879f069493341e583ce07943af41c1838227fa188d26d264a106c00483d1079e1d441888a029a0318a49369325083600241e883cf0ea20c441868a038e261d7c44d41c18e76280a06bc41d015a028402c85c509ae070406b84f71e5d21865108a3081af171406b479f8e5e30641bb810881af135c0e080d7083a13d405680a100b213dc7c093c11f82108468045cd88423f0206bc1c109ae13d406b85cd10c21e7c0a08e4c81af070420e80ad014213dc06b4e938bce184a510c6530cb22882748c27d0f253a2600d800f021e042c37688c081af016426b8fd1083a13d49e08fc10792010c210805b00b23d240d2805d1f22077c74480d59cda0e0c933875324d218ac31280d501ae08743af811711361c4c4744e8980ba01647c8805b1e9202b420684b9043e3f243e2875301a63d6c73cc5790b7d070626b841d09ea017402d81c11cf24f0474484231d222acc8c3911d03be04dc9bc876b25722104206821e9d2313d49e08e909d1b02848ab8e7d03ae0f0c7464e91815a028427b9157049e39f40eb8e8d831a))) (q (ReplayFast.packedGroup 6 0x24741bb9153057a2662382c423044e10a40c885db0c8604dc8ad871700ba452406b853b036612fc20e83cf1d5245520c4c475097e017402d91012242439c0d48189093a400c124824f21ee1034889418980b6180c00d800f0e5e0c0c51281090be20624801934921b1064632182ff084e108c0a38227083a016c3828191026e2acc88e41918c062acc746915722ee063c0c883051c2d207e29d88bc8e0b2acc85f464381ae10741138423084e10a4382853b015a028445e84f7217e089c2118427085202b4050841d01ae1c1429d88bd09ee46bc2cb88d30da6207c32148bd91a61544741481f8da60174384881f0c811c1602d881f22410bfe20e82270846109c05680a100b60bfc279911c8ddf0c241cd42ff883a0bfc38b84270846035c25f822700ba06cc29d8249075a461c1b9d17703be0dca321c717084e108c02d911d083a19ac12486171406239a1b9cea50812499a17fc429084e108c113841d015a028427991ae844f035c20e80ad0142016c00f800f05fe0ff42978373044e109c2149063219614ec2788c610bb6234c09b908e844f016420e801f001e0ff429785ad0a5a0ffc08c80ad0142017402d8f1b1e461c14799853b1e5e18844f384f118c2155c4fd872f1852179c113870b0c26083c1a243738e2e107400f800f05fe0ff429780d7015a028402d83730c86109c279905f0a760702321c41d06e6003c00f82ff00b20ff429780d700b63c6c29d89cd083a02b4050805909e627f426a8f2e86e7003c20e801f05fe0ffc304860d0e2e01641fe852f0b5a14b4294811901ae165c05680ab0142016c2a5854909e21c243868373068a2afc34f86ef1e5e3c9c79a86430d5a28b2377c4bf00ba016c213905f2142425486681b327310dce06b859700b6107400f800f05fe0ff429485490e1a1c2437786d7015a0284297854b09e20ffc30687170c8e14b4055801b003a0c1c7188dbf06e60de41b6837b04d60594618869f08d622f44b58713113a1fec4948643084e37a4845464380ba016479186291e690bfe06b8597083a016c00f801b001e190c29789cf0802043c1828a290c261c5c2b182ff0db61b442a442ff883a0bfc3214c3980b601640d481b31e7128a636c82fe8c87035c25f8a290c863a840d9853b18723ab421490cb0bb63acc8474ead836612fc02e80591e5e3c8c79984870c423cb4734d339105930e606b8a290c863a8429d85c5097e107402c8717187239a452189ff1d3a152c43b8f2098731c5c06b8a290c863a8429d81b3097e017461c8eaf0932124475690a09d5f3fbc2ed8eb31fbd30e625f84751d4206cc127853b1872176c1248eaf21064b048494eaf80623abc759c1371c493abe02e907f081a41f261ccc3921613a8602c847500b63c6c82f84290932176c8318fdb209e06a4750824f20ad3a8602d80591e3600c4214906300ba414c2068e7f84924142321ca29083a035c02d86430a762acc82f46439452035c25f841d00ba016c75084290c861c5c559905f214206cc73f8fef09223ab68628ea9879a3a962148e2524da018499280d50437106c003821b0ea139fe20e8ab308ea39fc61cc03100ba42842068c388c8702b405086429d4301645598f2e9453035c25f841d00b6016421384251e363ccc29d8a2907e63a842e291fa9d4301643068f2100b63c6c0d984751d3a1d863b084dc9d3b016402e8f2303be016c78d81b327961ee42d79267015a02ac02c861b0d0e1a7c79a4a29884e109402c8f330e2e035c02d8f1b0366017479184bf083a19ac30d82491c063c8250cca190a9627f24cfc3c1030607524c0c1df043924a6494899f130228a44b1825923791b4e02d86df0da6152274dc01b24720dc40b34e7590861fbc17d4e698e761d0c5234191814206440eb4e259012052c3b5928a9ab302b4055801f1a264a240424d418a7627f432d89fe944b006c007837906fa042250ec1fb05f6257430049e7815a028424b84f28f271e4c45a811d1239063e00d800f0606063c084499d8b1a0ff23cfc36f02c910360ef827d081917c6050800f1cd110363c98081081a1dec6d5821e8b9f02ac02c801d04ea09ac0fb8f0704ee3c2a0fbc27904fa3dda0a7c27b1f31046600f800f0dd61ba420040d7933a07dc20e8059003e003c06b81190ba2176c2eb875d1ede173c7eb8421029d173e02c85cf049e3eba2e7c05b00b23d2c0d2875d1ae602b4050801b001e17c427982ff1f86173c3cf45f1815a0284279871700b201747c9875d1ae602ac00d800f003a0bfc7e185cf0e5e0c0c084834502de0df40ca837106123c5c135803d02a23e8a2e7c47500b202ac00e83cf0cfa12747e5826d1e2e12e47d1803d04f21e4a17fc52f05fd046606b81f7083a016400f800f02321d747e8841f029f38947e1411983ee267406b8a1d083a174c2e78119083e053c02e8059003e003c3478e251f190bfe4e78e88829f12cc056801f001e0bfc00189e7144a14bc1fe8e891a26053c042930f0be12896301805b00b2006c00787371f8a3d147b4872f0e2e069418181091b6249b4184885493cf12cc050805b00b2003c4e78fc51e8a3da438b81a51c6e19e433d860b012a3df401d8f1085ff016c02c82ff139e3f147a28f69034a1c5c4f0c4b300b227847ce88090eee38dc05680a100b2007c00786790cf6182c04a846d1efa) (q (ReplayFast.packedGroup 6 0x14cc25c814a9773108c2138429235e1c5c06b80a1001e024c8218177138327044824b1381da016456b819711612a462a588d29397279c05680a1001e12642788d9911ce1cba24fc01f001e127c4e54a6d8a76234a514ca15024528960d9853b024528562058808941309f40ef885b00fa0ea43bd87bf1b56361410e82f106120d12503c0a1001e07540eb8091012617642509208940712841ff407d84fa01f24f1c72f07823a5a4f0c33d11fd27761218612939f028473e81d50bb22c4a26bc5c509ad272e29683fc935f135c482479f81560d641cf418b8142006c007818b0f3e02424cecbe52699086e2eb821a89af172426b496b82ee01fa4a0c1e30ea524a601c817501f9239e00f800f0b16267245ec61b07351c160bb8a6c8c17092430b42278c42053e99c81478836042e005926681af02b408580a1083a13dc11381470e0a0f3c38b841d01ae165c02d810b0aca159c29585490e12182c0a786030a6630e4323805d00b212fc49388bd083e17247c68fc70c52285245ec05d00b23e447ea86291a0228c2305c0ad01561a7a301c0590b9f3da420f8f6c879f0164181c5cd1f8a107c7e9414f81ae165c02d814700b2089c382810b0142076c1dd8bb903ae06340bf83c3075238c420e871723f6159429585490dae0d8c12484bf029e063a14ac41f1f21066678a841f1e21063e7d4841f1f59053e2e7925a8217051c11380d7117a053c0858303083a016c02c84bf0be20f3c7958f451ed206cc29d85db0c06063c2e68fc103320a547e28f1113c200ec7be860b1c6d0f3e02c84211252176c7b883cf0823093c7b243cf80b2016c49485db1e7214ec78f84211ee21c5c61c85f1097e042c1818597083a065439782491282239c208419580b2016c79c8c39097e165c0ca83cf0c3639a47b549298792107c25f80ad0156016449381b30a764f2c40a841b0c3618a434f8fd483332a44924828f0331086e430872e829f089c0a3810b01ae06a40db88bd0b8a165c20e89290bba053c2ab854b10c2086c0a8853b13fe196c50c421b883a051c113810b01ae24a42cb81b70bba086c430c0ad01421274279421b90c2051c02c821b1e3121860a7854b01ae165c0db8227028e042c49485dd117a06a420e80ad0156028402c801d0492093c279867d093a09b40a8821b0a763c347858f0704ee24720a7c0d70b2e06dc1138147021624a42ee8059029e3cac210896b093a086c77f414f917a089c06b8597083a006c007810f060a053c32386210682158c369861510c2266602e83ad8e1219020a7c14701ae107402d8059029e14cc29d85630e2e3d320a7c0d70b2e06dc1138147021624a42ee841d00b2053c1d6849d04363c420a7c41d044e051c06b88bd029e0a540858929097e06a41e493cb097e06dc2cb80ad0156016440a841b0c3618a40ca869f1fb125ae20e83ac8217006c00785d70b16163c08587049253035c2f88227028e22f40a783030e5d249e02d80591e8a246620f8f488b9b10942e6481b883a26ba382c0591c7a3cba2f8c597015a016c02c801f00361b6c36887190b62344c91d85490a76206c4f8430380b2006c00786ed0dd6043c6a1429580b2006c00786e70e2e15442ab8f331f8a16644f1810b07c60f7c2c789f908b6273210dc14700b2006c007821b0e2e155c1a0810f1e65086e1138147117a035c0d48151097e016410d8fc504923df40ef803b24ce102406a421b81ae089c0a388bd0352054429d84bf079200f49e580d5102a086a0cac0ad01421ca42ee84f30cf219aa0a8c41d015a028402d80591e8a3c0420f8421007a3d247a684f30492093c23a8f3b081a3d020a7c4bf035202ac02d8059003a0a540a78f451e363d3418187050e2e0924512816f06e206546d88f3b049e09ac780830900863d040a88f3e852b016431084211e560c0c3828ddd06ee155c3778344829f14ec0558059003a053c180829504923ccc78c87051bba090c51283710a963ec4135891d04f23e9214ac059052a17c41248f32829f14ec2cb84bf0352171448c814f049e249c4948941860606543824929835201647908f271d3a4962493c7270e421cac05580a100b2003c00e82750be2281c7908f2704d609dc79249198e5601647998fc51f0a18641818ddd144a152c48c894103f627e20a7c717124e093c39580ab00b200747938fa91ef23c341818705144a0dc448c826b029d249e39687210e56016447384111e563c447be89dd0076272a208c72b00b2006c1e4891906fa0dbc1bc870502ca3c8478e81df0086104408b8d8c92332474369854b0c2e24641f1892691cf01642e7836d06e21c14790827d1dfd22f60a3822701ae107402e805b00b2006c0078f3d1e463e3425f81b30a76107c2108f911f2a175c45e83031bba289412481090a9617c41278371123a173c7c448bd80b201746ab868f015a028439784f30492093c23a849d1eea3e2478480431d211c1600d800f0211190e18788228c07063c39743739412018a17fc27d010106462ed8ab28313186c33541478852109c21180d7097e089c02e805b028e44748c391af036614ec38b824906e5051e0c886430846089c02d85db028e416c09b9086828f06442ed82ff0b1a171432180610852108c0a3822701ae006c0078603031214ec09b915b0e0a1cbc7448303144a152c50c8109049e) (ReplayFast.packedGroup 6 0x166425980cb1f622afc12188c51f0a3644417874b09b903fe01c870481ab1c5c06b800d0266069425980cb083a03541f985630a66052a06ac0d7001a04cc38b88e9083a135c46d81a5084a12cc21383dd0196007c007840111be2a4420784070a7a14dc389889d1136219c06a80ff007e07940fb8d910f661d1c0e441f780ba016443b41e5883a239c0d2813300ba0164701868f0f3e3c2207fc05d00b207947ba40d583ea1802006c4250966109c20e80d7019603b402c81f7001a03547218f050e2e093c2b285671eca146c07f8491183a3dac1e68357084e390c38b80d70196107401f82fc81ff016402e8f610142007c00783ff012a024c2f9860d04ea05bc7af803f03be07fc3dd87c10f7e4ae41d087dd043a03fc15f830905e20ea41a240d58232028402c801f001e356473e81d71c6203541fe83ff0a5a1cbc304867b012a3c6206ac3bb1ab2046402e80590b2a1cbc25086791e123c6478787170cd606c418788bc801b07dc2128427083a046406b805911ce00346ac85d301aa0e4c78c8a07094207444e743938966046402e80590e2e09241c984a10c1219ac7848f171e0e186c0d98e0287271c5c6ac84b30142017402c872f078207544e7837b03063c2478383451e0600fc0ef875a81ab174c20e88e7084a109c08c80d700b2007c00783fd07fe155c1c98f190492035401f8f0687273564050800f140e02540e8867b139d035620e801f001e0ff429483ff1ab2109425984270232017402c82490c1223cc397857b07823a6c4e78f031e263c2478381ab079a077c06a400d883a239c21381190142016400f800f0c4e390c782800d07fe02540498609239d003621380591c86003401f8356801b01642138f0509223dac1e6805d1ec21074721871709a6032c17e84f90ac614cc00642fd80b201747b0866b0c3609241c98f5e83ef12cc21384d301ae032c0558059003a01dc01c82fd088a10342a584691c863dac23c841123e219f4136824f1eca09240fb441180b201747b0841d003e003c1ff88cd0c1a3d7c246841088d3171420e801f001e174c23483ff0a46198c4eb84d51432103c5164523884a109c02c8fcd1c5611e429d89cc88d3174c03b84250966109c26980ab00ba016400e847523e219f413685231f2a3f347d284691c55148e02e80590492093c0fb8f891f5e3eac7cc846983660f344a041f780b207dc3c9440d8a5a12cc213841d0232028402e8059003e003c00e88c11ab239f40eb8e31078605bc3978e21121a0ffc23a867d00fe11a43bd932512d21c5c33585650c3614cc19b841b0a460f3408d8f8f1f5610347bf4969884a109c02e80591f2a3ec42468f84921b1094213805d00b218243078f951f9a3ec47c284790919230602c84271ed611e4486444581ae0bf42968039084e107408c80ad00b2007c689844510aa230423a872f1c622436721824f1eca109c721805900ba3d847108909891a0d5a460c41d10aa111400f80ad1a26035c17e852d00720464065800f07fe1cbc2f9842700ba01647188f611c8618341278f5f1eca077c13e81ff13821eea42ac0ad003e123c236444581ae0bf401c84b3084e107408c80cb015a016400f85c50aae215472185d31c5606cc29d88c108d615a422285aa9183123c460485581ae0bf42ab801f015a344c294852d0072109c20e81190196028402e805910aa09242e988f308ea123c6bc88c10782093c29d81d51f5e3e4c7c1837d04fa123445a48f3803e02b468981190142003c1ff846b0c1215f44cf872e90ab035c17e8557003e02b4296885508d6109c02c80d700ee134c07685dd0af22b5c0cb89090e76243242ac42700b201747b082fd003e02b4689852d007201dc269841d023211d424785dd049e3d941248f5f091a25a4589448d83be0bfc206877b0236215217ec03900ee109c269841d0232032c056801f001e10041fe8e951452344c2468bd31c6e1c5c30285630a662304246801f015a344c0768d790bba15042a285b30dca375c17e819711e62c4a460c01f015a344c23a80a100b2174c6bc83c103aa05bc0c188c100fe0d143bd830925c227ac09381b31eb938de20e8119084e3a5400f80ad00ee28a4689800f07fa12345e984750966028402c8e430ba635e471583c1036607540b7934697a710742b3871717a6390a514c41d1d2a007c00783fd09a6028451491f10b2a159c0eb87171c8528a600f800f07fa3a542544877849e3e223cfc1a5083a046406580a100ba01640078a2925b207240e2830907520eac0b781711f16024c7a9879f10bd1d860d284b30d6a1d82006c41d0966032c05680ab00b23dac72183cd10ee3d7c01f81df001a205425e841b26ea3dca1c9c1df0725385e27b8f6c93bb093c4ee4ddd8af2059a6d8c5d70e5d0d5e1248f5e85130d5c1444d8d834a052a4a0c9411cd9361692e825c94531edc3d992e1145134067ea841f1f8d2f9602e8059052b0a547c649cb8232272a205c1a501964d343b5876f2586209c205926c9773109c2148033019601748a5915f0492451c0ef93790ed6270695c8d910812087a2aec0d7019610742ae852d1382289441384f51cc92706019927e8abb10a4213842301ae006c8d787170aba16542c38167228a05c44e0455d8846109c21491af0e2e069406b80cb083a02b400f8bb90b12164c235855d2352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17488180590b62028439783c103aa273c0b78a092009010602d89270846109c88e400d801a01042118427012606540cc8e590ba6035471a41998082035c09a840a832b010421184270852003404991af0e2e035c09a81e4812710740c8809283071bac37385668127107405680a1012613da07fc5910a61024e06b8041026a108c00685d10816024a06ac0d7008204d440f4093a2b206cc25f853b1c49010600680d7019603b420e805901aa04cc0e080ff0126060c26985db0ba23dbc7b486d3079201042108393032a182c17e418381ae03b4065800d01aa04cc07f809300b6180c2e98183031f1b3436385488307016400680d701aa04cc07f86030ba6060c7e1841f1fa1060e06b800d01aa060c09980ff0c0617645f283cf01da032c049854b0a66070420880a100b206cc25f8303049e07e40c7870d03ee066401c8e6d0ea24d3c187830d13c20752186c0ab00b205bc0e8807d04920e947bd4303897e06cc050872f078207541bd8899068907e60fc800d17ca06cc06b80cb097e03b406a813301fe024c2998751061a180c2e986d300b217340e0805d1a0219143148311146107e605680ab0d3907de1e7841d0142016400780950cf60a5c40d8e1f0cd5060e07680cb026603fc04986030ba61b4c2ec83cf0382104420e80ad015601740fb86790cd61c2434e864481270704208841d015a016400f85630dd6162c29885090306180c2e98303083e12cc7e181b30a76024c0fc83cd18823efa049c9f1083e02b40508059003e003c4e6846b1f7e11e42b681991eae060404943038ba602b402c801f00363f447e081b3097e14ec1e489f103f227342358fc90ada11ec7ad81990302059a0fcc3cf083a07dc33c866b0c364d820fbc72f23ce0f044e741838382107402c84d30bb617447b78f6908420e4c0ca818281ff070420e80ff0ac9070620e80590e2e0c0c2698191072610847b440ff81da107405680a10382159c28385310b2616440eb84f10c05035600680d7083a035407f81f70382159a0fbc0ed0142016400d800f0a0e14c42c985910b0a075c458816701262b5a0e0c41d00b21c5c559830281ff07e42b240d5801a016447688e90e2e154418188d30ba214ec7e184211fad003606b80ff0e2e035407f8717001a035c0e081f71d0507061ab80ff0e2e003420e80d7032209240e081350bfa079409a8033019601742e98a91080e14ec8c7917d1b221dac9a641c1883a104407f819106ae1c5c0068059003e003c1d085d31fa214ec0e0854b07a10e8608c8191049201647c087170142007c00785671c6239f40eb852d0e5e093c1d4816f0c123eb442d83ff09423c521abc41101fe1c5c20e811906ae10341d085671c6214b439786090cd50e8600683dd01fe191c06b813508661f2c450805d083a064402c8f910e2e174c7e8853b0742152c4fd89ff0c561c4a1d0c41d11ce00341ee80ff0c8e035c09a84330f96228402e8119032201647c887170142007c00783fd1d2a0e84397862b07821c4c0ea89ed06f603dc4a6440d883a104408c835701fe1c5c4748dad0a6607944738a911d2a278a1abc0ff0e2e191c00683dd01ae107400f800f03ee23a46d688e10a661bcc389889d11420a2c3e5843303ca2a446308bb9119e121c5b388d7060313fc28f41f78822107408c80cb01da02b4050805d00b204d47b08f6d13ce272c1278f051eca00e40c184f108ea24220c1c05900ba3d842088db10ba225bc0d984bf0a761d44184830f1b7e3d9a07fc00d083a035c07680ad0142017402c80ff03ee04d41c9840d06ae060c1808f611eda18845188a2107e613c42a585d113f614ec4b74301883a017402c81911f221884518865b1459060e09a841d081a0d5c1c980cb00b2186c0c189e710aa3db47e484b9079a0c042a585d31a823f42180c05d00b23e442b28e7d0a660eec20d8fb9102206c41879203024d060e09a841d081a0d5c29684110232028402e8059003e006c007872f03060ffc2f38c290c261c2c1808dbf068a0f041bb836b1ec23d9c0498165061e2b5c47b4183883a046409a840d0a5a1044397861b015a028402c81830a9638c470b4183883a046409a840d0a5a104439783570a5203b402c856503063db424385d11ed625bc25c882d03664ce20c1c0ad0142007c0c885d3078207544e7818323e215f4620440d8822046400f800f08020ff474a840d0bce30a44cc87150ac5104602c8d590c4d103602e805907260e843108f9103223d821d0c9e901ee03cc48343578e2a10742ab854d09ea14ec1ab89f90726195c4fe439380b23f4c0c88f7086af02b4050805d00b20fcc61484f113f63f4c3108f9083ef3a0c0fb85570a9a07e653684f483ef3a0c38a841d003e003c2008c291b5a154461d41e59c9a236a07fc0ff01ae04cc72680ff0b8a035c09981b7083a04641ee805b003e003c38a84f50b2e17c429d88d30a9a1b4c2a4840107fa3a54467861309f6143c28f8dd710861fbc0f2872f092a127c2ae8b1283cb07d406b830111fe0dc440040ff81ae04cc20e801f001e236c07f87150aa2155c6e58dac81ff035c06ac1331d05003606b800d026607e420e80d7001a04cc26b88db11ce069421284270232016423a80ff01aa3c6424884a11f9a1d847d881e5007e090c7c241e5879a0164213842500ba3e5406b813309ae) (q (ReplayFast.packedGroup 6 0x7b4156827289372e9c39d8ba4892b391477a85c91dd912360db8e1288d319246fa444580ae2dba21fc1ad1b65104670a8e0e881b06cc5da43038dc20c0a205c0cd12510bfe01d82fe881310a42e64407835e27ca1f3c64b1ad90f4625c933e86df16241b743118b0a0c421e7c03912d50f063248c3486f316244e94289855e0a22109c37904250e86156878287274b6c236850907a614c21b9c629038107163b887a30b9607121b7c1610afd0d660b0857d0dc6482a1abc1d112490c460b08150861b1b04179430386c60da41b7878a85fb272411142e18dc2190210dc3bb1a9907f61e4841683f302e404b41f784ee115a0f3c4cd03cb0ac434d41c1939228ea0ccc3e5137d065632b86510cb6347a0c9cc9f07c232ca0c8c6490cae195464e418b992e359464941718b060546284857c827f17bc0164119874e0e941b5920a81af07b43c440d5808610ac2fb83e6815b132c73c409381c24bca048c697015e1a6203ed31702b5010606981ab254100fe025843f00d9003602d8059001a16c420e80a1003e003c049803f00fa02446a38f39032239f40eb80411e920ea41e1816f1c8e3d048fd82490a5a3cec397885b0c12280c780409180b601642d8841d015a028400f800f0846109c2148119012213c4020912907fa0ffc2968e548123107405680a109ee1074211842701ae035404840d78142016c2ca80d703ae43aa06bc05b032212548734091883a02b405084f70852109c02d80a121d644a480282491cfa075c12790f9075205bc42d911480fb00fc049805b001a035c20e80910066109c09c807d08ea04fc5599005133a25aa09fc07d083a04fc24f849b008104fe20e80ad014213dc20e842301ab046402d80590b62217c020407d883a04e421484270066016c05680a100ba007c00784f10082440c89483ff0be6183412790f9222a077c9bc876d269e1e6403e81ff113e4012048c1b7007e024c00680d701da107405680a100b6016400f800f01223c040bb80d509e201047a483fd135e14b40d040d581ae003402d805901223c040bb81b7007e024c076841d019e26bc5598f48819f16540d0409180b2003402d8d47007e024c2d8841d1ce201047a4849f09ae217c432403f8126003420e80ad014200fc1ee842309ee249a01fc0931c62016c02c800d0b62035c20e80ad0142033c79c8f45007e3d2427889cb08ea121c7808f47007212e41e6896b0eee201422e85691d364d2479b403f80b2003402d805d1e7a035c2598e4709ae092479d803f03be093c7a080d51e02062c0488f3706fa05c448240d589ae035c0bb827d124626ba067ce3100b603b40198427085239c4894824921f243ac6f493790ed61db49a780d52572016c02e910303be087c204807d200a062c86d80cd1b2101f60bb807c8127003406b841d0126033c211813f023200cc2eb85d10bb6171402d80590b6202b4050872f0436279c873911f200604e40d48d150e09046602d81191bf104fe2148423006617442ed841d0156017402d813f02a204e40d181a7035244ac86e911b220a09241ac83b3073e43ec1848aca82a3016c02c85b100ba006c87390e121de43b44e58717049e09240d781b51ff2438c86f90d321ca0d640b2816f141104fe2148423006617442ed805b00b216c420e805d027e439c87090ef21da272c12784bf1ff2438c7368809269e1e643b580630492437c0ef827d00fa03c40fe413f8846174420e805b027204fc0c98151223d064e02d80590b62272c8038151897e216209fc139006617140bb8372819f024c2e885db00b6016400685b101ae10746a38f391e9630e40678db102a204fc7804151897e016c02c85b10142003c4e58d9903163d1423a848b1e6e0f247a380cd02e215b422e882102ad04fe02d8059001a024c2ed85d11e9630e425f8f390b8a035c01c8177027e3d3402c800d00b6017479e8621097e05447018f3a82a30164006805b00ba3cf431084bf04863d0411392670a7214d4160839b05c2079c36287a30ed2071c1d58316827f016402d824f1e8239b49a7807d04923cea067c5db0ba2016c02c8f4b1872017479e841d13ce21840a8409380b6016400680d7083a017400f800f0082024c7a48f3d096610947238717049e3d0409f8e950c12152c1ff84a10cfa09247808f3b007209f40ef892d116a033c48e413f80b6003402c80931e9210742d880410232239c723871701ae017479e84b30142006c397813f24120df41b7837903aa059447f83451e723cdc2a5830902e2068c1cd840f120504fe0068093083a010408c88e700b601642d88f49084a391c38b80d7049e3d0402e8f3d04923cec0ef872f007e12cc00f800f01223c0413e892d116a033c48e8c610a9611d420082ff0be603463bd87bf03fd0246050805b00b2003c0c5809501223cdc2488193019a3d1c79c83cd03464a82067c40f080e1bd4933821f0e261f1444d88a30ea621143b380d1027e06a429f4093883a0034020805b01ae03b40198427085244a438b809321d637a406788e881ab093c88a40cf801a016c213805d220610a489480d700664d343b58249257243e40ef8acb043e1bdc20486250e261d3c44e80d1019e223a049c71700b6017488188e70232007c007824921f2077c1279115012618241ff866b08ea128430d9005043e2d1c17f409380b6) (ReplayFast.packedGroup 6 0x1d6c39e8b59147614dc0fd89fb17f224f43e5839704aa050c1e2857105762ba442949fb93f60b6c42887970ae21ffc0a18a30947714b40e8858f06e20ccc55287a117f1244600e884d8e7a3422423c59706ae139c2b1433f8a5a07442c7837119ee336c6868d3d09fa22d465384e706ae165c55487a117fa0ccc3e58ba902860cfc53247a189fa1c0408f87a10a7e050c423819b05162442381c6fb0dfa2f3a0f7c34303dd17f628087a083df07bc2e6433f909a15c20f7c33f0a5a175c27f81ef0e06156c1ce85fd0e82313c51d8c748bfb329451d8d3283df175c27f85690a5a0dc437381ef0286156c1ce8a6b0e82317462785a307c617f42b84a6b8bc22d6c65283e30a3e20fc3e383410bfe27060fd8ba6873b1d2c39e88b518a10cfe1ce801d067214b419f8d070e7a340a383c0a50b850cfe38389c117b2337c546833f145a2e324e0c73d19c613f445a855b191d1c1e660873d198900761b8816106c60e6400e439d93821c1c1ce801d011127064e0808981120dbe3a0874b1a150226633873d18c500761b889410a5a058446f8089003a02c423185b506dd27061b881611381298e5e587a1151129661f18c86949714b41b8858f0e3619fc4c14a4798b21d2c66b4a3b87c6193445b489b89fe140465f41038206226a50cc4eb09c602c24c4c989238127ae4f5853085e7286417942f983f60be44df46bd8876094a2f6c6bd0bf504fe2f6813e8beb1bdc2fa49f38bde0894320482ba37e0fa429846c1902e1fa417d82f301da1b044f98530903309546fb41f186e225040b0882b11be482c06b81f08b73035c198420d84060834016426985b61bf440c41f186e2058490581f1005616241bc850f0b721604134922308d923662918cbc9137083418345f585b61d7c46c85f511360bcc2fb8712910b0b6c44247a18e021e824e2c9c50fc928c6488819a91ff23fc0584a2d85b6207a514c85d05e9288609c8f468ec714043b14a1992ba26fa347c68f137d22c6600847e833322c40cc4a078cfe1cba4b3c0f712cd280e27f88b58cae22d2491c371004e248a046c08d019d27fe1f188d893fb0b6c07b82f493f70b6c380881893f3050c0cd42ef85de237a4fbc053115d27ce1ee85fe93e31c6c6ce88de88cb119448e49ed892606724f5c3f507d224724f4c65705b6279e0fd891e93c71f9c3ce45758aea217e4c48670889f164c0b0844e8c03114c23f451987c603dc28c452388a60f941808601107e050c3e8885f241514660fd852283df1c6c46f920b004e00ac28c81ee92df0054013896e93c30b6c27f922c93af066c0ce89d3809a043a4e7c0f70a45244e27e8912939b132c96d49cb898a4b6a4e2c8490ae125be087896e9383482c6178362903f03dc40f49b3899611b24d7c5e70c29267e16d8316933b1c2c3204999913a1c4a4b7c19b033e02d404a496b89fe47021fec01500560ff24b4c04b04a5256e37485e719dd232600688c89273003449c494d80e200644934269803a07cc13480b0928301c401188de925b190431d82290d3924a612183c4924f0d8c1b280731239248e0ae88de923b0bb4177802c923701c4037819e921b066c0cf80b503b52426152826c920f0f6c0164905801a2712481c3d308d923fe0e683c491ef1c2c11585e70cc618f2382c143238114b6296870506861b4a382c52d11ee0d0c38248f78e7a1cec1a18d1691c31ba433c889e8e0f1c1c173837106c20d8c06b815d11c123ce17988ed8fce211a474c3d308e11af635e891a91cf257461a48e1825a0cc246fd20b06c60abc13648d785b603c4915817a91a7471438948cf81da24d2466c821137d231636b864091830b9c1b448b79162252a45ac3e312b622c645b886c914713f467048a181ee148244fc71b13ed22661f28c24911f2c3459f811f14c521de03d817c90cb03cc53548618d8e1b2c31d485f84aa2ffa42cc7ab102517ae16d86ff0ebd0fde30c861307ee17aa42ac00d136520864ae82fa8f771c2c3dd481f961e299240dc2db03f60bca402c2db05e50d662c4837106b11e4e17a87930fd920062f1868b0ce10a060fd807b05011f2e1b582e7072e0d8a3e0c31510ba24d217cc95d05f11eee11586408f3f082c14d47938ffe149a3c5c14318611e26262846c8f070f9490b477b8e1218ea3bbc71b18091a5e38486448b230dd434b43f58b220fd460547698ed21d0439d8c648ed3319c3a38d0c8ec33294699864d1a4d1d6e3a9873d0e76335a3a9ccd90e86336a3a7c6d30e0a1cf439d8d168e0b1b4c68c87431a351b4e39f87490e8a34f2362c6c517221cf45c946c58e7e1d245d346998052005c087469785a20a8a347c7ff10d919862f386630c7518ae44e87e705160bd436185208a231444620460d8cc2179c306462585a2082c151460d8e0618ea305c0f901ee2962301c5130dc9180627f85750bfb213428f41298a2604a460d45f18d8e1cba2ecd32b0789175e2eb8c5b0e7a315a2ebc7410e963362296c5d70e961d3429645d78bae1cfc39e8c688baf32043a48c6a8b9b31b45918c7885c70b8c39e873b1a6d0b8e1718d3a8b97172c39e87431495172e523873b148515962b2873d0e962dca2b2cba70e822dc22aec73b0e862e9a29ecba90e7a2e9229bc49b0e7a1d0c5d4452d9a321d0463445239cea149a283c65712b5135e220863e893f))) (q (ReplayFast.packedGroup 6 0x25243ec13902663d0243ac741135118e631c86e490df0ddc0e88bae8a1b1424286923890d306840ce80db1aa9213602a810e84ff096413f48478b6630c2339c97f0ce520e693d80fc90571fbc452871290370fac28585308ecb01d43b24803870e0e14581445182be11423fbc259069d1e5e01e898c892733842498cf08ed32f5c0ce476587a600b22f4c4710bd20f4c30b470d9a2602121edc6e30dc20f6a381cfad0846469a291c5890a2e057c291868f93661602291c5890a4615f4236815f2401180e44d88a319850ba638582e90dc91766386860285d30ba42ec45f580a221a22ecc2eb0059173626384f08b730e1c4cf40df81ba037c37245718de21c0a291c5890af513f6043819c88a3145c2be43f58e7631221cec39901610de61bc874b0e822a9a1bcca750e7a29e216cc02106f10666384863c820729dc3a58aa4803b14b42c783710e360664375872f0cfe13f419b852d0b1e066427e81d10e361bac1b8872f05b2152c00e81030aba1c4417185e10e7611443fb839d0e862fea1cec1fb0dee22143a1850119e90b66284839c803b1c6c296858f03321bac1b884fd0e5e148c00e867e841b047c58541f1a23a109c7a2401d866e14b42ab854b0aaa163c482801d05b20fd410680ed03e234145fa8d3b19e22a8437e833f11da0bd20f8c5710b721c0c4fd873d16b217844f382f50cae1f940f88cf28b7316e4653401d8a5a155c2a5801d0b9a2d546828bf51a7633c455081fb0dfa0b6c479833e8b9b15542ab85710bc2155c2a5855513f616e4381873d17f233cc55282db067e140443a45b996ba34f44f48bfc8ae334245a28bdb13d23232291c1990206148a2a0c7010a02114c2d18765067d148e29684658aae14da1fac6e307ea0584232451f8de21bdc5fd45198c9619545ce45078a5a0dc4284816111be00ac2c7831110fa1602232c6e3140211942c044fd833214b42ab8c8287b70f6c48e44eb8bc219c2106c6e306e2246c4f54103867a040a101c64d1a61040e0cc820d05ca0dc408383071246250429686eb0b1e1c6c397867f0206080c2aa800d0e8e2642249c453195508360cc83710a5a1bac2c7871b0e5e19fc1b882e5020e0c1c49189410a5a163c2aa855702062414101c203105608320ccc49303321c44171433f8b460cfa249c1990e861cec24984eb066e2fea275c1990e221d6c3a1873b0a5a124c0e8858f06e21c6c27e86e30d9e0b943978ba70cfe13ac1ce84ff1a1513f60cc87110eb61d0c39d84930a0e14645d384fd1a15141e0cc87110eb61d0c39d852d0926163c1b8871b183219fc00e8d0b09fe147c2a785071949147e55381d10b1e33d442387a08a33058400e896e8a0f0f8c32c88b689fb13fc275c5e10be9124e6078198867f140490f41ef87ca29620ccc19903de1b3c296858f06e21c6c50382e5067e1d6c171852d04d2153c28c433f85ce1b3c16c86e30a5a163c1b8871b19060744397875b073a0b8c29681d10b1e0dc42f0833f0e06213444d875f0f2e20e4401852101da033c0cd849d02862b041ab439d86e205844f6858083df07bc52543798022043c48d41ef8a5a15441a185cd068614b417382e505b2175c249837909fe156c27584fd03de0e743a08b5a89fb13fc0fd868f07c60e74652847f8e82313a1bcc3790ab611fc1b781ee88ff07ec27e83e3137e21bc3f7881b08fd13f6647874118990de62ad837889270dc42c7871b13061b8c0b08c150b02124c2e9819c89d713fc2f084eb17122ddc5b1870113fd13ae3a588b516d911fe5e08a6f07c603dc17c43798bc22e1c5c68b5f16ea13f438092750a0d07c6280875e833306642ec82e306f206640f885d906e211fc275851f0a462cdc64383e30d1e07ec19e8b7c8a3f0dc41bc81f1033217642968269109a2362275c52d0a9e066223fc52d04d20dc446c87690a461d0462a4379833207c42ec852d04d22cec6698ca91986114c1bc84d3148e153c64583e108fe20a440b89bf03f60cf45c143799952334c1348cc308a6291c1ab85b70a9e4b6c1fd8c8b07c246a421384251f7e09448d542698b660de20f8c1990bb20b8c2758c8303e214b42f0875b04d2139c28cc91109fe27ec1f188b50d1e0c065ac81fb174909a629681f103a2248c2c7837106ae165c2a2854f25a6275c28f814304d22d145c78a8f0a323232134c4ff0ae2214441e830107c6329c5e1826916f1147e49e83970b7113ae64181f10eb62444376852d03a20dc44a085cb0a8213ac271851f1431150627f852d06e20d5c2cb85410a8a153c4f881430ae2214441e830107c627ee653873d194524464268d0c8d1f1a3c18045d98aa214b228fc3990bb20d820f7cb21164a280c58e41998a5a163c1b881ef1496320c0e889fb122206646788cb51a76341427e83e50b46147c41c88490ae2050c3e58bf50f422a820ccc37111b20cf44b781431462148c1f28b4519c206645c74a31995e32ac5be889b0b4615c4428883d14ca2a0246cc8d91a1925be296858f06e225bc46f49118a5a07bc5258c8306e2163c0b0891093f707bc5258c83197e336c6698ca913f6050c0b08cc31136168c22991c110a61f445ff8255127a298a4fdc52d0b1e0dc4488c8df067a25ba0ccc4fd03f606620f7c1ef05c6320c00e833f1222226c4fd873d19e527ee2f0852d03a2163c1b886fb0b46) (q (ReplayFast.packedGroup 6 0x5ac3118e7e82d7069c40482c10f661e940e481371e623c8c29d830f0b561d442b4816a824b255482b909f216614ec25f8124911f05cc0bb83a920ee3c740d484bf085241e4127906f0c46092483446078ba2003a2d6c3bf0951169e94185a689531cbc24b80c509e50276297809c865f0f3425c8414813b05dc05983dd0b161bac2d685550aae0cbc4bb9209183202741f989fb0e862c9c6088b77192a0b7417c8ca0813b181c04e432f801e14a42e885570aaa02cc2a5817702e6162c37584a9065e223c3a18a7a911f223c24b817702e605bc41c88d383723982447c497002600a41ff867b0c0f1d0c642807b164d0cbe24b85ad13d63c744889073026204b400980290192038c1ff860f0c0e41a437283cd127a0cbc83544a98aae27ea0dcc4c51205003e2aa855711a6003c4fd409d965201ec643400f8dd6162c05981b70aaa152c2ab85290a5e234c04e872b0bba05dc0b9816f00ee28a40dc867b0cfa003a0dcc0b30a5e152c2ab88d303720836554873d154906e60b98177145227ac4f88f2f1e3610947998249066e093c790820d04fa3c9a04ec1770b5a06dc2ee817302de01dc2e289770e5e482460c888f12b628a44f5924b0ad215e425489f5037227c47978f2d096602724faca8100f629824f8c4271bd1256e0bb817302de0ea45bc8c13165203ec1df87e51b3e0d549b5827913e9223e0db85dd0752223a469c0b302ee06dc2c5852f0b5a14a42a585550bba0ea4375873b11a625dc3979209111f28ec0bb85ad02de01dc2e289eb249605942bc80130052032407384a907fe291c4f88f2f1e363cb4447847912b632b42078cb293e305dc213905f13e20c244474a47965601ec6444a3b82ee05cc03b81b720ea3c7451484b300620ecc6d381a7278d234e39d81b702ee05cc059854b11a61bdc37a833717a1234e2c5852f0aaa17743a18ca511a628ec51448d387ba0fcc69388d31a7128ee395816f00ee28ec33d800f801e05944ffc01313fd28ee5ad807b1975234e2f0865911a617e2514d075084e3c72503c743154d007e57f80fb1631003e038867b0cfa003c1ff801f0052281a007c071001e004c503c1670b6a0b4c063839d078927c66f489f120bd27d683789eb02ca255482b80c913e125564aa887d1e4d20e682681371e3902ce2a580b30d1b0cdc09840b393da02fc2aa80b30a5e21bc05e83a90b8a146c11e8251048e27d431f8a070d1a20e451481a5222e445487f8621084a3542514ca292162424c85a909f146312cc0ef862124cd28a60bb8a03038e445c87a90ff0f6e18846d593649073446450190b68d1b28a4518868d107205dc501885b21f920e6866909b0966188a346c6290982499c3468623000e43e441c9094946328c426086230d1a459a518d1091406429a514c63f0136069451d8a3119ba1ab43f187ad1452137c21291069463069487c8a3120bd28ee0d290fd20ca28c60bb885a945318a43568aeb03722a72503c63f140e28c451481a5200a402c80486ad084a18a464d4a31a0563f8c7fe902d205e1ab4212813314f528a651484b309824122514ca291fe6411c82586ad0c522a740999008945318840858e03084a4082503d001207a410481f9029034a12cc212861d02150ebe0f08277075d0836530820d1679223e447807b17922a0c08f8cac9407032c41c49ff80520ffa4facbab13d920e60d2813302ee00e441c81c893e306945ab812093db012c8f449eb81c204b24f4c047021d26fe05d81da933b187c9b287cd0f7a1972085d3390216105235cc5e7133917b635c85ec8b7316e44df8b3693cb374c03341bd80ae06f410b49bf8e862cd24dec4b109b5267e02b82168b730d0c58f85b9165e15444de45b9933e2bec4df8b2d0676297458280f70e0216e459c49bf937e155c59945b985b60d0c52e8b1f023e28a42dc49bf86861d3458f499f933e0d0459b430786da0c1a4dec74d1665267e19e8747163d0f6636f857d0b020f644d9446b899611aa4cec6630c25264602b876481070f3425c81ab279639b40b68689269e117412e814d0105263616184db0f5a1f8a06ac47701a9221e05f8059110d260e03982ad016125fe25c83cd082525ee06681a302ad25be0708ddc876f0edc397495f836625ea4aac139026e415a0a8c58502a113d6334874509ea38624a6c135027243b227ac66909ea19a42ce8e3a928f050c07a41c38982077c425406583862c5403248ab8b26487227ac4f51d0919a633488aa928304d40998f70927b00d46c893c291b70b6c51483188cd3017402d801b001e19a44a0893d0ab2236c4f28341128e043c07b9052927b250419d893d12bd19a64aa8669001a26f449ec55313ea047c46d466991b624f43348941801a26f249ec93d0682251a49ec2f1127a00342ac89bc927b251c00d800f13ca043c07b84f50142016c02c90631e3610a431084bf0686076c82781a924dd248e02e805b0e16267437083308c4b0dd431248478b06211a228c58908a1246e06c812c922310d46ba44a7834e2ec2252c4a70e521292479c629097a4c74110484b8c52212c98248ed8f921dc499a8062801304dc52984272406209c004800115890b4e16982cd01612366023806c916f030c9ab48b5a46e1ebc07d48a585460a84166827291471b5436b80ea91370dc40388073014e29f44a648858166) (ReplayFast.packedGroup 6 0x45c30d806f004201cc038859b1e2e3d747d1834d1022203434492b519f235147c1816f02ea47f4798481180ea3f2c1e684b90152027c0128011082a107421084251f863f44200855709ed166e0d8861b00ea009400884bf0a762044506841b08320f2420e8fbf080228042ab854d0b35283625f93389023186c4169325097e06c493641178c3601d4037807300e23c3c7db8f551f3620447a181171f75204603a8fb700de3c3c01280111022156c2ab84010ba210247da84a5136311ec4d8481180ea3edc0378f0f01520094386809f002201c413785bf0b82161c500855309e2100c7dc840d881211e44d841178356034c1e684b90a7615b4206882d08c2203440892b5262a480c203815708ba048c12d8079022d21d65268a0710e9280e03980711405281e0398071066e0d44501c36b06c927d62e891e293e326a43a58a4486db01cc038836d184d26567858f7704fa3e624c2ca2712f7192452243f78cf20fda308c6790c210b4e1be82d288c7118c2da857a92b735dc2138eec911b22345c147a58dce1bac3768ba50f4a335a488c74314e923fe37386eb0ac5234e39d8ba68a3314645ca864f172d223e322866a911b0f945be48858af216ea245c1df04450b4e16988fe82d7122c05c816a90fb1b9c3a7486b8922100a431c6e90dce1bac41d485b8c9e2a5242bcadb01ee2ada41dcccb19ae192466847df8256009c11647b78dd21bac3db87b98c9e195466347b78dd21bac3daccc90c96333a3d2c0f715491e6e00a89848133013404c4791841619ec309477f880615541ff46238356068c79c46078d660b1a2dcc3ab10b516be394872b033912a625493788b5b1bac38c85850e5d011602288848b57013c615434f871a0b7c1a7451b8a0237fa26ec4cf263512b63a684de87af09f46d587dd07ad113633c86188817122c0268c2a879f164c29843cb80e60ac445b43b58e4e1c940cd43b38c42042a1b9c4c106e50b1601b83cb08f61e6c03341cb84f611ec2dc4171834e4f2a068c0d1231618a48da40d18c4218748c6403b807609f406882fe801f14bc0074125838e1e8c3ef40fd8e762a62059c73b140d027639d874315ed00e61bb819c801f027407e80b3001e00e428d85c50752280c0b8854b0dd604942e881cb13d604c41d981a3038e1ed43d992b5269e25ec03f856908ea0b149288fc9089a20221d9cf5b09660c8c7aa81a71075072e03b81b7075217147a485b10966072c0d381a31e863cdc1d983b900e2031c43e83b51e8e11e41e7877f0f5a136426e800d0d5a282c7a743b59af2132c2bc8a16839700e40e387b5256a4d3c03f847508f23d1c2658a170ad215e45068f36824b0274059800f0a3617141d48a0302e2072c0928f4a8397152c0db858b0bba14a404e80b3001e00e42e283a902e2155c4f589110396068c0e387b50f664ad49a7897b00fe202422684bf1f95072e059854b13d605c400783a90b8a3d747ac81a9038e36243d940fd8166003c03b886f013a00e428d85c50752280c0b881b70a96162c0e587b70f6a1e449a780fd081601fc06484750a520ed42ee812d11a63cda1dac5d125a63d2479b84791bba3d1a0b8c5c50752027401c800f027221ac0e5409d8166152c007809d0aaa155c0b883b5006216ac256868d13e116ae0d181a5145227ac213905e876b02cc007854b013a15542ab81710b8a16ac1da8f1a8b573cbc25983a913d628a40d1883a876b02cc007809d1e5e12cc1d485c5034a20ea0b8c07710de05c456842c58996285a0b8c73b15a502762a585d1013a068c0d483b513d641da04ec0b3001e01dc437809d02e200c41d485c5038e22343db4065834a04dc03241718ba2152c79885550aae14a4566853b1e3627ac78e817112220b14567409d816601dc437854b001e0ea42e2809d13d6155c2e883b5038e16ac3d98f1b1e62215c25f853b0b5e1cec56f45ab93d60ea40e387b3142a294409b886320c105ce6f88f1a813b003c0b985d101390b162b68f2c813b0ea400785c50346071c3d98171042a027486384b9101102761d481a3013905ce1d485c50ba241dc092c1a9013b12fc41d400f8b56003c04e852f0a9602cc092817302ee0ea42c585c50dd614a42e882c520ee06a42d387a52099169e1918130858b05dc4f582c5076b06a40d29060858b27ac0b781730b4e05dc1da82c5097e4182162c03107520b121dac9eb00620ea4162841d075210a483185ad0af6121c26283d3076a111482b862320a116b6925816712ee004c0148497132916ae007852f0a9602cc092816f02e6169c0bb86eb1e3a27ac78d81a50aae1744798853b0ba23cc425f83a90b8a0ecc1dc8db11e4e125c9e5925b0f7201ec2d7873b195512a69c182be876b0ed4254416b898a13ca092c0b302de05cc2d3809d083a003c2c586eb0c0e14a4297888f024a0efc55f85ad092e02bc262857b16a6059c01380130052039c1ff83610cf609b2092c1b70c0e152c2e280b3013a155c297888f13d605bc0bb83a9078a0dd41b5812502d616aa3d2c031058b04dc6e3416b834e1e9478d8f311e663c9c25f853b101205ac3ec83a11e4a09e459e865b05891e960d38429219e418c25f8137251d16ae7948429217904962a589eb0a5e171411f812521763ca482c81a9097e14ec7594125824a16ac25f8f3120c2190c85145ab834e)))) (q (q (ReplayFast.packedGroup 6 0x1c404180250716065c1b880ed021e0cec2a681710e8225c44a888ef140a263c16f838101f605ce380811f1b6d05c649b88c712ae25cc4d682dd01f6217437e838d062e153408f899a804b0d0c01241118a0217aa012c0250022027c0ed889b0aa2155c2ad8429119625d449d89b51b8226e2041c343013e075405480a7013e05c448080830a9a25f2041ca010ab2020c08884291195044603a813502722534874856d022105c60088021021201d4037817108b210a40b988bb1196154c2ac855b11aa234446e8c3310861fbc0dd83390e9a231a0ddc935117d05ce214806f004201c40b9893b0aa604b44a18a1f0676047c4994173868610a4037802100e205cc4c985530ab204b44cd8997143e14ec542833b12ad05ce053806f004606ec7ef803106762f5430d8621045a41fa0b8c0110042042447a834311fa0cec4598021025623e416d82f50fca1fc40b88387121d05c602f80750c8e05c41078137062641740b984b90381083e03a806f1fbe378484441718dfe188418a4111885226ea068c09f00e601c40b781bb01e207548339081069a4212041c0a91402155c2a685ba8033020c19d8019022209bc51e892f042626a4150820f02e228cc51e8111010602a40398071118222a4526868b01a20af452242a1842626a400c811104de24bc0b88a33147a02a4053806f00e61a6c5228683057a46748208fb304f608cc8ba421380320444137892f02e228cc51e80830152029c03980710f96262c12c82130c3a1a6c7d3421380320444137892f147a020c03887cb131609640b88a330152029c0378073042608cc34d8a450d06467481c827d22dd084e00c811104de24bc51e808300e21f2c107c98b04b205c45198a3d0152029c039869b148a1a0c107411182e2020c05480a700e601c408883390f960b4451e8a3313161a6c522892f04b21a0c7d38239041f18848c1411182e2020c00c8647067628cc51e80a9014e027c0378021002201cc038869b05ae2914109867b0f22083c10586510d06253c4c582a10c32271c396837d07da0fbc1ec890b022227bc50780f9029a41ea107c07300e20b9c1b341718106006432385e70f75020e00c8647010605c42f3879106060b842f380a9014e01cc038820f14050c0e1a885e70f220b86053809f05ad05c604f80a702e2020c16b8083049a0b820b8c0190cf6020c12680a700de01cc03886470c4a1e443708367073e05c420489a08107020c1818343081b291439e8a4c8607029c1d242e182e20d0c519420f8232072e36b892c81a726540698f0704ee3c32069c27904f63de2041c01900ea01bc03980710c8e0b84107830312da28f44d4840d03962b1c4c583811eaa3e6c7878fb71e86096412d84b9079a06ac069808305824a8422987a900f2055a0e5c07300e20d940e5872b04623a4a206c17114650c0e00c820f05c2103418181711341103600c820f060605c4204c0a701521a845178a3712ca28ac34283871f790c0e05480a70d3a18320b8c62102e1083e43a830308121d044b8820f04de24c2107c381148201bc0398259237a40cc8ca87fd04fa1fa48b48805041e2542204c26f0606191c2048915130e0af42048953158e027c037801100e6091c0368553118625e408f90f5221609ec80043038c8e1024170830312e51026039807106d20d94370872b048e184a181c2e11346255c137891704b2269c6f2830287ff08f4320430380e61ac48ca42e194060d42137c06f00e62512068c6212309006600c826f01a2289c170897b14650b8612680d10c8e0b84522806f00e60c0c1238298860725b40378073125e0c0c4c5835113520e0415e9195048e1042181c36d14060d12170c0a700e601c408c823d03ad09c60538351073d075e36b82e0839718fc039807106d20c0c46241759fc217dc7f540d18e2a191c1a180a9014e027c0378021002201cc038824d048e0d0411e829900da05d434e855b0ab2110c21e89bf13d2065c48080d103ae28da068c07500de1294039864701a209c46ae9095215a3fbc0e590be84df0cec137427193aa19244ed426f8c8e289c522864914661c2c1158174803309bc00c827106762612138c33b146509be00c81710c4228dc310873d145d075e3a089a082e3029c054869f014e008c11680751f1e01cc0b88f970c3a28aa0b8cf870cda3e5a00cc0a700e601c400c81710dae1c2c08c41718032029c03980710c8e05d40eb863b0dc205c20ebc0a9014e1a720bac0a9014e25220b8c22b0231045e29784008033186c03a806f004a0044038887506762b1c00c8bdd02ea3cdc7808f4b1e8e15b425f83cd04e23d2408b845d08ea11ec7a2843507fd045e0b693ca80330cec563811701520094386809f00ea01bc008807300e2166c500801902e23c2c7cf81d704de17042c3855309e2100c2068fa083af01cc03a8f9f00de3c2c01280110ab610042e881d71f3905c62cd8a010c3601d40378025002201c41a68f031eb205c42ad84010ba23d5c0ebc4a5081226c20b8c07100ea3d641e684b90b3602a404f826f0b82162429981d708363d4440a81708033166c50080a9004a1c3400c809f00ea004403885bf04de170439685870aa6249c2788403081225d22dfca0100ea0094008807300e2156c2c184010b021744371840906d225d22cdc0a9244e16fa0bac33b158e) (q (ReplayFast.packedGroup 6 0x3fd2396cff50e2b0ee443d470d826e17660958fda84bb09dc254887104b904be299853b025d10260d981af081104a61598d811afe009c07381290dca1764384822c8253009c1598637045a284c09446e3896a348a05ec059017a02c2350c4270ba23fba0b2c34702de059234dc1a7101118ce5588fe48c5f49f4110462587aa33ea309c05d1b0235fc9bc80631fc200bc0f48037005a0f547f5460d864a3f6a305c4150c42182a06ac05901761e042e98feb16223fbc1e484b3083e03542238ff30022171c26780b105620ad47f288811fc503563c08feb0ba602ec5888fef1ae23f8406a82a08b270384969456d884a0a861288ff2807f077c25980a5099e13347f88fed05423f7c0d485c924ce2024310882f1fe615b420f803f1fd515b625984d9007e3572150c4b30b3e0a84409932524d249b410e81b3035e0c24204c4091fb50a861e682a1082a18847f943b78b3e00d4033876b25524ae41db8fe303be0ae410e8ff50612133c2668ff11fda36244bf81b3035e14cc7ed8c7d1fb90ede2cf8fe7006a019c3ba87ad0ed64aa425783b70c3611ec7fa84cf099a3fc47f6897f0a6614ec7ed87df13d60cac7ee87f91fd10ede25794091fda13347fa86ad076e137a2afc0bb17763bfc2cf8aec825f04bc7ed448f897e15b47f842a1879a12e44bf841505423fd431482411fc50a8629982a10abe123c7ed455f8a6602ec29d8ff10f02111c2e982cb0b76157c2c98c20891f02ec4f5813112fa3f7418482b705620ad47f48fe51fc6078c5a542a18a66133c7f8853b1fb6111c0968013240d03561e4859f096600442e3824d0bee3f9c359848f0c423f8c15a860d099a3fb4150883101a9183605d80590161123e24784148c1708e47f145c78f023fac1e48ff509061a947f382450a4116fe35984de8b53188410f459f884e107c77f87811fd512b613b82c2876f109c260881d281210642568fed0b3e0edc7f845218c3a3fac0ba842119ca123e42c865c871306a40d28ff11fb6131c2e885470b81033e02480bf019e092e20e806c819f092c7f986a7098218a42d488830d2a1f7405f80590576042c16383891fd214842478ff11096131c1e68cff019e3fb22d4c62909824c946d584150b37002c98243c789063fcc15c835b84963bfa15cc42706e5033e0678eff06e6108c7f581b9890e06e2067c4c51fce1a0410c807500b202fc024824b1fe6033c15c80b0819f13040678ff106b647e47ef435b83520f1a067c4c506b647e47ef81a3019e3f742bc92da8adb12e42598fed1fde01d4443435b8c421a9c260835a8aa7121c7f545218c3e123c10f87cd102a1a9c26183c70d2a16a420c448f8d4e077400581e31fca0abc136827505861f749928ce4878f1a9c30f835ba4ce380c92c81dd03c63f8413a8fe5051231dc3c3835b11bd033e0db81a503463f6c7ee80e10af225bc91c8371019d0ede35684b3076e105499288330d52137c23a85c5136602b40148fdd035a06ac7f48fdb065604aa1dbcd811afe0f1c1e489b323fe3fac2c3848f0af23f740d681a303563fa47ef8fdb05660edc19583a4895b1ab425993cb12561eb426f8475079a3fb41e389b30b8e3fc2241c48319ba1ab430e8425096612b4419888309be1cfc34a44ad8d5a1874212880b0e8e197a241c61d084a1ab425987dd0fb21f8c99288070f5a339420c86950d52137c1e383cd0b3a11d47f689b31fe111ee21383731fc608c47f3847b1fe6187421386ad09663f8401a80670ee61dd43d587ad0cbe1d1426f447b884e0dcc7f186ad096608d47f0803500ce1dcc3ba92d10f5a12b41634459825603840988fdd085706bc206c5471fe110265d68fdc87b318a41e484c108350e2e60b80f4870f0eac0d38124870b18cc317438186fa021c0d040d18bc203421b6c803161a0e0458d4339867209ec13b900086733fec13c90f48627084c545430386060c4c55780f715550c4e07880f315f90c0e52f8a4f01f2296a173cefb0c523a1a170c05708050b5e02886e90dd60f4c43542a188ee26f2138c6210c3a3a2a137cb5109b5095e2ed85668427182c4328ab8841f13fc606856e841317440618e2e837f178c70541bb89fe03cc290401180221d0c008873b149105c633d862481a3114c42f856e814f09ec13c9092810712042158482803319f48e8401180220d0400c406f8dae1b8431d40198032004419a836d00de08244f8406f958e25b44c580a7013e01d4037807300e20d44497827113520e0452282d7057a45048ca903b234a444412b84b9079a00c4020401180320044206402580f61212008c34301060cec0b880d1002200941b8838a80230084095809f002201c408481d5037622cc21488cb0ab6156446e8901037e419a0ddc05f041e04d409c90d281a305c4010833b0256020c1a180a7013e0044038839f042604240ea826f01a206ec86b8dcf026a22ca068c011004204244a8898f11de0344487426f80ea01bc0388fdd20e641c48338031034e10a425c93c68427029c1a1833b073e05c4010812b010601bc0088071004a065c087854d0e82263c4b88a0511de0e0408f90d682e3008419d812b01060d0c02f806f002201c410980250716065c1b880ed02e2043a109c8c7126e027c010801100e204240ea88fd01e2083e41c906683770e141c3895281070d0c03780210022) (ReplayFast.packedGroup 6 0x4c1477f800b0006106c08f92bc84c703847ed81231fc613040d5838324d218a412193651fc1098626080e11fb606ac091824b9fc618a41cd41238286048c12580e11fb606ac1308ff5047e08f47f98eff0c3a4e82130c0e11fb606ac0a1812304960b0490180c9004e0ad4116830904c5092e070801b0042009c25784c1097e3fd47f882b5045a02c417580eb0a2e091628987068247050c0708123047e0912091c2611fde092c15980e11fb606ac064801b004218d426488b71fe602c47ef880b017e1dac77f92c3026e048a130c22b046e3f9c12580e11fb606ac259863107063fd496886351fe61acc16383a910f5092e125823f1fe507660708fdb035603243a8853b1fe20e0c1308e6d256a129c1c881551fbe0ea40b781d8854b03847ed81ab01921d4429d8ff10706098473692b5155a0d343ca816f094e0ea40ec8fde8497050c0708fdb003600843238245056a092c25784b301623fbc5dd80c5017e3f7c7f38eff04e704dc17e424b8c36092a131c95f1fe2133c090424b81c23f6c0d5823d27423bfa122c8a300de18ec36f80ea828f0d7c7f2412780ce000c10e40e5909e1e9a071c30f0439038609381471fea0ad47f180e505623f940f182ab1fce087c3108ff3056e3fa4558830901c23f741a680e306d209247f0829904ee0db41d740e5824e051c7fa80e11fba0adc7f482b11fca0d3407280af019200a43e28dab256a20bc936414784961f1409382451fce0a9c7f182a5028d092e0708fdd024e09147f382a91fd20a947f2834d054e3f8c0f180e5015e03240148689256a098c0ad866d0d3d09161258fe301c23f7409382b31fd20ab47f2834d01ca028c06484c1070610fc968816f048a0ea41d581d51fbd09161d782450d29092e1258ff1098609ca203c6291c063f841e380cf1fdd09ce072926d264a0e0c9348629260a0e6c0058309083614cc098424b898203943148406828f4e2c7f240e5824e02bc05180e11fba039400d8021035e068c0d68ff11fbe3fa4505804905663fd477f8fe306e60ae420e84230d423fbc7f585cd0a8e121c3c685c2824f051c7f682731fea008400d824b0162049c7f180e11fba03940148629098213a47ef81a3080e11b2274c0491776167c1b98efe828f09cc7fa81271fc618a40a3427384961a720a3c0210036092c05881471fd2049c7f180e11fba032425c82731fe2101c0d18fdf00922eec2cf81c11dfd101e1cd8309114d09ce0d7839b05820c243d48802849713a47f781271fc609cc7f284af028e3fa40708fdd0192092c7fa84cf099a3fc47f681af05820e0c3d49269080e2b24558424b83c612bc0708fdd00264c1431487cd272620540d7824b1fe20f342658fec89d309cc7f284af014a051c7f481271fc603847ee802109d2131c7fa8ff10c522b82139c4af024e3f8c0708fdd04e606bc0d18ff11fbe133c26380491fea3fbc77f86290b3e0702139c4af024e3f8c0708fdd00260b041c1926d0f5249a499285871fea09cc2628fef0c52166c125c4af014a105440e824a84e703847ee84af024e3f8c16087a90b0e3fd49369325014a032400980271fda09cc1a384071fe2131c7f78629079a502420a824b84963bfa2c3c0c9004e133c2668ff11fda10ac203414781c23f7407180c9004e0dfc0a388110f52161c26784cd1fe23fb4203834d0ddd161e40887a901c23f741bf81271fc6038c01385870c361bbc0d680c900520d349c9882f82b612e434fc56918823fb22c3c69f028d11b6620846d0b0e15f2408c0e3028e03847ee81ad024e3f8c16084af0f920dfc013869f0c364c44377c8111fc9051e7fa80e11fba06b40938fe3098249b499286ef0a6618a40a346ef898204c40938fe30c5203847ee81ad0ddd20461398a3904d9049e19281268c6313040ba8eff08f6109c11d93290c3a3fca093c0e501c6009c11680e1024e3f72215c34704e5049e11e8eff1afe360431b8ff50982186c09887090dca18c47f9842908564ca2091ca2502463fc429985c10ba6174411b80c68243257c09081271fe214cc2e085d31fbe04dc406c23d1dfd202e7f78bbb017e3f7c77f8137085201a2403c035250118e6093920512fd15b6213856d1dfd18de31b86389007225c20347fd836a11641918fe88dc706a437146959fc208d47f9461f85564d5a11ccff304723f82305c27724b1171e24384f28b3b08d47f04521847e3f8a254c58b0a610f2e22093d486374b4416342fd9dfe3fa41d582311fc212a413a82771fca07b413642458d4e0b1a120c4290c420bf211cc4b3006a10c403387750f5a1dac40392a904723fd4352861d09be0c6ca048fed09963fc42ce8694847312cc01a843100ce1dd43d684cf1fe21abc9cb42239fd60f242904175847209047f384831fe5035629d89f51fe1012611e8fe304a23fcc31087811fd610841e480d51fe212fc20a881324d24c447f28049048e088c7f040498f023fd41228feb04a23fcc7f18049084205d2024c2511fe601248fc85c71fdd09167f582511fe63f8c30f86a71fce09147f093650f9a205406a8ff1098610841e4860a82eb3f840ba899c84470ac403980bb00b20f2c7f7803f0161001e0d8830f24da1d446d5800704451fe635682b3055e3f8c7f283c71fc24c4490684ac83931c340e447e99fb61f7e1958fe88f0f49f4033473f9426))) (q (ReplayFast.packedGroup 6 0x2c67240e1861204aa061c03506e6019c7f1876b00ba493c12f83731fca260c7f140bd9fe602f411f8fe3049202fc77f8fe10146030c7ef84c901c24dd40ef8007043e4ae43b59379026e1c347ed8323025a3fa429981a7029d038600384bf1fe200249698fda817b3fcc2908ff304a2092477f8fe101863f7c264844109ee17447f884bf017a21047ed40bd8992001c6c08d7f025604b405e831f0a863f941c281e48187030c26483ca817b001c969812b1fe20c2425f81a924e502b61278ff280fb001c5384021a5a63fc200dc0c50c3d00267ef8eff0012006c05682ab1125006e03a80208013002409b809b000e01747f188230c8612e400683091fd23fb4034887b0ee20ea400d83a70f4633f47ee83470392171403e40ad9fbe3bfc7f380bd1fc602b477f800904e502b67ef8eff017a3f8c2e880e1015a0082070c4af0b8214cc0048137000e33f47ee807d068e209c1d3920306520cb43b88612817b002409b809b000e208c32183091fd221ec1d383a9068e02f467e8fdd00fa17140e48a130f46186c476407d813612bc2e0932f0a6615a403e8826817b001c00d802189723fb200dc0ad10de3772004c2b5056e3f8c3218fe8800f02f47ee8007097e12e42598ff11fda3fbc2e880ac800f03847ed80c9003600840728ff101d2001c0908ff5099e02c40048fef177602fc7ef8eff026e3632004c0e901ce3f8c0708fdb02523f7c0d28009024504a60738fe30b3e04847fa80e51fe2012477f81c10c3603847ed80e9158606c45098fe88243039c7f1862901ca3fc400380e901c23f6c00d8021029e06947ef8049176e3bfc15c8fee800f03a40738fe301c23f6c09081291fea18a40038fe905520abc7f38fe50ff24c447f787cd102a12f41ec8fed042a3faa094c0e901ce3f8c0708fdb019204a2090c0e901ce3f8c0708fdb019204847fa8129856e3fa40d8834a824302f47ee80e51fe215e47f6856901d2039c7f180e11fb618a400384611fd219b41578fe481d303847ed853301ce3f8c0728ff10036008407481a51fbe01241138eff1fea04845db8fef0b3e0dca090c0af1b2903a60738fe301d20c240a58fe901ca3fc409080e71fc602f47ee80272726499c7f281df06be31dc63d8fe1050a09d41d4925b1fcd048630d86290e7d03a60728ff101d204847fa84cf26ea04a20a5c0e11fb6039c7f1830f24da1dbc6d581290c42103c7f98981024e0d6c7f0412981ce0e6c7f1412181ce092a074c0e71fc649b46d58e5d1fea0ac431940e781ca3fc407382ad1fca0ad47fa80e11fb60acc7f481b1279605b4090926d25c202bc06480e91fbe30b4413880c824302f47ee85690af20f447f640e980923bfc07382a7056a3fd405180e51fe202f47ee82cb08f6057c8ea8fee81cf03947f880bd1fba03a407380e11fb6032400d8021004e36046bf812102963fd431b84cf045a02c41848751034a06c47ef8fe902521c1c2e0816303a60e8a0a5c121029603847ed81751dfe00247ef81751dfe006c010847b045e08ec11c92a68243052c0708fdb02b6047409086311fe904860708fdb02b6047408f80e51fe2032426782c1240604820adc14b017a3f7407480e701c23f6c06480271b0235fc0ad8eff00923f7c0d281751fea18dc116830925b1056e0708fdb0a66052c0728ff1017a3f74064802702b606940d88fdf1fd2174c1138ff50b7a058c94d847a844f133c6ca41d9899622120add2d927964af41848815000a08b430d881c829703947f880bd1fba03847ed8029003600847f78bb7098e3f7c05881a5017e3bfc09b814b0a6617442dd85690af23fb41e68e6d10124af498a876b006e00d422e880b1fd63f8423a84451fe5052e0708fdb0192052a072c0e51fc603847ed81b3047a08c40ad8eff278a3f820adc23f047a3fcc2148efe81cb03847ed81b30a760394091ceff044e0a82075c629029d03960708fdb036614ec0a786290c423fd47f980e11fb606cc29d80bd1fba039c064814b0ea204dc184830f1fbe1c5c7f483bb068a0adc1cf8249060d02f60708fdb0356048c7f180bd05d6186c0728ff10a7612fc0a740e583b23fa401080bd1fce039400d82fd016209847fa81231fc603840a18fdb0052004c07584b3091e2eec77f8fdf10460c249ed82a481d707647f48021017a3f9c072801b05fa02c40708fdb0356050c0648029002639b495a836906120e9c1a3891d02b603ac2b4824486d3048c7f180e11fb606ac05e88bd05d5076605e8fe702463f8c0708fdb061e076205ec2611fea048c7f180e11fb606ac064801b00420aac17e80b1017a03040628eff1fbe3fbc09b84b325b20c2418787151fd10bf61308ff501c23f6c0d584af099a133c26493cb1fda3fc47f7881506d10bae1308ff501c23f6c0d582fd2796205417584cd099e13247f68ff11fde0da61e6853b0ada104a175c2611fea3f9c072802100360baa17ecfe701ca09847fa801b004212bc175ca1b01610a961d3891d0231098e5098ff083b303940918fe3004e098c15281d908563f92131c0e11fb6006c01084af096602c47f780bf17763bfc3218fde81cb09847fa81231fc603847ed81ab01920adc1588fe91fca0c3c1a680e5054a056c25f84b30ad23fc47f785d1265d098626081231fc618a40708fdb03560e0c9e59269102a09841318fe7080e) (q (ReplayFast.packedGroup 6 0x1c2a38ff1097e104c00580e104390176061876b00fa3f8c085853300923bfc2138fef00e6151c02e8ff08187001c095807d1fc6042c2998309081a012477f8021097e026c0d48fdf1776167c0568127000a2cc43e6409b80923bfc0a780731fde109c561407d800e0e5202ec4bf255200840248eff0832109c5dd81291011016e01b842d00cd00fe0d28fde8043001c010809b007d0086003807d0612176402d807d01863fa40248eff00ba3f8c0108fef00e607040d981a51fe23f7c3508e48817b0c24003811b0bb101f602d80211fde012477f805d1fc601cc06780bd1fea07042118feb1fe601f402c88f31fda13140724059800e14cc08e805880fb01747f180211fde01cc0248eff04424ae43b587cd102a016c0e0841d000e018c002838908363f7c299812d1fb606cc3c28ff080b7001c01fc03f14e2016a039c62900f9016e01f805b01aa12e425f8fed00e63fc206ac0211fde01747f1814f01d601f631080bd1fe901ce0108fef098e012477f92e500e6107421186a10aa613c2039c0211fde01747f180491dfe0dcc7fa80bd056218847f293110f9a4ae440a876b27f6105a01fc0211fde01747f180491dfe3f6c01f861b00e63fd405e80110852033ca0684bf1fda3fc400485d500fa03547f48a0b077639f206ac30f04421f2495c92030ed64a544ec407d80423fbc2ea8533071e07642bb8209033e0b2a039c0491dfe01747f18fdb00423fbc1b984c101d6107406a403f9fb601747f180491dfe00fc7fa8629098203ac933839b1012000c08f9296807f3f6c0108fef00ba3f8c0248eff017a13243108429038250349fe8fed1fe200242ea81e71fca4c4495c876b26f63fac21a848709e1008603e805d1fc6012477f82b9007e109c2598ff50382186c0108fe500e60ac4058805b1fb603a4090c80924da4f1c561876b1b56000c034811f043903a60d881231fd1008602e8fe300923bfc03e84b3084e070430d82b91fea00fc00380e91fd20adc09081231fb62af40388fdd035e0082091c1b304c5048602e8fe303c612cc0248eff084e001c404926d15861dac6d5853300d2087408f805881d301747f181e30966012477f8427000e03a49368ac31b5614cc10e830f00b103a625980491dfe109c02e8fe3000e06c47ed80c3043a1f3495c876b00ce001409685331661030e0d88fdb0612116202ec07d0576012477f805d056a3fd4061847b1fdd039e1188fe0818701741568fe5056a3fd403e80491dfe08fc7f986a704623f8443f84ad0cda1f747f6876f03724dec7f5405d80ba048c7f792e51fda048c7f7805d00fa012477f80e71fe2131c4c180b11fca00447f980bd1fea19b4074841d018503a600880bd1fea3fcc263807d00923bfc27b86a10187030c2ce40e782463fbc03e80491dfe001c090841d08523fcc05e8ff501d20f3425c800724da4c94073882d08363f6c192812e81cf012477f93cb02da2fb43ec876b000e08d47f0937902963f7c073870c8297176c98183a9058e1a0c277847508bd048625c81231fde01740248eff02963fcc09093c7006a1672074c0e9036617620a5c0491dfe004405884c91fea18740a5940c8247017403e80491dfe08fc7f98011086202c40e484831fea048c26784cd045a3fc47f6830901d2183429d863912fe000440a8775015907267f9861b095e012477f843100fa1acc2418ff5099e13347f88fed2812204c99292d1106616fc41b85c51fbe076c1d4860682971ff40d98fda80fb01f47f340e5886e171a056c42700cd01f603e80ac81571c347ef407d829618840248eff00fa016c02e8fdb1fc610a405581c912c60c3c7f482431fc200d4033876b01ca1cb20e4c07d00923bfc214805d03923f8a055c0491dfe01f4214805d1fc602ac0e4c30904863f842458175806a1e1a055c07d02ea02ac1dc83a482eb012477f805d1fc6016c7ed8647000e3fa449181b1019e4eac259870d1fde2d0c7ef407d80fa052e11b8fe280fb01f47fa80491dfe1304067c429038101f600880491dfe006c1558fef016210c425784cd099e3fb47f8940910264c9440a92690eea2f5401a8fe1045e3f8c0248eff000e361c12080691fd20c2438683a5077a3f7a024c049049a3f9a02cc12d1fb5012603e8fef017e09447f9801100923f7c02c814b019e3fd426480b1056a0ac415b8fe31fca3fa49888dab0fba07dc1238fe0819f01f47f782511fe61a9c06784390445033e03e8fef0466033c7f1414b817e09447f9801100b2188430e8fe31fea0ad49ab407d80fa08f47f1407d84a23fcc0a58fdb00fa056e25984250c4216fc41993251b5628d20a5c2511fe601247ef81a5096610941d9410b800e04b203ec0491fbe001c2e48020807f3f8c03e8fe1007e3fd415c848305423bfa03ec4af000e0f1c7fa84cd099e3fb47f883cd0ada01f40858383101249b431092690ed64c947f98413025e0c24093835a80fb001c0d481b31fbe3f6c024807d1dfe25fc409881524d21dd40708126807f0aec2678ff10ada12bc057803f1dfe00d41db93c7025306a47ef41239fea13347f684cf1fe215b41e681dd095e001c10c81e903da3f847f282770242182c1c1926d1b0a1acc3ea932504be104c20a866f025e14e429a853b0c5a3f6c1a487de82431024074c1b3036a1fa2073c1370c19039695c92a9260a) (ReplayFast.packedGroup 6 0x207c3a689b70aa219a21a4c33506521d2c3a686690ab6290a19fc86712950ce641f86490bbe37b219ac74706510cb62ab854d09e90ca64d2873d135507360e684fc864f324432b8d16863f311c32b8c12863b0c7439e88e514890c764728a4c845f1bd41174319a37e14c2189cd290e7a3492186c73b0e8632ea183c5170a2a00b217ec74119e90bae25b86ad09bd0b068b186292299026e04d8084857304d473942ab83be16a2153d21113c90a966e9937a85431bac44a428d86d60d82144c0bd14aa03e4533428595f21cf457a427399e61cf467b40a7814e0002131cd351a7a19246944167969e2d643248b4880c700cc09c806282cb059c0b24261899648ec0148d1284bb005c1c9424b905603ea122c2ff25d24d12109c21306262b740788b8484831ec491b423b93be48ca079c23b10ae03cc0788b8284772a2452b80f914d102b60568aa48473423c4a090ee846b050c9b54233847a0cc2117c6f70de22f42113c5710e022ff2111c4b70d51076e01381da803b17cc00e422188622bb210ec58308c508563db8862841300c40334203899a4f6a0f6c58d13a107a62c28c0683cb1b4436c86410121078e1ba88a483bb12dc61e41db8026148a0ecc7210ed1072637d833e838313142e341b5820a040409f41b38d7e14fa0d7c2df11d506ae07689f88237199c08d419597421cf45d141918cfa1dda0c5c3e50f0637b441f41858cf60dd4168879e82db342c0a68af682cf059c698868b1a6d059e34286871a59059669a8d3d0d0634ea085c52f0215045e02a811681d703ac19c8ffe829f0cd408640c18182076a0a5c11f0631052602a852f242a043a0a3c821078104ee159822c825f114c4c48670825b07ec43387e7061a17ea094c38726bd049e38381612485048e388874e824304142978906823b170c0b083a682370fb4226410b80aa1a6420040eb80ee0ce4879827d221503a605181d48057009c01583fd07ee1002073c3051aa903965d5863e81c302d404b40d5833a01340cd40cf81b6059a063c0f10276278c49a4007800e065406386590ca63472063c1951a4a17cc0ca82028187302430a40178052005c08440bd817a03cc07b8ab4817b2b640788b808013002481f902304ee40da056caf501e22e92055c4e723cd02863748e26813f19f4279409b89ba052203ec4531162146a039c37b1805018612c834e80bb0dc438d86eb1681016633d820b0d71012625a81b5101100fe24888e8804305dc2dc400b86ee0f12004c009233609ec8b9400984fa09e48b6400783160f9c0c88ca2800300040058fdb0042012425984c1097e3fbc5dd8ff500123fc2000c0591fc601740058fdb0042012477f8001026e3f7c1908d488003002c7ed8001007e0004055877325a21dac954800b1fb606cc7f881ab1fba017402c8fe300c23f9c0108bbb00fa0ca419680071fc201cc7f2835f093d01ce01084ad0d5a2eac7fa400780422eec050809f00923bfc0038d811afe01cc7f5842d0792104c299847b044e3fd203ec021000202ac3b5924f00163f6c0d58fdd00ba01647f180611fce028c0248eff000e026c7f2807d01cd026e6be81cd18f501f60f0825c800301647f1800b1fb6012477f92bd005e000401b803525b23fac7f08309018d016602e800b1fb6012477f80591fc201f41dd88411fbd01f60248eff00b23f840ef80210146017403e876b25720874184809b249e01847f3825d1fca002c7ed8c7b1c3606ac7ee409b80b23f840ef807d0ed64ae410e80bd101101f602c8fe100923bfc01a800b1fb6008403181371fbe02b45dd405980fa030c3b5809b0f9a36ac40a80491dfe00840058fdb026e3f7c5dd926d00b2109c57980ac813700840058fdb00923bfc03e81371fbe2eec061876b019e087405e811f0135033e0248eff000602b2061c05d00923bfc0058fdb00fa04dc7ef80071b0235fc95c8809017a06ac10e8ab11fba07747f28d7d18ee0a240c2828d0e5d01f602e800b1fb601847f380c3075201f43b8877307761e8c9688fdf058e06941a9407d815601f2061c05d00163f6c01080a300923bfc03e81ab034a3f747ef8bbb01561dac95c82b91fea21ec18483a31562051a055c02100163f6c0d28fdf1776012477f859f00d101f60058fdb00923bfc404926d257a38943b58dab000601a4207821e80c3002c7ed802101823f7c0d280c51fde012477f88090ed6109c034405d80923bfc0058fdb1fd206c49368dab25c220243d9876b00ba3f8c18793ab024e030c03080ac80bb01740058fdb1fd206c40248eff10121dac03e8feb015600bc01a8fe1018f07a401080a30142012477f8007045a186c3b28fed046a50347f940ab80ba002c7ed8fe90362012477f88090ed6001c95e870d1fbe08c40638fe080fb012477f80370042012477f800700b6018c5dd80aa80bb3fa402e807d1fc5031e2af802080fb0c240058fdb0362012477f880924da1dac3d992e1018601f402d8fea8187002c7ed81b10042012477f80071fde2eec0628fdf1fce1e3c1d584a71fba05943aa407d80163f6c0d88049004220243b580a1013e001c6c08d7f09a608dc063831d064e01cc2af8fe080e707a4312405d80163f6c7f481b100923bfc9d5800b1fb63fa40d8802100923bfc09b8fdf1776109c090400b80ba030c3b592b9255201f47f1810b0a66))))) (q (q (q (ReplayFast.packedGroup 6 0x1b642f48617010a07649238da081f303e435d862b0e2502ce03983410e86147c388873b0a6e2bdc5fd8713113a1f9c49f80b28077077c01d457d88820d5a1b0c90907720d82148c73b05210d662c1857c85231d0c66c83590619013e02782908aef1d2468844a7967a01ec655427f8d4e09fa131c703084e129a0f7c26303dd145e28b8cb88aeb2cec654807b15b515b66f48e108abf1554003455b92aa420c7b2813521c5156605390908aa7133c2ee454d97ce193c5f145478aaa3582067c0cf11bd150e2e784231cb107ce2f781f28a7f089412940d381d604d406944ed99ee2aa408f8bfc847308e42768f3286830cf41a043a5815e0e921a0c341190514d666b868519b5098e1318535199514e63da8cd68a6b0f7c1f18cb084c70f841f18ca884bb097413145238c922a92290c74b0e82329228dc11f19e5101e38c840684bb097432786551a41145e1f28cd68a2715643a745078a9a1d3a27ecb490cae2d6227bc709027e191227ac71b077a1cd415b92f6847308e409c813720c5100622985e30ae900a6014840089e3456c7e28137224113b64a08f4c89d311c45fc41f183e2108c48c44cb995632f42d18cae897b162c90443498c4218747cb429586920a52256d24509e50ade15b83a68693109c1a444a7883e3ea224fcf9d1f8e19b47df448fa372468c33691b289171cf465e448399e634242d18d3c88f70fcc27743d783be0f5c10f44718e7a2ff2230c71908c11176284845d07a61602236c5e70cc61842230c67b0dd2370a22ec5090d1e05421cac74712210a260828101072902f614480bd150d0e0e2a78d6081d303a41c1435b8dee236a183c8f1060d089e2ca835a839b0dd40e6402b8dea089a011c0230055076e01481da83b31c7c0ec41218a56048222cc031141100ae00a802a885b198c216443f8cc626ba201c05508050ffe1c681ae87a319941ff844885ef07442c7886f01b600e20f9c22503e5057e0af884685230a4461f42ef99d2192c6764073981e0cf42ae812300e61554177426799ea140468541f384ce07ca177c74300e6048c2a783cb05cb1cec5fd8cd919ea28b455342df97ce332454a8a2d19d10a861e58be70c962fba12ec3d10c96349a103c6f50dee2f320e5c0110c8e1b544f9836882db13fc6ff416382c60bba09ec6bf0bfd041e07c879280e73584329865b07a201cc6b040c3828605ea039c07300b21162041c67d054101ce607843f0246162c375801108ba05b41b589770cfe020c0e880c305ca041c039881b0336057410340c3879610fc32d812308ba05b4041845f0dd6162c4bb867f0a96179c32380c3032a2dec5338ba71712072c2a08b8c818710fc091816d08ba1bac2c589770cfe152c04181d10bce0dac1e5865b0e22191c16d873b05c62a9c65d8cf50396047c68584530186206c0cd81a108e22eb451190e914424172061c0ed01861fb43b384290279072e18885070b6a072a061c0ed020a0bdc0fa80c28107117421f8123067a196c1e5871108be1cec29b82e315ee2a9c65d8b5b127e01ec3f588d70f9e050c12e80831a1505b619e865b0e762e9c323843f0cb6048c22e816d0cb231cc230854b0e7607441bb858b18922a9c67a82df06fe002c49482d5135e3684234c52f10dd119e05b8463874e0ef2230c65b0796117e39d8bfa82db0cf421f865b024611741e587110e7614dc5fd8af716b632ec03d8aa711ae050c12e816d18911176323843f08b210b62f3842c88b3196c32c8c72889b065457f8b6900c22e9a041c453010509762c5850902a216042da825c887f1064607833d087d11160868000887f358422281f5087e179c38886470cb614dc39d844d139e2a9a226c3dd07be184465d44459ac210fc32d8647135e0f741e587110a6e1cec5fd82db0f2603dc553443f8e7610fc64c865b1a4d10fe32a86591949030e00886470a5e04040614437809e014c0d043218642094a174c3eb05d110b61f986108857112c40044198e221d6a20bc58f2439103633d9208881308ac5bf42118422081401642e98bce0fe417441cf87f20e5206fc1cf01bd101e2c1872e87fb004c04a43f781ee2e6a1f3c0d5012a00e21edc9cb01090ba6375836905d10f6602b896887a31cec69943cb866e303a1d1c3a301f50f1e3a18c72843b16d42bd821d06ae119c3c44353835e1fcc3fd936a801f05e4007817a85bf0b7c08f88eb1b761fcc076835287830df4047859503390ef60e8800a876f35844fd425d84ba26ca1d9c07b029a235a1d7c6eb11550e8e0a689c4802f005c3c4439f81462d320eac0a503a90e7691c80388527288c149825286330b541c941d383a602c2006c00d063106d600681b48243003409040c3801a030a015c00d005504fe006813e873700344c8401b801a006a169c00d05a50ba600682e8872b00346044393801a1d5a1c8c00d07b50e3e006839c8713003450c4387801a33fa1c1c00d17bd0dee0068bb686e700345054207801a081a058c00d01610db600684ec805b00340164369801a46fa1adc19100390d6644c899886a71fec4a3819a869f01dc252434b83f611a20f7cc8b03de325a183c00d06b2305413383068693108c8c341c38792070a19ac2db05ed0cb603d8282801b172c1a1800c86531614610400d801a0ca419a83491192241419d834112b224e416d832d10aa) (q (ReplayFast.packedGroup 6 0x9941cc83648213013406d81870211034e28c80d284bf097c01a87d288171bcc20545239ad2116a04fc49d013e30aa25ed35f0d361f62230c4b308fa107c137404781b2011c23044ad895a216c54b44ad8c96148a242c0d9024509be137807e88ff11d407c44618682043a034c1a9096a49b43b7806888bb376c6ec872e841713ec2c08602807f19ec36d86d10db21b7438c872100b2082c3c88091089a1174042803f049e0a8a22ec4071611116e69a873d1a61113637486170e3a1b92207c8e301de03ca205c6ff0df22ff2204c57908d50fa626380b0824714bc42640d382462e62053c0d3014e15621e7d0f10272419219fc711079601741a2401f97f2007c5f343298036154a065c0cb100d0bb617683b6861b14042d18b0685db32941a1847e85171f9c14582f50d862282172c2590ce603ea157c73b16d60e345b242178342067406d89e883d707ac1a08216852f1a145fe42898bc24704097885110a6205c3e785f90d4a1802125c1fb04950a160fd8aba845f1ba4117424b86822d92014c013005108be33c91c2844f422c7b6813521d5027604e828483f3009c009821683e70dfc04241b58dd206d20ecc48b1971073e0e78288836b165422d41ab8f5e05f2053c001014e09f485440f5829a03d2096cc4b0e7a311a092c54f19e5048e5d28649173d02f6109873d0179045e3f387fb02410416047837d0b2a30dc0d5819c81df303c02ec341003f048c00f86591ac2153c2aa82e4803f02cc02e81250dd6007c047867d024607440ec84bc803f02cc00f81d10245007e09286eb016601742ca83770be6048c2aa801f07ba0fa42a58117045e21bc0cd87130942050c44e8417067e03ba07fc4970932076420b401f824a02cc375805d044e0ddc07f81250246152c117812501661bac02e822701da1c4c44e88670fce04b47068743003e1cec4e0408d820a023207fc5950336143407f412d832a04b41258b168357036c42641a58da217c2092c711024a1d3a0c9c0d913ad0496059805d0b2a0494047867d03a20ddc4348590824b1574092889d025a48fa092c73b0e261bdc2048b0c824303ec0d580f480bb1c443a784ad01660f3c16883bd11f607442c7837703f2049402e8399055e0c344e681930b5e066c147920b0dc20bb4090419381660b441de8399061a273439d8d6111f60d742a5822f0e262274433880f032607cc14b81b5034a0f744a58d3909aa32da0c9c40b03260f842078cac861b163c0b081cd08cd0abe1e781f901660b44092831106ae272c02e88fb03a2163c1bb82af01aa16bc0cd828f02920e4490542af8166152c1178713113a203c43382d1077a0d5c18889cb09a635841ae873b052e102c1f0830c852f23ec0f981b510de069403b83dd1296121465b41b5836a04820d2c8fb0b1e0034045886e824b358405983770b1e07441de852506fe09d42e283a902de0a74230873b074e028c15784f30a9608bc2e18713089a227443387fb08ba07d414c8329052e07c41318543057e069409243298286061c19483dd1296065407a8c448a4b498c049819a87b71c242a486df0ef608fc34b43cf895a17cc33f80b311f60ddc0fc83af00ba16b41ed89cd010a0a7492383ce87b70d5c23083da895b15540fc44678a120e72230c29d095a0d5a22ec8670fce38345fb8805032910260fd85ec80a7014c4578108870720ac40242df87ca149207cc0f9181d081e1e5854c81f3048c19b834101f2081c1c186590a8d081e103826708ba10243a182de88bb03e410382e58caa0b9432a88d2840f081c1c1c267078d081e07c8659070503e613380f90a960d042308743040e20ac22e446181f21d0c233851f0e26227443387e70b0e252c2cd855508c1166e53f8bc5127e2b522c3ca9f15de24fc5f944678682234a230c3e11ac1117e1a0855c88bb2a545728b97127e2f9a227c0bf09e503e6133834103f203e2226c06d13da011c19441d3940e074c1e241f3840207ca14bc58508b900ae299802a824304040904293852e0a4a20cc7e7127d03e639d80f91999102e4a58e411a5d10263a18b96873b23ec2c7821d01610a465f885ae83f31d0c28f8290813324840fc80e10132025c194839c81f32b9c07c8b9a879f0f9c1c7840884cf099c60742898dbe0a241e74409a4720ff415b43e783a2163c1bb83e687eb1c2c3318408873b162c2ee854b0e0d0ade0e8858f05ee0e72133c33704ce1d0c22f42678e221d3c059858f0dd2099c33d83f5181e17a49048977010a0adc203c2d102890fd623082678e86101c05983f5181e07441bb80730dee1c4c44e834108161cec34887e70b1e34e46858cbb126a03b42a5819b04ce1c12205cb8d16f62e9c0ca8a670a82152c5c4440787ea01cc37b8713113a1d0c05981db181e04ac2a5840703a21fec3f38341081610644678509079e119c4374419919e3822205c58f089a299c5c4855502c23824227811f16ee16bc22e840b008a07c21fac0b3181e074403986f70e262274348828b0b1e0fd43a18c0f06ee1c4420c873b05c60c342c38d0a87eb01cc1a086f70e2602cc607837703a2166c2c7889d0e861fec22687fb0fce24d4076819b02860fd49b583551a7209645ad44679b42028c233446181660df4230459b8a5a07442c7837703b605844eb458792d606ac919440783a20ddc3748417080e) (ReplayFast.packedGroup 6 0x4dc09c8155033627ac6d74155818203f409b816f049a054c1218237083a03bc37386eb0e461bb434c81771bce158401a8aed0b8a1dac3b6877102b24d3c3d1815501b6061c0918d83015637e42fb8797058a38043c48dfc82ab37ac0b787250d8e1b3c39386e70dd61bb44eb819d1bbe009c06481a302aa071c1a383a9068a0c241988891055237bc143826a82ef1c9439386eb0dda27ac0c9415381de1c9439386eb0e461bb47228d7702a604e4703845d13d605da07ec6e7041a1bb4374833f01f905de06c817681830f0c06082370d961b1c32086e7067a116c11b85c507860d14184824d0486107419c85db06960d4c1a486211aad0d4e3108e4a869308843b5877525721eb41a4434b8c423a021a4c349095e12dc8ec89811d150d2635784de867b1b9c1e183cb06890c1e39287270e461bb46bb8e45027204dc22e84851c0d092e6258c470d0a310a0a9c137049a35da077c23701de1b2c3638152820704dc08140ef849e0aec37486e70dd61c8c37680ef08b60ccc125800701a60b441508167067a0bec3f587c708de0a0c03b83070c920a141ee851701561d3a183c24b01de0c1a19ec6ed0dd21b9c12580d301de0ccc168816703f60c1e37386e91a4a001c2a7857684970ccc07787250dd21c9c37386eb0e461bb41dc83c31d9639141688337060e08dc126824b1d0e35dc106830f0272381c22e80d9175a05da19cc6e70122059477d43338dce320a077c07301223bec6b486e906661a2c3418d27079603ba199c6e705c50c1e1218e6a85e3256c12dc25b05e2148462842f186860eda169ca2311b22eba166c27d057d0ade19c921685172f3c6798b3d069633aa0d5c07b035509ee33283ac8017002c503831880270d2400942698bc604ba027c04f016e368430c41f38a161342090c7e701f603b42ca87fb06ee08bc43781d1092207cc090403f807e103211dc6cb0dd2223a00dc01b0c7d08d602e83c6843b1cf40f4cd0b03d21d0c68641e986de0d0c63341c981ee0a2a0e2c1c504f609f474741c59c9e09e472941a18e4e0f14445417793ae0432073c0e7060a27da031c13902ee06a40e280628227146c00f408d81e60f2c20740139f2a18a47ec400d801a311c1ab833d093608d41888d090a9633cc10681d11a7a023400580c5002502361bf839717f20b6c0e487f511d5004e0068c4706ae0cf424d82350622152c0e888fb09063424679820d0b1e002c1c984e3043a00e40a1823a801b003411a83fc801b0d5c0e883770b1e004c28380ed175e066c05c800c8027152c1ab81d100160314046800d05a20f9a006c5550a960d1c1ab808d001a14340d0400d868e0adc0899239004e004c1ab8347056e120c6848d3d19e6134c47d858f011a32e40f4800d1a6e0f7403e421d99e608340e883770b1e08740cd8e0902863424241823b8bfa152210ec357017232e4679820d009a061c04a87cb060e2fe469e8d090a8234da0f4c357017223ec0e8856309ca07a4623838f0726002a0f4c56306ae1394679820d03a20ddc2c78235093607a4199819b17f2050c1c6835283d30d5c05c88fb03a203b40268507012a002c16682d283430874279408d9a7a0d5c0e883770b1e07b4273833d0ac6126c046806d03d2068401c80ed02860cdc1c5838d17f107a60b5849d03d20ebc241875c846b335c11a80f7041908d666b82f103a20ddc1348c47066e03ec11d8bf90fca34246cf839d046a34f2134ccd704d233cc17881d106ee143c6849233107a27844288bf90f96120c0a192288a1f05841ce45078a0e0cf424d450786fe09a467981d106ee163c19b8bf9022e08321cec4510b1e275a134c58f0a96335c19e849b073a0dfc1348c4704760e2c3c58d0884d30cf424d833717f2152c66b826913c234221cec54b19ae0e7462382691a1248cc42187ef066e0cf424d893517f10e761ab81d10016031419e849b0a96335c11d8d09059e143c1ce44a195ea2bc43428af8872b023c437427f84fe0b92041c083021a023c43441e58da21b642cc81e500e618f40b2877882070e5408144718e5612842d781a101b6048a1fec34109350d664e587890a2a0d62113c56d044d0bb62a58506805715c40158cf6835f11c400f4117835e045c3f942998e92343a148c2a305220a620cbcbad08e604ac1fe819681bb192432682ec819f009c08080dd019d0bbe8918fc7026e4572150c4ad0682034c07b80070a2614e2103c2070caa0bbc15042078b36081c08f8ce68b37192c327820705df047c17745398a721ee441d44ad895a2a7454985058caa116a261d0e71ed204d4843421b8436169a0eac2db0f8103a6074818103a90d161a0834486970b6c1a5421d8b0608721b0c3bf06c1118601e846086ab00d43c3898084b71cf4176407988a6053445a838b01f6069c3f587e50fda1f444248d9f0f6247042b9835502f61afc281850504b601e433884c32541161e16e81fb16c21fac3f287d11b3e381439987f682e70b6c0b989348abb110433544a7894e2b7a2a9c4231db515361e580d30a9a154c22d455994c22c0407b8b3a8aa703dc256454d879620ea074c18101d1092e1258b0a8a2715542894549866e2fe20c8c58d0321058e01381628497092c5f44547868214da28cc91314c911160798444813f067406a80b9013d085e5118216881b1ba4206426586d6))) (q (ReplayFast.packedGroup 6 0x36a408480e908ba08e4065404d81821ba437386eb0dda01cc2a684ad009a37cc6e28137021a05fc719404d8dd21b9c37586ed0d66349463f83011cae36e41d5810d02fe38a2013c275047e018c09d80270dd21b9c37586ed095a0a846dc9249009a043c71480d9026e379a013c0730dda1ba437380d30dd607ec69286b3004e0c942a681670959009e06080730dce1ba437680d303f6349435986a51d7a0ad4116802701821ba437386eb0dda0a844e98dc48277030475c8e6b04ee3a7a014c23f0462030400480050e4e1c8c01483a9066e1df414d810b1d7239ac74f803503c20afc3ee87bf03fe017419c4029847e08c40608009000a1ba439386e70dd61c8c37680290efa0c84192813b00e6042c2a684ad0546059c359815518fe36e472b83ab029e0634714416781821bac6e28df3029e063409b8e3282ab00d421886b313c904ee06080211d7239ac7658e07006a06c40ee8efb03ce0bc4772841d09624f1a014c23f0462030401080050e4e1c8c14d810b12b608fc06080050e4e1c8c118829b021600a4004410b8dd21b9c03ac07302cd00a60608eb91cd600a40488efa801308c4002823f1aee01cc37386e90182357c0108d6f0d66349437680d30e4e1c8c6a9810b060207ec151829b05ae1df46b58321064a12c46b18d4703624962002c00502aa08fc06080210012001430d87270e463bb44ad813b046201d2014c0350dce1bb4356849b0dd2279403381fb0eea34943d6874505d50026060802102d6089401480050c361ba4376823f1dda21844ad813b09661a041ee899f139239ac01a80670ed61db49548799065e3b9416b80d71d3e002412f840503fd05ae0028155847e35da09dc95b0892096a03ac2a31cd60b5c01a80671dca2844a044029800a00840608eb91d62357c213866504b500161188029018200146af80211d6210c430d8e5304421dcc3d5813a8053030400280210d5e3ac2002c61b004200a400286a70d663bc401086470852096c22480ef006a2bb45ea876d1dbe4d3c26682d71b460bfc23a8902800b00a430d802100ea107409d861b10e61ef4954877500ce2bb4002881d01dd04ee32f865d0dda0cfa077c2311cc501d6214825a805300846b78029084a096a014c22b0c361ba401483c700ba222a014c41d004235bc35980c10dd21c9c37387230dda197c6928873255208c46a9810b06020a8c16b832f1ad5008e324850480430084011825b01de008c01086470486030412986e90dd60fec3738007045200441c4856680470084008824301821c9c39180230052132415a8075030e0a8a085cd530bee359a03ac02301ae008c01482b509920084008824300ea061c03140758dce48f2031c0c1038a365c6c582771b2500a6014802300420044323824301821b2c36387270dce1bac39186cd0c7601d4031829b0efa0c9460d836d0ac1018e12180210046191c36386cb0c76030437486e700e6035c03140758dce1ba406087270e460ab414d807300c7059c0c98ebd1cde09dc75140298ba221f2011c0210c8e090c06082528043090c0108023083a10d422081551db635dc033876b255200a429981fd14e6186c25f84c11dea284c77d4029804610742208d77048610d40aa80670ed64aa401086e70dd600a42e885608053110421a8edb0792107477a84bf082a104c30d853b1c0e071c30d86cf04d60acc1958bad0efa0462011c02904b6008412180c10dd21b9c37580630cd60c84129813b004605da031c07500c6218203ad3670041018e36386e7047e08ea014c0291aee353c0c185d11ae608fc0d486e90dce35dc335861b0486354c0608d5f1aae0f5c7018d3f097605ac6b540298dce1bac12b40218dce1bac0108d770882018a010c0210c361b2c36380290216107421a84410c82218476d82b507922bb43b5877325524b4420a832f097e3b9477a807506f607dc722410b8dce1bac031c5670bb6030439383c5066500a612186e90dd61bb47358e570882096c2118e5b07f600a424384991cbe362c25c810b1bce12146dc86e70dd6159c96985db1cce018c714410b8dd21bb40d882b9021636e20d3c53519a50086121887d050e35dc73580351d96176c7228021034d07de0608eb91d960eac0fb82cd1d3e36a415680b907d1069e0d380c11d7205dc03393c70ee6130425c92d11df63b940fb81e71d3d0a1e37386e90ab905560aa8d670086354a010cd77006a030475c87250dd21c9c37587231c8a069c14384b91dca0b5c1e984871b52100c010845c850f35dc18392bc84e310d4003424384621b1c12486cb0c821b9c121845b012209ae13882e6848708c436382490d96190403980911d0e3bec3148d68840f18846de41c7899222a20d1c2491aed0676317806683271b9c0b24187817202c20bbc05f01de154a0aac037006a396a077c4210852359a060c0c101de23fa0a9c74304190306127841d0dd21b9c37586ed018208dc121824d01fa054c0aa810d011a36e46de8d43006a019c3b592b905550556060824d01fa054c11b80ef02aa05dc4f5818682ef093411b8155018203f40a980ef076a05dc0c3cd471aae1ba436586c70dce064a0aac0c1049a03f40a9823701de1ba436586c70dce0554716818702ee378c0c9c6410c42081c22d41878e4a1c9c6da819b026a27ac6f14155818203f407787250e4e) (q (ReplayFast.packedGroup 6 0x36d46ea8dd108ba06a45184009800a060c00487250e4e05bc00286eb0006030437486cb0d8e1b9c221843d088e15840c783d10a4a0a841e28ecb1d72391424a83ab02521cf463540098006002422180290012001400180c10e4a1c9c37386eb0e461bb42238561031e04540108dc51b6a37546e8845d0b92056c35983cb0d8a0d6c5f040218dd21b9c37586ed011900260c180058dd6000c06087250e4e1c8c37685dd017e110c46c824704a208f451182d313da0a8c07c847f0956080c03183031b8a373422e8db91b7a00042fb803a8007000c010803d004e1b9c00480050d6a38fc09c8152800b00240018021007a01240138005005e092401886b11dd900c639286e90e4e1bac39186ed0d661ab4722845d1d0e3bec0868d5501ce0b6443480d9010e381c321813700d23b2c1b98ef4805f00240018021007a012401380050d6a030439287270dce1bac3768e811c7e3744731810d006a0d540b78309068a06841d4852500ca3802004c03d0092009c00280210dce1bac376802f1d0200246e8810d006e05bc0c68e6308b2368a004c031004e0084002802f1d0200f402486e90dce1bac37680330542019c776876b0ee609240ac92d11cc600241aa83090dfe0d1420783a9077605bc1668ec51b460c2c0c08e1d019a06b449e93c702ae179422a84bf0a062c1a018c021000a00bc740803d0092096c36586e70dd6186c13d8009006e37440188560806f1ba437586ed021a039c0b7818d04ea01346d140318dd21b9c37586ed00660674184834503a2103a017c0270d6a000e03f86e70dda126c060803d0092009c00286e90e4e1bac017803107520cdc1e282c7003e0dfc3ee82db0ede36ac5768067000600cc01b821f066a1bfc3f287f1062e4dfc7148db51c721a6408680e7020a0b82018c027000a012401e807f005e1b9c445830906aa00c41d883cb18fd00c639286e90e4e1b2437586ed1c52092472283cb0f4a36d434c80e704ea020c15282e11c7100be7168031005e019c3b992d126be39dc373888b0646040c6f54031875200bc033831b0ee500be37486eb0dda00bc0198037006200d46de8e7b1b1e392c087810d0212039c1e0816880ff00f40248027000a1ba437386ed06660ea419b83bb003e023c13a8081058e1f743b7820900ce00cc03f40818dd21bb416387dd0ede36ac576820900ce000c01980811b7237240fc830f025636ba047c7250e4e1c8c16487dd0ede36ac576820900ce000c019807f054e02046dc8249040e1172040c6eb0dda0434239818d1b06038c6cd407f8dd61bb46c7807f1b7901360188d2b041100f60408d43012601346b380211ade012437586ed0d3204340b7803d1ae602d46bd84b7011e11d423b847d1ad634fc235840913a606342b48d4b0192036431192a4816b01240108d6f004e01346b380930102350c37586ed021a00f46b9816f04b61b2c36383d1096611845098d3f1ac6063425e8d4e811f02046a18093004e00146ab80211ade012437486eb131a136c13a8833106a039c6d592d11aa60b1c4c083a90612222a01ec16f096a1b8c6a7818d1a7e11f401e826e81031b9c376809309361bac3d2873b154e03dc66c4057867e349a026c0211ade009c02686b3016a35da026c027009a015c0478d3f019600846b780490dd21bac16187e30f5a03a4100808108ea11e40b4839b1ad5020639380c10e46023c02480211ade009c0268d3f00ae032c0028d5705861f6c9a787e30f5a03a414f898d0102088c25892111af635ac30d81e681d31b9c37686e90dd606f45ac84750e8a1382065c6e904ea09e40f58d5a816b012421d825a811f01340d1808f004235bc16b8d6b004e00146ab80490d660b0c3ee93250c420cba049c021004e1ad46b7408f809a1ba4376827503f200846b780270dd61bb46aa8d43049235dc35980730f490136002804904b6030435e4049804e001401080c10dd21b9c375841d009a35bc6ab808f1ace024c1298d530cd6077c30d821f07ae1f3469f881505ae35ac25983cd0091024e02680211ade10940d1408f8042013420f8d6e809b0084213804d08463b4a03fc18d021901360108427083a10a477682490dd21b9c0108eed0cd6186c0028e81004e1bac731936507ae1f346d1881505ae3b7c1e684b90093158c299841a804f00840608eb11abe009c07e40298dd61bb40864027804e1db49a7876f0ed6030439287270052371409c81351c6637cc026807f016a086c75380491d6a229c16585d3066e243203fc0c11b8a1c9437487270dce1bac376819f0119013606080930b263a9c2598d871d6900a606086e90dd61bb434c810d02de00a46cb80310f2e01fc7558475080500a637586ed021a03044e9818d01b238cc09b8df2804f030437486eb0dda016c755842715da08240338e531b2e00cc6e280e70d3204340478402801300140108d6f1d02398c0ba9364800b001401080c10dd21b9c37680271d6208fc77680d300e603bc00481fb04ee349474c82bd0efa0cdc63840098182008400480050dd21b9c013823f1dda001c20e80ef15da1dcc96882311d621c9c37587230dda042c151829b0efa0c842a68ec51ba2115c086818d1c7d009e0608009000a1c9436787270e461bb4118823f005209d4013877d07420c2419b8321064a0d8c0268eb91cd63b2c703827d0362) (ReplayFast.packedGroup 6 0x17601a8bf5052e2fe2017c035068200bc1688063034e1d3c02e831303f6083407b89670112096c3f587ed05c61f1c3ff8e0d14ca1a8c092405d806a01741064063806a2d645aa868516b9017601a81650d0223dc2f38663034e0d0401780570ef600fa02bc035145a13a201fc03504e500be01a8ba9005e126a01ec509000900d639d807308be1c443a18c83066e00d45fd851f03ea0e0a01cc58d00bd00ce2bd8004803f0544002401987be096a001c0030b1e00fa001c0030aaa0d0c19b803300060bb41a08019007a02bc0528467000a00e42cb82e303b200cc18985e10056096c22980571a7a007c24d8cf305b60c3202bc4d500ad00e6001803d014a02bc23380050b1e0b441de81d1066e0a7402f834300660bb4189801904b60d0447d837706ae00344e5848b00ba050c01c819b01aa0a3c080812307220d9a02ec3e105c61cf4144850119ed015e1f0873d00fa33da01ec34303a20cdc0198313041a096c00182ed06ee163c16883bd0a4a0d0400c803d014607341c08087248a036c08e8bf10522023c98d800d048e092496d81230cae13c41f08cb50996123a01ec25b0686074419b803306260ddc2c7801906820b441de837f00060bb410688fb071e016c1f082d30a4a09d427a931b09e6018c1ab83870162170c159805710de00f40c4829280b732ac60f8bc7022e2df202bc01903b60d04091834303a20cdc019820d00060bb41bb858f05a20ef42928056807b0ea42ad8227057e1f746d5805b007a4c448a790a70266442202dc37704961ab400f849b022e33ca02bc03304b60bbc13181f10a86044c09b86ad1f81000e1bb858f03a20b441de852506860cdc1a0801911f6000c12d803307f6085c10681ef0e6e018c02b8291010e022c147805b263613cc05882ef06ae0acc0b285630a8a0a5430d869709ee098c0f885430dc204dc0af80670105016e1bb858f0682074410b83fb068607bc189820d04b6158c2db8357001a132432b83db0cd613c2001c337046a074419b83770b1e0d04168800309ea015c1de8291010e017426e841d0a4a0d0c00c88fb0b8a09d41d4820d00d6076c2da89d713a602c42bc855b056617441298227057e10ec33284b30fba1f8c0b2876f0f5a0bbc02d84d908ee3f3a035c343062608340e883370b1e0d0402e8597003200142a78603012601ac07b853c8127334c65481a701a101ae0028377041e124c3d081ae80bb163c0e88341066e0b4400184f500ae0ef447d8357006f15f412982b306d9000e001844306ad000e11e824704a20ddc2c781d105a20ef42928343066e006426e840700d627b41a0841d03a2153c31f870f00060174106831308b6059401b80230542044c28b905a806f00dc160813322590176039873b00ba00dc66683f71531000e00189e8811f0dc40b0858908a20c444eb408d8cfa1634031408983f60bea02bc37d00ae21a2041cf9d093e2a6c7be408198ba1cf462f40038006037a03fc00301fd01b6001841680d3000c1c2406780061442032c003113d018e001920880bf000c4bb4057800615aa026c00307a9012e001872e8093000c37240478e02052a01dcd3d18962ea46948b5d007634ea021c1fb028d01061458b8a807b3e9c8a88137221d00ee2f080fb0fd611bc16e81fb04fe279a01bd0c3214a42640e190d0806b303c01980b306820ddc13385950cf201cc388873b0e8614dc3a788e1036a06948e591cd0a3e312436e844d0e26048444e4033846a303a018c003082e07442384019800607441ca801926320f02002c005011100be34281948053194412d402789aa096a010c3e304b500560018190800b0874002400987ca04f416f40058686342439d81e88007009c002886100061b9c11e826b0a4500160018247002a000c22380c10886002437486e70d9610f436383d105423ae400287a50d6a3bb2004c02700521bb400186eb13d2036c00a8047047a110c21e80091db639ac7768e871c0e388c02181df079212cc02040098d9600143638003002a110c21e83d1004e00a437686eb008e1b9c10686e9042a034c0178561031e0084004402f8d9600143638003002a110c21e83d1004e00a437686e90dce034c10a86eb008e0434106802f004300840e4879c805f00244924029800608f400a80050e4a1b2c36387270dce1c8c22e8443087a0f44103845a804f09440014015802a096c002800301821c9437487270dce1bac39186ed048e288c10b82a301e600a42228db91b8a09f412884fd08b90056002800301821c9c37386eb0e461bb405d824726a601b451180150096094415180270ab2018c158826c804f1c8c060872705461c9437486e708ba36e46e28dcd000217dc13e8b48800b00140db873b0dd6000c02f86e90dda0f2c19f8ccd15322e6c5f580f702821e743f389fc8043000c3c08003036e017c37486cb0d8e1b9c22183d10542050425640058dd61c9439386ed000a0084076873b0426066c2c980088043008412d800301821c9439386eb0e461bb45118247042e11fc0148dc5000236e4128845d0cb60912010c00500061bac3768443088e1cec01089e901b20022010c0c10e461c9437487270dda37146e8845d0d66015a004c00301821b1c36784dd04660682002c0030e4a1c9c37386eb0e46001400481830886111c2b0818f048e08f40238db91b7a)))) (q (q (ReplayFast.packedGroup 6 0x1474097402da4d6059a009c33701da21bc2c781d100161774001806d093a16ac022801b002600962c781d10bba23ec1dc8343006e158a009c58f01da000c437804503a20ddc0cd8c7d00360f141a18237049e158c2c781d100161774272810f059e006c34e84d70a46004c09c8135005e43c2005c0ed03a2163c1bb819b000621bc00d8341066e00b41e2800b0686093412780b7098e16dc2b18025089200c46d0402d86fe0d0407681d10b1e0ddc0cd800310de006c7288bad0686043c01680450ba2089c020854f008e03dc3ad40478936009c064404181da07442c78e510686043c001886f06fe00b42e883b90036158c022834101da0ddc0cd8035073204740528da10892199c33281210a461d6c07b80d5093603cc15b4035808a0dfc1a09245074e00d404a82b3086e094c32386670cca048429180410bbe062c3ad402d81da0d0c08783410006006c08181d10b1e0ddc0cd8143045e018c090853703f603dc6fd807c804b3354130809b0d261d6433682e28037006c2ab810f06820744012401b8a960cdc09880470aae03b408785550682006c01284a90b16177436a86db007a1b7c27d8557021e21bc1bb8003001a0ebc0cd8a23093a16ac05c84f3099200b411c863b0c2a001a016c143047e1914291873d05c6037c134809280370cdc2c580470bba155c076810f0872006c11c823f0aae043c2c585dd068200b403f8024805b155c087858b0bba10e4076801b047214a41ee84d30aaa152c042802d0dae1c3c331806902420b8c0dc894b029621b43eb87e102c6180409a83cf01821a14049402d8b1617742aa80850aae043c21c80ed003608e402680510c1201b401640518dc20e7c33593630c8901362ab8529021e0d040768049009a18143bf805100a9011e2a5868d01da155c08785d10aaa011c033822700de0584261406f827204cc0b08f4480cf1554076804709521b7c2ab810f0ba20d041238a2310de02b4128861500ce0484099815b2242058489440678c2a04840ad915f02c2456a023c0ed0aae043c2aa8341008e288c02ac86f0049011e076854b0aae043c1a0858b005a21bc1bb819b008e189c09985b0808f0144001858b075e00c46298095077a028c0934025804a02b2016c557021e00b40788557013900b61a08464804b1cf403980f100cd006e06e80e7004a0fc41fc805500a2152c090834102b6036424d810f00360864115806b068a0b6c4378047017610643f9401b8022191c00d83d8804b009406e83f5004a0fcc06e80590bea0fbc1cf83eb01ce0044323806f018a02fc06b802d068a0344087858b074e152c1b5805f0262183c13680cf014d034607383ef068a191c06e80c507e60e7c06840d7840a14fa068c0a503a61cac749823101c901be01283f307de021406e80590bea179c1f580e70022191c0e084f3098e13240e5863f0cc201bc3bd814b044a035c0168165021e10e406880db068a0bdc0ab852f1145036e146834481a3191c06e84c90c7e035c03780e70bea0fbc1f9839f0b160e9414e811900be036c3078361014f029c91e40858e3606e45518084804b039c01283d3090e1dfa032c1fb24790096090802500ca056a012c02500cb1554073402581ba004403289ff027e009432380dd0f76039c1ee80d100060d12068c2e30c8e1eec03580c10682126c05d84d302d2043c3008ae3127d00961a0849b00ca00443cd836901820484073858b09a60f7405980f90d8220a401280bb01ce17d4057846901a101961a0849b02420f7424b816b01f20b8c17988cd05ba02b403280e281a31d04068416b8932125c06e864702d617bc10085910f760d120b5c0e70932125c1a08121002a126c1ee808705ba0b8c17981f503c6320a073c43502ee048436980e68297052c01940dd81ba05ac0bb827081bb0d0c0b5843502ee05d406e817502d605dc21a87410ec1037663a80dd18dd05de1f7847a82eb05ac21a802902b613bc1f9829882d710d40b5416f81122574142416b8aae148c003802907e6030426983dd05c606e40b48601104a1f0c30e81be82d3162c01e85d10065059e95b808482cb0ba409841638866096a0b0c41f04b5057e217825a82b7195c12d41598ad24b6a0abc569249500162bf800482ab160400241538b6a00120a8c5b30009053e0b080048297161400241478b06001209ec719000904ee1828052819f058c067409f8e56027a03fc1d100fd04b600183e682570fac0f9409f8e52027a054c0a9065104a62258480816b1d4c05a838d00f904961f0825a81070b7416d808280b7178440c4035806a016a091c035034d048601a8312807700d401d4041806a010208bc03509d1003601a800c822b00d42ba4113806a1282087c0350419042e01a8112805700d40154105806a129a081c0350ab1040601a844481ff00d40ec40fd806a082a07dc035025903e601a830081e700d444640ef806a145a074c03509d9039e01a832681c700d418f40ad806a02b206fc03502c9036601a8cf281ab00d45c540d1806a31fa066c0351951032e01a8bc6819300d45be40c1806a32e205dc03515e902d601a8bca816700d45ac40b1806a2d72057c0351a79024e01a8cbc811f00d467b408b806a2ff2043c035188d020e01a8bb280fb00d46114073806a2ea2035c03517f1019e01a8af880c700d400e88e10625) (q (ReplayFast.packedGroup 6 0x554132844b01f60d345ff402786860cdc08b800b126a0d0c087800106820cdc08b82e308a6000c16d83750b2e002c3f587e50fa221243f8816d0ae615bc0a186bf1bee19c412a8113024601e407d836506fe152c020400983f62584044400186860d0429b8343003603fc1a180010012043c00383370036045c00589350fca22b4013804311720dfc3f882db11d621241bf859705c613740168044808724d43f687b1036e03fc91e88770139010602188eb011d009e00589350fd61f3c3f2833701fe48f404e80fb00f60ecc46b814702a2050c02080af011e015c3ad8555007a009c09481548013000400d8337000e0d0c0878009022e0b6c1de84dd05c60dfc2cb800b126a1f9445688490fe200b40498045811e05440b6802f8a961d6a016c6fd0e721cf418a80df01b208642f38663033100261de837f001605cc08b400186820d0c29b800106fe0d041a1812100360cdc087800b01fe48f40fd80890fd61fb43e387ff00121d6c2aa8125143a056c057806b0a96010a000c00106820d0c090801b000e002c1de88b9036e14dc07f923d013a06ac04440018686048400d8337000e0d040058045000200b41578072805b00bc3f587ed01fe48f404e80fb08de1ec403d8281069a05ea000c3430682001c19b801b008a0d44090800b0a6e00bc01687eb0fda03fc91e809d01f61f1c23787b10ffe01ec14081fb029a05f4004832d02a200040db875b013236940298410800348f404e80ff00f6043c922809706e6000423980531ff64094355810a808b002c1de837f248a04b40a18537005b0e2c07d401b800e0d041a1800b00360ddc0018063077a4adc0da801080370d0c19b811700360d0c19b80070682002c0228375002a14dc016802f078a1fb40db809d048203ea022c3410686006c19b85970016011401c8537005e1f946cf800b013a03ec1d1814d09fe14049b5875b0a96023a022c341068614dc1a182e30cf204842f083410e56006c003810f00160b6c49a80650fca247c01880af0dfa01143af854b008f13fc3ad403182b61abc358851309ce0434858401b86860cdc2cb80070682043c09e8151011a00ac018872b0cf20484171801b00e602c4057808b01d2023c16d851913ce1d4c289815a80370b8c09e808d02a214dc00d80458bc2002c021837f078a06dc2ea8935008a1fac399844b1385011649a80650fda027446687b102fa0f741a740438e7a14dc0b980d880831fc41ff80378e7a0362018c03100720d0c1a0813d0b1a012c04681510016174401b84a30ac60fb4008403780720d0400584f9002100c61a18337027a00e404681510b2e002c225854705c600ac01787eb0fca1f446cf8845247a03ec12c80310cee03a40d9808e80630b8c39e923d00c201aa017c08305e900b604684dd028900a691e807b01fd008e19b811680430064293401b8e7a01aa003c007046e093c1dc83c3140e006c3948319015218fa00dc021049a0d0c11b824f03ca0efc19b82d100360b54087834100da012c04b858b002604040828057022900861278237000e0b441a0834300161c245bf89f303ae0d84008401b8b1a0b3c1a1831d00360e241e185dc8037001c1a1831d0632133c11b824f0c7d0046090803b0a6e0b8c91e858701f5001e1688343000e006c01080230026004491e40238c8e148c2c680230052046c1f680ab10f228fa008c34301fe0b4400d86470042001c027834306820044016871b00da040403d809c805b0d0c291800b05c6037c2f182e501f500861a182d1247a0d0c29183370816006c1a08007002219e417185e3004214dc2918337081600b429182e30bc6037c33c8729001624d416d87eb0fca1d7c3e884fb0ce2112c017803309fe06fc066402f8e3a00ba010c3410686043c005849b0eb601ac49a82db145a1f943af80d9004213fc0a840118022148c1a0800b0b161554014849b015e1be4011867905c6037c06085e3066e01ac49a82db0fd61f943af87d109f619c40df844b0066054c18c402385a202cc1a0849b0a46002c02f808705c6037c2f182e480370d0c00d809101be0d0c087800b049e0f0c12690d11fb2458c09b854b123644b200dc00700361c7436c89dc80370d0c06f809105a20b8c29180070026006c011923d005f148c17185e301be002c17280fb0a460b8c2f180df00160dac19b822f081603fc08b893505b61fac3f2875f0fa219c40df844b028e05440a980fd00e20c62016c73d0115008e2f1801305a20aec1a083430016222491e82e501f60dac11780210e7a1adc04984d3004e0d5c333810d21a100861688343247a0b541a0800d0182027404b807b0201006e3f3801b00161cf449a833700d5006e0058935066e022a009c3430a8d001e1a1852305a20aec1a08121000e14dc16883410686002c009801b0fd6022491e401b8f8e30d439e80f8800f157c09085230016001c00d807501a6097401181fb011205bc07787eb07ba139c23787d1050601dc252842b05c5006e0058537024248f40fd88e70111004e0588043015d001e0908007002600843ad4013824214dc50e923c8017006c1a080bd01da21bc001858f03a2002c2ee85f501720ddc0cd8143003600b40368013093a153c2a8804509e60e7c006810f09920cdc0cb83db0a4600a411c824f08c6053c17180df0e7a178c17780930ea6) (ReplayFast.packedGroup 5 0x3417180010682002c19b8117126a48f4007858d003a1f9416d80070896008433c81210bc2002401880af0dfa1d7c27d80330a02006a010c2e30682002c08b8935247a1f946cf82db002300e400880fb085a11b43fb80b507ba041a00ec00b126a1f9417185230bc617ac27d87eb0fa2037c338844b0066044400dc4ff005e00fa00cc10f018e03a408f8036802f24fc08b40158eb61fb43ff81ba801b001c0008357066e0ddc0e8800306820d0c005800d002a07b403184e705a613d40da873d007500560008343001a0b8c00383bd06ae0ddc0e8858f0a4a23ec00b839926c60db400c80a5025a050c0a780150ac60f6c29180df0e7a024c2008752802b005c00383bd00320294096835f02ba053c0008357098a0d0c0018015001a0b8c19b837703a2163c29288fb0682002c2a5812b042203fc229873d016203a4075810920b900662c7801700020d5c47d8007077a0e641b6936300be1c6c1a18003002a0034171837f066e0ddc0e885250682002c1c7844f013e02e40a1814f02ba0d7c1ae886f02b2052400c854b0a56073c024870f0c3603fc229873d005601cc045808f01d207543b185a10b4a4e4c8864019821e0d04434843f01be0bbc39e809300321d4a00bc3430002001c19b83bd06ae0ddc0e8858f0006043c1a09245053a13cc2aa84430a9e009401a8868802b0cdc1de81210cfe0074036829d26360512007c3430139000e007834300060272007c341068614dc005800f126a008a007c01508ea0d0c01082e30b160d0429b800306ea0004003810f00161fac3f287ed0fa21fc43d8801b01f61c6c0508121001e114c01384eb06fe0e5c02e854b05b60102007c58b00020d04005801f007a050c0198179001e06dc29880170bb9006e3f687b10fca367c00d801f02860e2c2468178802b0d0c1a08537000e00b41a083430a6e002c00a402186820d0c29b8007001600840218015926a0bd40228015066e032a022c3410a6e0cdc0414043868214dc016c7ed0f621f946cf8375001603fc0468015027a006c07d4021866e0d0c1a08537001600843f2804480430d0c08783410a6e0dd400580450fda010c3ff813d028e0284090802d0eb61b0c40f80210a9e00fa022c935022d010e3e180430242011c0164043830a016412a82e301be19d2016c7ed0ffe0b7c3ad402786ea0f140db817d02f201dc0a1817106ca048402d82e2803703d4246923680030d0c1a085370686006c07f83430682043c00383370002045c16d800306ea002c1718027027a051c0a98151014200ac09085e1126a1fac3f287ed0fa21fc43af87b109f6010404e837f078a074c0db81790286))) (q (ReplayFast.packedGroup 3 0x43c19b8009002e0d0c003800d001e0d04001800100161fb43d8802901860012004c01701fe114c3f687b10fd61f3c0058029090205f426981b70bba162c00a4005828e007c002810106b203842ee400786860d0429b80010b1a0d0c171800d001e0d04001800b066e045c49a82db0fca367c00e923d0022001c0018343021e0034171800100160cdc08b8935247a003c2c687ed0ece0b6c33c8489024217742f0800905f206dc00c81410a9e057a003c01b00060d0c00682e300020d040058337022e24d43f587d1247a003c2c6801d000e008433c81210bc2019400484eb006202bc398917b0276431a00dc0030686) (q (ReplayFast.packedGroup 2 0x24002881f0021001e0048005126a1fb43ff8a65000e1d2c17e4009801214b2008c011000f001c296400f8e7a003a001c00306f1000619d80008023000c040400f80062ef2006c003177d002e00185648013155c00040078aa20002002c5d700070d0c000c74f1906004c1a1800705c6003400780030002) (ReplayFast.packedGroup 1 0xc1a080090016000407b8004800300041a0800a800300040068011000e003a008c741001b001c008800100190046003874b00022fea003c2db000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42302 : (runProg 6 (evenMask 217) (s42302,get4 s42302 0) p42302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h5 h8 h23 h35 h64 h76 h79 h84 h92 h99 h108 h117 h120 h127
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s42302 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,Z6906,(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z4616,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1762,Z5512,Z1762,Z1762⟩,⟨(R (R Z2586 u54 54) u58 58),Z6214,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z3818,Z7070,(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4857 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5651 u120 120) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z6430,Z2825,Z2825⟩⟩,⟨⟨Z473,Z4084,Z7219,Z473⟩,⟨(R u92 Z1325 92),Z5206,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u57 Z2095 57),(R Z5831 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z6714,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z680,Z4402,Z7572,Z680⟩,⟨Z1554,(R Z5379 u120 120),Z1554,Z1554⟩,⟨Z2346,Z6032,Z2346,Z2346⟩,⟨Z3382,Z6801,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,Z6954,(R u65 Z28 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z4674,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u35 Z1821 35),(R Z5541 u127 127),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u35 Z2623 35),Z6284,(R u35 Z2623 35),(R u35 Z2623 35)⟩⟩,⟨⟨(R u71 Z319 71),Z3862,Z7102,(R u71 Z319 71)⟩,⟨Z1127,(R (R Z4899 u76 76) u117 117),Z1127,Z1127⟩,⟨Z1969,(R (R Z5702 u117 117) u120 120),Z1969,Z1969⟩,⟨(R (R Z2877 u117 117) u127 127),Z6488,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z514 u3 3),Z4224,Z7270,(R Z514 u3 3)⟩,⟨(R u92 Z1372 92),Z5239,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5856 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3199 126),Z6734,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z704,Z4452,Z7662,Z704⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5412 u117 117) u120 120),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2412,Z6080,Z2412,Z2412⟩,⟨Z3437,Z6824,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z6991,(R u1 Z44 1)⟩,⟨(R u84 Z1006 84),(R (R Z4720 u117 117) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 Z1861 108),(R (R Z5581 u117 117) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2663 u99 99),Z6332,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3994 u76 76),Z7149,(R u71 Z368 71)⟩,⟨(R (R Z1204 u20 20) u23 23),Z4971,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5765 u120 120),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u57 Z2946 57),Z6572,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4278,Z7344,(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5286,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u108 Z2216 108),Z5956,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6753,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z777,Z4494,Z777,Z777⟩,⟨(R u92 Z1644 92),Z5446,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6122,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3493,Z6858,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z156,Z3760,Z7050,Z156⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z4782 u76 76),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R Z1897 u5 5),Z5625,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2694,Z6380,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),(R Z4030 u76 76),Z7189,(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z5031,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2056 u8 8),Z5794,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2962 121),Z6656,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,Z4344,Z7486,Z635⟩,⟨Z1495,(R Z5323 u117 117),Z1495,Z1495⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5988,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3328,Z6780,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z817 1),(R Z4550 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5491 u120 120),Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6172,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z6887,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z6915,(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z4632,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u35 Z1768 35),(R Z5518 u120 120),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2598,Z6228,Z2598,Z2598⟩⟩,⟨⟨Z288,Z3827,Z7076,Z288⟩,⟨Z1107,(R Z4866 u76 76),Z1107,Z1107⟩,⟨Z1953,(R Z5662 u127 127),Z1953,Z1953⟩,⟨Z2833,Z6444,Z2833,Z2833⟩⟩,⟨⟨(R Z487 u76 76),Z4114,Z7226,(R Z487 u76 76)⟩,⟨Z1341,(R Z5218 u117 117),Z1341,Z1341⟩,⟨(R u121 Z2115 121),(R Z5835 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z6718,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z684,Z4414,Z7609,Z684⟩,⟨Z1563,(R Z5387 u120 120),Z1563,Z1563⟩,⟨(R u126 Z2384 126),Z6044,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z6807,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z6960,(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R Z4694 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u35 Z1828 35),Z5559,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u35 Z2632 35),Z6294,(R u35 Z2632 35),(R u35 Z2632 35)⟩⟩,⟨⟨(R u71 Z326 71),Z3868,Z7107,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z4903 u76 76) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R u64 Z2886 64),Z6500,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z535,Z4234,Z7285,Z535⟩,⟨Z1378,Z5256,Z1378,Z1378⟩,⟨(R u108 Z2164 108),(R Z5862 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3207 126),Z6739,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4464,Z7803,(R u7 Z714 7)⟩,⟨Z1606,(R Z5417 u127 127),Z1606,Z1606⟩,⟨Z2420,Z6094,Z2420,Z2420⟩,⟨Z3446,Z6831,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z7030,(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z4728 u120 120) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1867 u99 99),(R (R Z5585 u120 120) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2667,Z6348,Z2667,Z2667⟩⟩,⟨⟨Z387,(R Z4002 u76 76),Z7164,Z387⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z4987 u117 117),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u71 Z2013 71),(R Z5776 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),Z6592,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z605,Z4294,Z7415,Z605⟩,⟨Z1458,Z5301,Z1458,Z1458⟩,⟨(R Z2241 u99 99),Z5964,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6759,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z783 u8 8),(R Z4510 u127 127),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5463 u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2463,Z6134,Z2463,Z2463⟩,⟨Z3503,Z6869,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z3778,Z7054,(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1060,(R Z4797 u76 76),Z1060,Z1060⟩,⟨(R Z1918 u117 117),(R Z5635 u120 120),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u84 Z2712 84),Z6392,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4042 u76 76),Z7196,(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5047 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2069,(R Z5804 u120 120),Z2069,Z2069⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6672,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4358 u120 120),Z7503,(R Z649 u79 79)⟩,⟨Z1499,(R Z5337 u120 120),Z1499,Z1499⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨Z3339,Z6785,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),Z4570,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z5497,Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z6892,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z6919,(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R Z4646 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u35 Z1779 35),(R Z5529 u120 120),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2607,Z6244,Z2607,Z2607⟩⟩,⟨⟨Z294,Z3837,Z7083,Z294⟩,⟨Z1114,(R (R Z4882 u76 76) u127 127),Z1114,Z1114⟩,⟨Z1957,Z5691,Z1957,Z1957⟩,⟨Z2842,Z6452,Z2842,Z2842⟩⟩,⟨⟨Z491,Z4192,Z7239,Z491⟩,⟨Z1361,Z5224,Z1361,Z1361⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨Z691,Z4422,Z7630,Z691⟩,⟨(R Z1574 u23 23),(R Z5400 u120 120),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u126 Z2391 126),Z6052,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,Z6813,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z6971,(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4702,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1837,(R Z5563 u120 120),Z1837,Z1837⟩,⟨Z2643,Z6304,Z2643,Z2643⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z3974 u76 76),Z7123,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1171 71),Z4929,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 Z2896 64),Z6514,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4252 u127 127),Z7295,(R (R Z544 u76 76) u79 79)⟩,⟨Z1393,Z5260,Z1393,Z1393⟩,⟨Z2187,(R Z5866 u120 120),Z2187,Z2187⟩,⟨(R u64 Z3219 64),Z6745,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4472,Z7815,(R u7 Z722 7)⟩,⟨(R u64 Z1626 64),(R Z5427 u117 117),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2427,Z6104,Z2427,Z2427⟩,⟨Z3456,Z6837,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7039,(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4742 u76 76),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1876,(R Z5597 u127 127),Z1876,Z1876⟩,⟨Z2672,Z6356,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z396 1),(R Z4012 u76 76),Z7172,(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z5000,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2024 u99 99),Z5781,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2954 121),Z6608,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z615,(R Z4312 u127 127),Z7433,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5306 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2274 108),Z5972,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨Z800,Z4528,Z800,Z800⟩,⟨(R u35 (R u1 Z1675 1) 35),(R Z5480 u127 127),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨(R u108 Z2485 108),Z6150,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,Z6875,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3786,Z7059,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u117 117),(R Z4814 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1922 u117 117),Z5641,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z452,Z4056,Z7201,Z452⟩,⟨Z1288,(R Z5052 u117 117),Z1288,Z1288⟩,⟨Z2078,(R Z5812 u117 117),Z2078,Z2078⟩,⟨(R u57 Z3019 57),Z6686,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z653,(R Z4368 u127 127),Z7513,Z653⟩,⟨(R u126 Z1536 126),(R Z5349 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6012,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,Z6791,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z856 65),Z4590,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,(R Z5502 u127 127),Z1753,Z1753⟩,⟨(R Z2556 u117 117),Z6188,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,Z6898,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3658,Z6934,(R u65 Z24 65)⟩,⟨Z917,(R Z4662 u120 120),Z917,Z917⟩,⟨(R u35 (R Z1790 u3 3) 35),Z5537,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2612,Z6264,Z2612,Z2612⟩⟩,⟨⟨Z298,Z3854,Z7093,Z298⟩,⟨Z1123,(R (R Z4893 u76 76) u127 127),Z1123,Z1123⟩,⟨Z1963,(R Z5697 u127 127),Z1963,Z1963⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6474,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z497,Z4214,Z7247,Z497⟩,⟨(R Z1365 u28 28),(R Z5232 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2131,(R (R Z5851 u120 120) u127 127),Z2131,Z2131⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6729,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z700,Z4434,Z7640,Z700⟩,⟨Z1581,Z5406,Z1581,Z1581⟩,⟨Z2402,Z6060,Z2402,Z2402⟩,⟨Z3427,Z6818,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z6981,(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R (R Z4712 u117 117) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1857,(R Z5573 u117 117),Z1857,Z1857⟩,⟨Z2657,Z6318,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z364 71),(R Z3986 u76 76),Z7140,(R u71 Z364 71)⟩,⟨Z1177,(R Z4951 u127 127),Z1177,Z1177⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5750 u120 120),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u57 Z2939 57),Z6526,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z557,Z4266,Z7309,Z557⟩,⟨(R u92 Z1427 92),(R Z5267 u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u35 Z2206 35),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R Z3237 u61 61),Z6749,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z759,Z4480,Z7852,Z759⟩,⟨(R u92 Z1637 92),Z5435,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2438,Z6114,Z2438,Z2438⟩,⟨Z3472,Z6851,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,Z7044,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z4750 u76 76) u127 127),Z1032,Z1032⟩,⟨Z1885,Z5615,Z1885,Z1885⟩,⟨Z2680,Z6368,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),(R Z4020 u76 76),Z7180,(R u65 Z415 65)⟩,⟨Z1235,(R Z5018 u120 120),Z1235,Z1235⟩,⟨(R Z2052 u8 8),(R (R Z5787 u120 120) u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2958 121),Z6620,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z623 u5 5),Z4322,Z7465,(R Z623 u5 5)⟩,⟨Z1476,(R Z5310 u120 120),Z1476,Z1476⟩,⟨(R u108 Z2282 108),Z5980,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3324,Z6773,Z3324,Z3324⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4540 u117 117),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1704 65),(R Z5485 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2493 108),Z6162,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3545,Z6883,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z265,Z3800,Z7066,Z265⟩,⟨Z1079,(R (R Z4837 u76 76) u127 127),Z1079,Z1079⟩,⟨Z1928,(R (R Z5647 u117 117) u120 120),Z1928,Z1928⟩,⟨(R u126 Z2815 126),Z6416,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,Z4064,Z7210,Z459⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5056 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2082 u120 120),Z5818,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3029 57),Z6708,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4388,Z7543,(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5361,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,Z6024,Z2336,Z2336⟩,⟨Z3373,Z6795,Z3373,Z3373⟩⟩,⟨⟨Z881,Z4598,Z881,Z881⟩,⟨Z1758,(R Z5506 u120 120),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),Z6202,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3589,Z6902,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,Z6909,(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R Z4618 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,Z5513,Z1763,Z1763⟩,⟨Z2587,Z6216,Z2587,Z2587⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),Z3821,Z7071,(R (R Z271 u5 5) u8 8)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4858 u76 76) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5652 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z6432,Z2826,Z2826⟩⟩,⟨⟨Z483,Z4086,Z7222,Z483⟩,⟨(R u92 Z1326 92),Z5208,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u57 Z2100 57),(R (R Z5832 u117 117) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z6715,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z681,(R Z4406 u117 117),Z7577,Z681⟩,⟨Z1556,Z5380,Z1556,Z1556⟩,⟨(R u126 Z2377 126),Z6034,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z6803,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,Z6957,(R u65 Z29 65)⟩,⟨(R (R Z943 u3 3) u23 23),(R Z4684 u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u35 Z1822 35),Z5549,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u35 Z2625 35),Z6286,(R u35 Z2625 35),(R u35 Z2625 35)⟩⟩,⟨⟨(R u71 Z321 71),Z3863,Z7104,(R u71 Z321 71)⟩,⟨Z1128,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1128,Z1128⟩,⟨Z1971,(R Z5705 u120 120),Z1971,Z1971⟩,⟨(R u64 Z2883 64),Z6490,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R Z515 u3 3),Z4226,Z7271,(R Z515 u3 3)⟩,⟨(R u92 Z1373 92),(R Z5243 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5859 u117 117) u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3204 126),Z6735,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4456 u117 117),Z7685,(R u7 Z707 7)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5414 u117 117) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2413,Z6082,Z2413,Z2413⟩,⟨Z3441,Z6826,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z7011,(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4722 u120 120),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u108 Z1862 108),(R Z5582 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2664 u99 99),Z6340,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3996 u76 76),Z7150,(R u71 Z369 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z4975 u117 117),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u7 Z1997 7),Z5766,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6580,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4280,Z7367,Z599⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5287,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u108 Z2219 108),Z5958,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6755,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z779 u8 8),(R Z4504 u120 120),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R u92 Z1649 92),Z5452,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6124,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3498,Z6860,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z3763,Z7051,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z4783 u76 76) u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1899,(R Z5629 u120 120),Z1899,Z1899⟩,⟨(R u84 Z2696 84),Z6382,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4034 u76 76) u117 117),Z7191,(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R Z5035 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2058,(R Z5795 u127 127),Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z6664,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,Z4350,Z7488,Z644⟩,⟨Z1496,(R Z5324 u120 120),Z1496,Z1496⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5994,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3331,Z6781,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z823 1),Z4554,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5494,Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z6174,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,Z6888,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z6916,(R u1 Z17 1)⟩,⟨(R u84 Z903 84),(R Z4640 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u35 Z1770 35),(R Z5520 u127 127),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2599,Z6232,Z2599,Z2599⟩⟩,⟨⟨Z290,Z3830,Z7077,Z290⟩,⟨Z1108,(R (R Z4867 u76 76) u127 127),Z1108,Z1108⟩,⟨Z1954,Z5670,Z1954,Z1954⟩,⟨Z2836,Z6446,Z2836,Z2836⟩⟩,⟨⟨(R Z488 u76 76),Z4116,Z7227,(R Z488 u76 76)⟩,⟨Z1352,Z5220,Z1352,Z1352⟩,⟨(R u121 Z2117 121),(R (R Z5836 u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z6719,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z686,Z4416,Z7621,Z686⟩,⟨Z1565,Z5388,Z1565,Z1565⟩,⟨(R u126 Z2386 126),Z6046,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z6809,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z6966,(R u65 Z33 65)⟩,⟨(R u84 Z952 84),(R Z4696 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1830,Z5560,Z1830,Z1830⟩,⟨(R u35 Z2633 35),Z6296,(R u35 Z2633 35),(R u35 Z2633 35)⟩⟩,⟨⟨(R u71 Z328 71),Z3875,Z7109,(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z4921,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,Z5723,Z1975,Z1975⟩,⟨(R u64 Z2887 64),Z6502,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4240 u117 117),Z7290,(R (R Z540 u76 76) u79 79)⟩,⟨Z1384,(R Z5257 u127 127),Z1384,Z1384⟩,⟨(R u108 Z2166 108),(R (R Z5863 u117 117) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3208 126),Z6740,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4466 u127 127),Z7806,(R u7 Z716 7)⟩,⟨Z1614,Z5418,Z1614,Z1614⟩,⟨Z2423,Z6096,Z2423,Z2423⟩,⟨Z3447,Z6833,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,Z7036,(R u65 Z65 65)⟩,⟨(R u84 Z1012 84),(R Z4730 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1871,(R Z5586 u127 127),Z1871,Z1871⟩,⟨Z2668,Z6350,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),(R Z4004 u76 76),Z7165,(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R Z4990 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2018 71),Z5777,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6594,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z606,(R Z4304 u120 120),Z7418,Z606⟩,⟨Z1459,(R Z5303 u117 117),Z1459,Z1459⟩,⟨(R u108 Z2269 108),Z5966,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6761,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z784 u8 8),Z4514,(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2464 64),Z6136,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3505,Z6871,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3780,Z7055,(R u84 Z186 84)⟩,⟨Z1070,(R (R Z4798 u76 76) u127 127),Z1070,Z1070⟩,⟨Z1919,(R Z5637 u127 127),Z1919,Z1919⟩,⟨(R Z2713 u120 120),Z6394,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z436,(R Z4044 u76 76),Z7197,Z436⟩,⟨(R u121 Z1277 121),(R Z5048 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,Z5805,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6680,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z650,Z4362,Z7506,Z650⟩,⟨(R u126 Z1530 126),Z5338,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2308,Z6006,Z2308,Z2308⟩,⟨Z3351,Z6787,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R Z4580 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R Z5498 u127 127),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6182,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6893,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z6920,(R u65 Z21 65)⟩,⟨Z908,(R Z4648 u127 127),Z908,Z908⟩,⟨(R u35 (R Z1787 u3 3) 35),Z5530,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2608,Z6248,Z2608,Z2608⟩⟩,⟨⟨Z295,Z3839,Z7084,Z295⟩,⟨Z1118,(R Z4889 u76 76),Z1118,Z1118⟩,⟨Z1960,Z5693,Z1960,Z1960⟩,⟨(R Z2849 u23 23),Z6460,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R Z492 u76 76),Z4196,Z7240,(R Z492 u76 76)⟩,⟨(R Z1362 u28 28),Z5227,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2125 121),(R (R Z5847 u117 117) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3095 u28 28) u44 44) u58 58),Z6725,(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58)⟩⟩,⟨⟨Z692,Z4424,Z7631,Z692⟩,⟨(R Z1577 u23 23),(R Z5402 u127 127),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u126 Z2393 126),Z6054,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,Z6815,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,Z6973,(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z4704,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1844 u44 44),(R Z5565 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2644,Z6306,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z361 71),(R Z3976 u76 76),Z7125,(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z4946,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z5746 u127 127),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z2897,Z6516,Z2897,Z2897⟩⟩,⟨⟨Z547,Z4256,Z7296,Z547⟩,⟨(R u92 Z1421 92),Z5261,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2189,(R (R Z5867 u120 120) u127 127),Z2189,Z2189⟩,⟨(R u64 Z3220 64),Z6746,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4474,Z7840,(R u7 Z723 7)⟩,⟨(R u92 Z1633 92),Z5429,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2428,Z6108,Z2428,Z2428⟩,⟨Z3469,Z6838,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z7040,(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),(R Z4745 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1879,Z5601,Z1879,Z1879⟩,⟨Z2674,Z6358,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z398 1),(R Z4014 u76 76),Z7173,(R u1 Z398 1)⟩,⟨Z1222,(R Z5001 u127 127),Z1222,Z1222⟩,⟨Z2030,(R Z5784 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6610,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z618,Z4316,Z7436,Z618⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5307 u117 117) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2276 108),Z5974,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3319,Z6766,Z3319,Z3319⟩⟩,⟨⟨Z804,Z4530,Z804,Z804⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2487 108),Z6152,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3521,Z6876,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3793,Z7062,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z4822 u76 76) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5643 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z453,Z4058,Z7203,Z453⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5053 u117 117) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),(R Z5814 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3020 57),Z6688,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,Z4372,Z7520,Z654⟩,⟨(R u126 Z1539 126),(R Z5351 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6018,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3357,Z6792,Z3357,Z3357⟩⟩,⟨⟨Z859,Z4592,Z859,Z859⟩,⟨Z1755,(R (R Z5503 u117 117) u120 120),Z1755,Z1755⟩,⟨Z2560,Z6190,Z2560,Z2560⟩,⟨Z3574,Z6899,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,Z6937,(R u65 Z25 65)⟩,⟨Z932,(R Z4664 u120 120),Z932,Z932⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z5538 u117 117),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2613,Z6272,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3858,Z7094,(R u7 Z315 7)⟩,⟨Z1124,(R (R Z4894 u76 76) u117 117),Z1124,Z1124⟩,⟨Z1965,(R Z5699 u120 120),Z1965,Z1965⟩,⟨(R (R Z2874 u117 117) u120 120),Z6476,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z499,Z4216,Z7262,Z499⟩,⟨(R Z1366 u28 28),(R Z5234 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2136,(R Z5852 u127 127),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6731,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z701,Z4436,Z7641,Z701⟩,⟨Z1584,(R Z5407 u127 127),Z1584,Z1584⟩,⟨Z2404,Z6066,Z2404,Z2404⟩,⟨Z3428,Z6820,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z6983,(R u1 Z41 1)⟩,⟨(R u84 Z1003 84),(R Z4714 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 Z1858 108),(R Z5577 u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2660 u99 99),Z6320,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z365 71),(R Z3988 u76 76),Z7142,(R u71 Z365 71)⟩,⟨Z1182,Z4955,Z1182,Z1182⟩,⟨(R u7 Z1992 7),(R (R Z5751 u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6528,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4268,Z7320,(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5275,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u35 Z2207 35),(R (R Z5871 u117 117) u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6750,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z770,Z4484,Z770,Z770⟩,⟨(R u92 Z1638 92),(R Z5439 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2449 u79 79),Z6116,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3488,Z6853,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3755,Z7045,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R Z4768 u76 76),Z1041,Z1041⟩,⟨Z1888,(R Z5616 u127 127),Z1888,Z1888⟩,⟨Z2683,Z6370,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z418 65),(R Z4022 u76 76),Z7183,(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5019,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2053 u8 8),(R Z5788 u127 127),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2959 121),Z6622,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z625 u5 5),Z4328,Z7466,(R Z625 u5 5)⟩,⟨Z1484,(R (R Z5311 u120 120) u127 127),Z1484,Z1484⟩,⟨(R u108 Z2285 108),Z5982,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3325,Z6774,Z3325,Z3325⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4544 u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1706 u99 99),Z5486,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u108 Z2498 108),Z6164,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3546,Z6884,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z267,Z3801,Z7067,Z267⟩,⟨Z1082,(R (R Z4846 u76 76) u120 120),Z1082,Z1082⟩,⟨Z1931,(R Z5648 u117 117),Z1931,Z1931⟩,⟨(R u126 Z2816 126),Z6418,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z461,Z4068,Z7212,Z461⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5197,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2083,(R Z5822 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6710,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4390,Z7554,(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z5370 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2342,Z6026,Z2342,Z2342⟩,⟨Z3375,Z6797,Z3375,Z3375⟩⟩,⟨⟨Z882,Z4602,Z882,Z882⟩,⟨Z1759,(R (R Z5507 u120 120) u127 127),Z1759,Z1759⟩,⟨(R (R Z2582 u54 54) u58 58),Z6204,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3591,Z6903,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z6912,(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z4620 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1764,Z5514,Z1764,Z1764⟩,⟨Z2589,Z6224,Z2589,Z2589⟩⟩,⟨⟨(R Z272 u5 5),Z3823,Z7073,(R Z272 u5 5)⟩,⟨Z1103,(R Z4862 u76 76),Z1103,Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5660 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2827,Z6440,Z2827,Z2827⟩⟩,⟨⟨Z484,Z4094,Z7224,Z484⟩,⟨(R u92 Z1328 92),Z5211,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u57 Z2102 57),(R Z5833 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3047 121),Z6716,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z682,(R Z4408 u117 117),Z7587,Z682⟩,⟨Z1557,(R Z5381 u127 127),Z1557,Z1557⟩,⟨(R u126 Z2380 126),Z6036,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,Z6804,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z6958,(R u65 Z30 65)⟩,⟨(R u84 Z947 84),Z4686,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u35 Z1824 35),Z5551,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u35 Z2629 35),Z6288,(R u35 Z2629 35),(R u35 Z2629 35)⟩⟩,⟨⟨(R u71 Z322 71),Z3864,Z7105,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z4901 u76 76) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1972,(R (R Z5706 u120 120) u127 127),Z1972,Z1972⟩,⟨Z2884,Z6492,Z2884,Z2884⟩⟩,⟨⟨(R Z518 u3 3),Z4228,Z7280,(R Z518 u3 3)⟩,⟨(R u92 Z1375 92),(R Z5244 u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5860 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6736,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4458 u120 120),Z7699,(R u7 Z710 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5415 u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2414,Z6084,Z2414,Z2414⟩,⟨Z3443,Z6827,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z7013,(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R Z4724 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1863,(R (R Z5583 u117 117) u127 127),Z1863,Z1863⟩,⟨(R Z2665 u99 99),Z6342,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3998 u76 76),Z7158,(R u71 Z370 71)⟩,⟨(R (R Z1206 u8 8) u23 23),Z4979,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u71 Z2007 71),(R Z5767 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6582,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z602,Z4284,Z7372,Z602⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5290,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R u108 Z2221 108),Z5960,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6756,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z780 u8 8),Z4506,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R Z1656 u128 128),(R Z5461 u120 120),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2454,Z6126,Z2454,Z2454⟩,⟨Z3500,Z6861,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3775,Z7052,(R (R Z163 u3 3) u8 8)⟩,⟨Z1051,(R Z4793 u76 76),Z1051,Z1051⟩,⟨Z1902,Z5630,Z1902,Z1902⟩,⟨(R u84 Z2702 84),Z6384,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4036 u76 76) u117 117),Z7193,(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5044 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2061,(R Z5798 u117 117),Z2061,Z2061⟩,⟨(R u121 Z2964 121),Z6666,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z646 u79 79),Z4352,Z7489,(R Z646 u79 79)⟩,⟨Z1497,Z5325,Z1497,Z1497⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5996,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3333,Z6782,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z825 1),Z4562,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,(R Z5495 u117 117),Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6176,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,Z6889,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3644,Z6917,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z904 84),Z4642,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u35 Z1771 35),Z5524,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2602,Z6236,Z2602,Z2602⟩⟩,⟨⟨Z291,Z3833,Z7079,Z291⟩,⟨Z1109,(R (R Z4880 u76 76) u120 120),Z1109,Z1109⟩,⟨Z1955,Z5685,Z1955,Z1955⟩,⟨Z2837,Z6448,Z2837,Z2837⟩⟩,⟨⟨(R Z489 u76 76),(R Z4118 u127 127),Z7232,(R Z489 u76 76)⟩,⟨Z1355,(R Z5221 u127 127),Z1355,Z1355⟩,⟨(R u121 Z2119 121),(R Z5837 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z6720,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z689,(R Z4418 u127 127),Z7622,Z689⟩,⟨Z1566,(R Z5394 u120 120),Z1566,Z1566⟩,⟨(R u126 Z2388 126),Z6048,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,Z6810,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z6969,(R u65 Z34 65)⟩,⟨Z969,(R Z4698 u120 120),Z969,Z969⟩,⟨Z1831,Z5561,Z1831,Z1831⟩,⟨Z2635,Z6298,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z329 71),Z3880,Z7113,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z4923,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1976,(R Z5724 u127 127),Z1976,Z1976⟩,⟨Z2888,Z6504,Z2888,Z2888⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4246,Z7292,(R (R Z541 u76 76) u79 79)⟩,⟨Z1385,Z5258,Z1385,Z1385⟩,⟨(R u108 Z2173 108),(R Z5864 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3209 126),Z6742,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4468 u127 127),Z7809,(R u7 Z719 7)⟩,⟨(R u64 Z1615 64),Z5420,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2425,Z6100,Z2425,Z2425⟩,⟨Z3449,Z6834,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7037,(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4732 u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1873,Z5590,Z1873,Z1873⟩,⟨Z2669,Z6352,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z392 1),(R Z4006 u76 76),Z7166,(R u1 Z392 1)⟩,⟨Z1210,Z4993,Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R Z5778 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6596,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,Z4306,Z7421,Z609⟩,⟨Z1461,(R Z5304 u120 120),Z1461,Z1461⟩,⟨(R u108 Z2271 108),Z5968,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6762,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z798,Z4518,Z798,Z798⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5475,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6138,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3506,Z6872,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3782,Z7056,(R Z189 u76 76)⟩,⟨(R Z1072 u117 117),(R Z4801 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5639 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2735,Z6396,Z2735,Z2735⟩⟩,⟨⟨Z440,(R (R Z4046 u76 76) u127 127),Z7199,Z440⟩,⟨(R u121 Z1279 121),(R Z5050 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,(R Z5808 u120 120),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6682,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z651 u79 79),Z4364,Z7510,(R Z651 u79 79)⟩,⟨(R u126 Z1533 126),Z5340,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2310,Z6008,Z2310,Z2310⟩,⟨Z3352,Z6788,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),Z4582,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5499 u117 117),Z1750,Z1750⟩,⟨(R u121 Z2547 121),Z6184,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,Z6895,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z6921,(R u65 Z22 65)⟩,⟨Z910,Z4654,Z910,Z910⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z5531 u127 127),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2610,Z6252,Z2610,Z2610⟩⟩,⟨⟨Z296,Z3840,Z7090,Z296⟩,⟨Z1119,(R (R Z4891 u76 76) u120 120),Z1119,Z1119⟩,⟨Z1961,(R Z5695 u120 120),Z1961,Z1961⟩,⟨(R Z2850 u23 23),Z6464,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z493,Z4200,Z7243,Z493⟩,⟨(R Z1363 u28 28),Z5230,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6726,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z695,Z4430,Z7634,Z695⟩,⟨(R Z1579 u23 23),Z5403,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u126 Z2394 126),Z6056,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,Z6816,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,Z6976,(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),(R Z4706 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z1855 108),(R Z5568 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2646,Z6308,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z362 71),(R Z3982 u76 76),Z7126,(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z4949 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),(R Z5748 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2898 64),Z6522,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z548,Z4260,Z7298,Z548⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5265 u120 120),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u35 Z2200 35),(R Z5868 u127 127),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u64 Z3221 64),Z6747,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4476,Z7842,(R u7 Z725 7)⟩,⟨Z1634,Z5431,Z1634,Z1634⟩,⟨Z2429,Z6110,Z2429,Z2429⟩,⟨Z3470,Z6848,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7041,(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4748 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1882,Z5606,Z1882,Z1882⟩,⟨Z2677,Z6360,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z401 1),(R Z4016 u76 76),Z7176,(R u1 Z401 1)⟩,⟨(R u84 Z1225 84),(R Z5009 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,(R (R Z5785 u117 117) u127 127),Z2042,Z2042⟩,⟨(R u121 Z2956 121),Z6612,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z620 u5 5),Z4318,Z7462,(R Z620 u5 5)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5308 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2279 108),Z5976,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3320,Z6770,Z3320,Z3320⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4532,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6158,Z2489,Z2489⟩,⟨Z3524,Z6877,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3795,Z7063,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z4835 u76 76) u120 120),Z1076,Z1076⟩,⟨Z1924,(R Z5644 u120 120),Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),Z6408,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z454,Z4060,Z7204,Z454⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5054 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R (R Z5815 u120 120) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3021 57),Z6702,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,Z4376,Z7521,Z657⟩,⟨(R u126 Z1541 126),Z5355,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6020,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,Z6793,Z3359,Z3359⟩⟩,⟨⟨Z864,Z4594,Z864,Z864⟩,⟨Z1756,(R Z5504 u117 117),Z1756,Z1756⟩,⟨Z2563,Z6192,Z2563,Z2563⟩,⟨Z3578,Z6900,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,Z6940,(R u65 Z26 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z4666,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1818,(R Z5539 u120 120),Z1818,Z1818⟩,⟨(R u35 Z2619 35),Z6274,(R u35 Z2619 35),(R u35 Z2619 35)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),Z3859,Z7095,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23)⟩,⟨Z1125,(R (R Z4895 u76 76) u120 120),Z1125,Z1125⟩,⟨Z1966,Z5700,Z1966,Z1966⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6484,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z500,Z4218,Z7267,Z500⟩,⟨(R u92 Z1369 92),Z5235,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2145,(R Z5854 u120 120),Z2145,Z2145⟩,⟨(R u126 Z3197 126),Z6732,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z702,Z4442,Z7642,Z702⟩,⟨Z1590,(R Z5409 u120 120),Z1590,Z1590⟩,⟨Z2407,Z6068,Z2407,Z2407⟩,⟨Z3433,Z6821,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z6987,(R u1 Z42 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4716 u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u108 Z1859 108),(R Z5578 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2661,Z6328,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z366 71),(R Z3990 u76 76),Z7143,(R u71 Z366 71)⟩,⟨Z1197,Z4967,Z1197,Z1197⟩,⟨(R u7 Z1993 7),(R Z5752 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6530,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4274,Z7332,(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5283,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u35 Z2209 35),(R (R Z5872 u120 120) u127 127),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6751,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z771,Z4486,Z771,Z771⟩,⟨Z1640,(R Z5440 u120 120),Z1640,Z1640⟩,⟨(R (R Z2450 u79 79) u127 127),Z6118,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3489,Z6855,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,Z7047,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z4773 u76 76),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R Z1893 u5 5),(R Z5622 u120 120),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2689 u20 20),Z6372,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4024 u76 76),Z7185,(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5020 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2054 u8 8),Z5791,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2960 121),Z6628,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z631,Z4340,Z7467,Z631⟩,⟨Z1485,(R Z5312 u127 127),Z1485,Z1485⟩,⟨(R u108 Z2289 108),Z5984,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3326,Z6776,Z3326,Z3326⟩⟩,⟨⟨Z811,Z4546,Z811,Z811⟩,⟨Z1712,(R Z5487 u127 127),Z1712,Z1712⟩,⟨(R Z2504 u128 128),Z6168,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3547,Z6885,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3805,Z7068,(R (R Z268 u5 5) u8 8)⟩,⟨Z1088,(R (R Z4848 u76 76) u127 127),Z1088,Z1088⟩,⟨Z1937,(R (R Z5649 u117 117) u127 127),Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z6420,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z462,Z4072,Z7214,Z462⟩,⟨(R u92 Z1315 92),Z5198,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u57 Z2086 57),(R Z5828 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6712,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4392,Z7558,(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5371,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2344,Z6028,Z2344,Z2344⟩,⟨Z3378,Z6798,Z3378,Z3378⟩⟩,⟨⟨(R Z885 u20 20),(R Z4610 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1760,(R Z5508 u127 127),Z1760,Z1760⟩,⟨(R Z2584 u58 58),Z6210,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3593,Z6904,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,Z6914,(R u1 Z15 1)⟩,⟨Z899,Z4624,Z899,Z899⟩,⟨(R u35 Z1767 35),(R Z5517 u117 117),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2592,Z6226,Z2592,Z2592⟩⟩,⟨⟨Z287,Z3824,Z7074,Z287⟩,⟨Z1105,(R (R Z4865 u76 76) u120 120),Z1105,Z1105⟩,⟨Z1951,Z5661,Z1951,Z1951⟩,⟨Z2830,Z6442,Z2830,Z2830⟩⟩,⟨⟨Z485,Z4102,Z7225,Z485⟩,⟨Z1339,Z5214,Z1339,Z1339⟩,⟨(R u121 Z2112 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6717,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z683,(R Z4412 u120 120),Z7607,Z683⟩,⟨Z1560,Z5382,Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z6040,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,Z6806,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z6959,(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z4688,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u35 Z1825 35),(R Z5558 u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u35 Z2630 35),Z6292,(R u35 Z2630 35),(R u35 Z2630 35)⟩⟩,⟨⟨(R u71 Z325 71),Z3866,Z7106,(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1973,(R Z5707 u127 127),Z1973,Z1973⟩,⟨Z2885,Z6498,Z2885,Z2885⟩⟩,⟨⟨(R Z519 u3 3),Z4230,Z7284,(R Z519 u3 3)⟩,⟨(R u92 Z1376 92),(R Z5255 u120 120),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5861 u120 120) u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6737,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4460 u120 120),Z7707,(R u7 Z713 7)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5416 u120 120) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2415,Z6092,Z2415,Z2415⟩,⟨Z3445,Z6828,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7029,(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z4726 u120 120) u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u108 Z1864 108),(R Z5584 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2666,Z6344,Z2666,Z2666⟩⟩,⟨⟨Z386,(R Z4000 u76 76),Z7160,Z386⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z4983,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u71 Z2012 71),Z5774,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6584,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z603,Z4286,Z7406,Z603⟩,⟨Z1447,(R Z5299 u117 117),Z1447,Z1447⟩,⟨(R u108 Z2222 108),Z5962,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6758,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z782 u8 8),Z4508,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1659,Z5462,Z1659,Z1659⟩,⟨(R u64 Z2462 64),Z6128,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3501,Z6862,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3776,Z7053,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1054,(R (R Z4796 u76 76) u120 120),Z1054,Z1054⟩,⟨Z1908,(R Z5631 u127 127),Z1908,Z1908⟩,⟨(R u84 Z2708 84),Z6390,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4038 u76 76) u120 120),Z7194,(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R Z5046 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,Z5802,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6668,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4356 u117 117),Z7496,(R Z647 u79 79)⟩,⟨Z1498,(R Z5336 u117 117),Z1498,Z1498⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5998,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3337,Z6784,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z827 1),Z4566,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1735,(R Z5496 u120 120),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6178,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,Z6890,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z6918,(R u65 Z19 65)⟩,⟨(R u84 Z905 84),Z4644,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u35 Z1773 35),(R Z5528 u117 117),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2605,Z6240,Z2605,Z2605⟩⟩,⟨⟨Z293,Z3835,Z7080,Z293⟩,⟨Z1112,(R Z4881 u76 76),Z1112,Z1112⟩,⟨Z1956,(R Z5686 u127 127),Z1956,Z1956⟩,⟨Z2839,Z6450,Z2839,Z2839⟩⟩,⟨⟨(R Z490 u76 76),(R Z4120 u127 127),Z7237,(R Z490 u76 76)⟩,⟨Z1358,Z5222,Z1358,Z1358⟩,⟨(R u121 Z2121 121),Z5838,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3069 u127 127),Z6722,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z690,(R Z4420 u127 127),Z7624,Z690⟩,⟨Z1569,Z5395,Z1569,Z1569⟩,⟨(R u126 Z2390 126),Z6050,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,Z6812,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z6970,Z35⟩,⟨(R u84 Z997 84),(R Z4700 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1834,(R Z5562 u117 117),Z1834,Z1834⟩,⟨Z2640,Z6300,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z332 71),Z3881,Z7119,(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z4927,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨(R u64 Z2895 64),Z6512,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4248,Z7293,(R Z543 u76 76)⟩,⟨Z1387,Z5259,Z1387,Z1387⟩,⟨(R u108 Z2177 108),(R (R Z5865 u117 117) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6743,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4470,Z7810,(R u7 Z720 7)⟩,⟨(R u64 Z1616 64),Z5423,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2426,Z6102,Z2426,Z2426⟩,⟨Z3454,Z6836,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7038,(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4734 u76 76),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1874,(R Z5595 u120 120),Z1874,Z1874⟩,⟨Z2671,Z6354,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z395 1),(R Z4010 u76 76),Z7170,(R u1 Z395 1)⟩,⟨(R u84 Z1213 84),Z4994,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2023 71),(R Z5780 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z6600,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z612,Z4308,Z7422,Z612⟩,⟨(R (R Z1469 u30 30) u61 61),Z5305,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2273 108),Z5970,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3317,Z6763,Z3317,Z3317⟩⟩,⟨⟨Z799,Z4526,Z799,Z799⟩,⟨(R u35 (R u1 Z1674 1) 35),Z5479,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u108 Z2481 108),Z6148,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3517,Z6873,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3783,Z7057,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u117 117),(R Z4805 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1921 u117 117),(R Z5640 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2738,Z6398,Z2738,Z2738⟩⟩,⟨⟨Z443,(R (R Z4048 u76 76) u127 127),Z7200,Z443⟩,⟨(R u121 Z1280 121),(R (R Z5051 u117 117) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u120 120),(R Z5810 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3018,Z6684,Z3018,Z3018⟩⟩,⟨⟨Z652,(R Z4366 u127 127),Z7511,Z652⟩,⟨(R u126 Z1535 126),(R Z5348 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6010,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,Z6790,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z854 65),Z4584,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1752,(R Z5500 u120 120),Z1752,Z1752⟩,⟨(R u121 Z2548 121),Z6186,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z6896,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z6923,(R u65 Z23 65)⟩,⟨Z915,(R Z4660 u117 117),Z915,Z915⟩,⟨(R u35 (R Z1789 u3 3) 35),Z5534,(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨Z2611,Z6260,Z2611,Z2611⟩⟩,⟨⟨Z297,Z3841,Z7092,Z297⟩,⟨Z1121,(R Z4892 u76 76),Z1121,Z1121⟩,⟨Z1962,Z5696,Z1962,Z1962⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6472,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z496,Z4204,Z7246,Z496⟩,⟨(R Z1364 u28 28),(R Z5231 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5850 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6728,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z699,Z4432,Z7637,Z699⟩,⟨Z1580,(R Z5405 u120 120),Z1580,Z1580⟩,⟨Z2401,Z6058,Z2401,Z2401⟩,⟨Z3425,Z6817,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,Z6980,(R u1 Z39 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4708 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1856,(R Z5571 u127 127),Z1856,Z1856⟩,⟨Z2652,Z6316,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),(R Z3984 u76 76),Z7127,(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z4950,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2901 u54 54),Z6524,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z551,Z4264,Z7308,Z551⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5266,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u35 Z2204 35),(R (R Z5869 u117 117) u120 120),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3231,Z6748,Z3231,Z3231⟩⟩,⟨⟨Z758,Z4478,Z7846,Z758⟩,⟨Z1635,Z5432,Z1635,Z1635⟩,⟨Z2432,Z6112,Z2432,Z2432⟩,⟨Z3471,Z6850,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,Z7042,(R u65 Z71 65)⟩,⟨Z1028,(R Z4749 u76 76),Z1028,Z1028⟩,⟨Z1883,(R Z5614 u120 120),Z1883,Z1883⟩,⟨Z2678,Z6366,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z402 1),(R Z4018 u76 76),Z7179,(R u1 Z402 1)⟩,⟨(R Z1232 u120 120),Z5015,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2047,(R Z5786 u120 120),Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z6618,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z621 u5 5),Z4320,Z7463,(R Z621 u5 5)⟩,⟨Z1475,(R (R Z5309 u117 117) u127 127),Z1475,Z1475⟩,⟨(R u108 Z2280 108),Z5978,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3322,Z6771,Z3322,Z3322⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4534,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5484 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2491 108),Z6160,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3531,Z6881,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z247,Z3799,Z7065,Z247⟩,⟨Z1077,(R Z4836 u76 76),Z1077,Z1077⟩,⟨Z1925,(R Z5646 u127 127),Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),Z6414,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z456,Z4062,Z7207,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5055 u120 120) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2081 u120 120),(R Z5816 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3022 57),Z6704,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,Z4384,Z7541,Z663⟩,⟨(R u126 Z1542 126),(R Z5360 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2323,Z6022,Z2323,Z2323⟩,⟨Z3372,Z6794,Z3372,Z3372⟩⟩,⟨⟨Z869,Z4596,Z869,Z869⟩,⟨Z1757,(R (R Z5505 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2576,Z6200,Z2576,Z2576⟩,⟨Z3579,Z6901,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,Z6950,(R u65 Z27 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z4668,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u35 Z1819 35),Z5540,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2620,Z6276,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z318 71),Z3861,Z7096,(R u71 Z318 71)⟩,⟨Z1126,(R (R (R Z4898 u76 76) u117 117) u120 120),Z1126,Z1126⟩,⟨Z1968,(R Z5701 u127 127),Z1968,Z1968⟩,⟨(R (R Z2876 u120 120) u127 127),Z6486,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z503,Z4220,Z7269,Z503⟩,⟨(R u92 Z1370 92),Z5236,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5855,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6733,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z703,Z4450,Z7654,Z703⟩,⟨(R Z1600 u79 79),Z5410,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2408,Z6072,Z2408,Z2408⟩,⟨Z3434,Z6823,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z6990,(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z4718 u117 117) u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1860,(R Z5580 u127 127),Z1860,Z1860⟩,⟨(R Z2662 u99 99),Z6330,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3992 u76 76),Z7147,(R u71 Z367 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z4968,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z5759,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u57 Z2945 57),Z6532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4276,Z7334,(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1433 92),(R Z5284 u127 127),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R Z2212 u44 44),Z5954,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6752,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z774,Z4490,Z774,Z774⟩,⟨(R u92 Z1643 92),(R Z5442 u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6120,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3491,Z6857,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7048,Z141⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z4774 u76 76),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z1894 u5 5),(R Z5624 u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R Z2691 u20 20),Z6378,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4026 u76 76),Z7188,(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5027,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2055 u8 8),(R Z5793 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2961 121),Z6654,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,Z4342,Z7481,Z632⟩,⟨Z1487,Z5319,Z1487,Z1487⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5986,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3327,Z6779,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z814 1),Z4548,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R Z5490 u117 117),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6170,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z6886,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z3806,Z7069,(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4856 u76 76) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5650 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6428,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z465,Z4082,Z7216,Z465⟩,⟨(R u92 Z1317 92),(R Z5205 u120 120),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u57 Z2089 57),(R Z5829 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,Z4396,Z7567,Z679⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨Z2345,Z6030,Z2345,Z2345⟩,⟨Z3380,Z6800,Z3380,Z3380⟩⟩,⟨⟨(R Z887 u20 20),Z4614,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1761,Z5510,Z1761,Z1761⟩,⟨(R (R Z2585 u54 54) u58 58),Z6212,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3609,Z6905,Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42302 ok42302)
