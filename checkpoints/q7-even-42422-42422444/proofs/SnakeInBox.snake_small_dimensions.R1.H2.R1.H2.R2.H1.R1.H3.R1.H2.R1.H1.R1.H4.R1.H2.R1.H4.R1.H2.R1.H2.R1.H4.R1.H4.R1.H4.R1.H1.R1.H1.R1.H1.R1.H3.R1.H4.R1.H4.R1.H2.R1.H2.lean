import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s33623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 963886880033259604) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 1103500666028621846) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 828759099197227040) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1122437) (lf 100064618266664) (lf 1122437) (lf 1122437)) (node (lf 8633859947400709554314) (lf 126458870415456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432081) (lf 16443179102) (lf 14027432081) (lf 14027432081)) (node (lf 202317723713616) (lf 108863999950918) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805715081) (lf 981896874993221643) (lf 10805715081) (lf 10805715081)) (node (lf 135802505339063) (lf 9371972922318135263308) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549291054346977364) (lf 7969759126551875895304) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2089087)) (node (node (lf 12416458889) (lf 16643981352) (lf 12416458889) (lf 12416458889)) (node (lf 11953940561512599404548) (lf 9371999957110039068772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457315872) (lf 909828289194442764) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195173))) (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 1080990365949755494) (lf 55528088969251) (lf 55528088969251)) (node (lf 130306155323595) (lf 1103496268653133856) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177963) (lf 972878685588357156) (lf 16175177963) (lf 16175177963))) (node (node (lf 11611021453) (lf 112161729380363) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 139653681234026) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1103512763877933126) (lf 14430150867) (lf 14430150867)) (node (lf 1666396739890462770) (lf 8781560015069509140550) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 1144030862041055243) (lf 10403111059) (lf 10403111059)) (node (lf 12819194011) (lf 9371999948313946046548) (lf 12819194011) (lf 12819194011)) (node (lf 16711885013) (lf 1071957875511640072) (lf 16711885013) (lf 16711885013)) (lf 3252619)) (node (node (lf 14698111123) (lf 1080980466318344232) (lf 14698111123) (lf 14698111123)) (node (lf 56630687883331) (lf 1103489669972656136) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024035) (lf 7674638249566820237332) (lf 6913024035) (lf 6913024035)) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 123158993305676) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 1103475378334548006) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897071) (lf 7969930279830390702118) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647215) (lf 14630871130) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 8855401025763917086774) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 7969624018563054534664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523817079)) (node (node (lf 14295408773) (lf 1026943867054456839) (lf 14295408773) (lf 14295408773)) (node (lf 17114325151) (lf 9371981935014948159574) (lf 17114325151) (lf 17114325151)) (node (lf 120960977551514) (lf 6051198665889813790732) (lf 120960977551514) (lf 120960977551514)) (lf 3244301)) (node (node (lf 120956615032972) (lf 1117015860944044072) (lf 120956615032972) (lf 120956615032972)) (node (lf 14564253893) (lf 1103490769752735756) (lf 14564253893) (lf 14564253893)) (node (lf 15369543845) (lf 747680007824130070) (lf 15369543845) (lf 15369543845)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 119861129461846) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 1103512761998884906) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735727) (lf 7969930285327948841008) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842271574581133446) (lf 16643981323) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 8265096220299510841420) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 7674521149379438624776) (lf 119311441748167) (lf 119311441748167)) (lf 17114783927)) (node (node (lf 10805764245) (lf 117659287601192) (lf 10805764245) (lf 10805764245)) (node (lf 13624713411) (lf 9371981937213971415130) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001951) (lf 828744804203675660) (lf 53332690001951) (lf 53332690001951)) (lf 3211543)) (node (node (lf 10671579287) (lf 14631141466) (lf 10671579287) (lf 10671579287)) (node (lf 1712265) (lf 1103492969312894996) (lf 1712265) (lf 1712265)) (node (lf 16577781927) (lf 6272613645666841002010) (lf 16577781927) (lf 16577781927)) (lf 3260753)))) (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 1144030865128407124) (lf 6644097059) (lf 6644097059)) (node (lf 8634058123378647646346) (lf 1103472078994309146) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630361895557480490) (lf 101165807943712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 221195) (lf 117656804573224) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 139653010145376) (lf 130303739125901) (lf 130303739125901)) (node (lf 16175079633) (lf 1103496270666399806) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107185) (lf 111063023206474) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027071633) (lf 1080976068271767563) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 8634040113371674230868) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 7305703361494888349704) (lf 123709622509781) (lf 123709622509781)) (lf 1720444884563509310)) (node (node (lf 828750302433935496) (lf 954875276826345512) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 117111747289283) (lf 9372063008604333998182) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709622460577) (lf 7453340366678639755276) (lf 123709622460577) (lf 123709622460577)) (lf 3227943))) (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 1315106069256880132) (lf 117659958689846) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 112713566560397) (lf 1103473179177041956) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 7305703377987562766374) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758472325) (lf 12214919222) (lf 13758472325) (lf 13758472325)) (node (lf 4228243495) (lf 7822338321638029361206) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 134704133816400) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 1071965570348073030) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 12752076954) (lf 8486484176279750525014) (lf 12752076954) (lf 12752076954)) (node (lf 1843417) (lf 7969885227341442498568) (lf 1843417) (lf 1843417)) (lf 3350935)) (node (node (lf 10805797013) (lf 1026938369496236072) (lf 10805797013) (lf 10805797013)) (node (lf 12027736550504384708614) (lf 1103500665089097736) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772475619) (lf 891794096388620308) (lf 15772475619) (lf 15772475619)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 131955086458956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 1103489671985922086) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833839) (lf 855785096081817648) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 15301640203) (lf 1302673) (lf 1302673)) (node (lf 62125695688745) (lf 8855419040162426601526) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834291348) (lf 6124985639985762959368) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8523800679)) (node (node (lf 10256632915856606773254) (lf 1117015862219309152) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516145) (lf 9150666042126304673878) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 828743704692031500) (lf 14832853205) (lf 14832853205)) (lf 3162383)) (node (node (lf 2214846487) (lf 1117018059967332392) (lf 2214846487) (lf 2214846487)) (node (lf 1712327) (lf 134699570413580) (lf 1712327) (lf 1712327)) (node (lf 56631493189671) (lf 7674638250666331865110) (lf 56631493189671) (lf 56631493189671)) (lf 3293511))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 1103490772168654896) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773485263) (lf 972881985465417790) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473613) (lf 918834384642424839) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 8855392030659290234956) (lf 1499315) (lf 1499315)) (node (lf 135804116066455) (lf 6051252706886319079432) (lf 135804116066455) (lf 135804116066455)) (lf 2039929)) (node (node (lf 10805764233) (lf 136350985551912) (lf 10805764233) (lf 10805764233)) (node (lf 14161600707) (lf 8486529217773582450784) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418591) (lf 7453178237092054122508) (lf 69825364418591) (lf 69825364418591)) (lf 3326231)) (node (node (lf 6509830175) (lf 15704883306) (lf 6509830175) (lf 6509830175)) (node (lf 58829979623499) (lf 1103512760522489876) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175128805) (lf 7674611231267590848538) (lf 16175128805) (lf 16175128805)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1026940573351444570) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1103500666297057306) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 828753601907441700) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269899) (lf 128652189450280) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 136354743648356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8855446076609906966672) (lf 1103492972534120516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177937) (lf 118759604600920) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 8412724220483030745172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 792708307516522504) (lf 15101272279) (lf 15101272279)) (lf 140204243271870)) (node (node (lf 972878685320429704) (lf 1035940071326973992) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15369674949) (lf 1103466580228128776) (lf 15369674949) (lf 15369674949)) (node (lf 123709555343520) (lf 6493929535256949604372) (lf 123709555343520) (lf 123709555343520)) (lf 3408169))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 126456051843126) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898132676) (lf 1103486373316771876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 891813892429758502) (lf 15906676909) (lf 15906676909))) (node (node (lf 139275) (lf 14227767303) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 8486421108292781178934) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 5460866824533992112136) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 1243039678052057092) (lf 1144031962157006934) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228309039) (lf 8412724221582542372950) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 7969903241739952013320) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 14832328853) (lf 1008926169741606952) (lf 14832328853) (lf 14832328853)) (node (lf 14430036163) (lf 1103464381473275916) (lf 14430036163) (lf 14430036163)) (node (lf 8634112179769926238370) (lf 972858889681436692) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 119860995244116) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 1103500667102363686) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 936849889374634032) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433739) (lf 15704342535) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795094032) (lf 8855464076158700388406) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775720983) (lf 7674512142180183867400) (lf 52232775720983) (lf 52232775720983)) (lf 7986798647)) (node (node (lf 12282159251) (lf 1144039658134208523) (lf 12282159251) (lf 12282159251)) (node (lf 175926021586976) (lf 8486511200076538052698) (lf 175926021586976) (lf 175926021586976)) (node (lf 15101305037) (lf 7453151215494289850380) (lf 15101305037) (lf 15101305037)) (lf 3293455)) (node (node (lf 4228112411) (lf 1080992560946429992) (lf 4228112411) (lf 4228112411)) (node (lf 1630345) (lf 1103472078591655956) (lf 1630345) (lf 1630345)) (node (lf 13208400242012121219142) (lf 936849887629803542) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342667))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 123159932829786) (lf 11745468587) (lf 11745468587)) (node (lf 14027448525) (lf 134701986332720) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017742) (lf 909834889216999492) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5435957257) (lf 981884783385329718) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 8412679180088710447180) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 828752500516749320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25233924184)) (node (node (lf 14563860617) (lf 14227767336) (lf 14563860617) (lf 14563860617)) (node (lf 8338874188302428700867) (lf 9371981940512506298464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424395685918) (lf 828753600296828940) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277083)) (node (node (lf 15100813471) (lf 918834391085056054) (lf 15100813471) (lf 15100813471)) (node (lf 120410416455883) (lf 1103475377260806166) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974503) (lf 891813891624452122) (lf 1974503) (lf 1974503)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1035951071141085280) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 1103478676466827296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690218) (lf 7305703376888051138596) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1206973497100812292) (lf 1409159) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 1103512763743715396) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 972881979425620030) (lf 974947) (lf 974947))) (node (node (lf 3422773267) (lf 1117009264881107028) (lf 3422773267) (lf 3422773267)) (node (lf 16711622839) (lf 8634103163766457532500) (lf 16711622839) (lf 16711622839)) (node (lf 1777879) (lf 891813890416492552) (lf 1777879) (lf 1777879)) (lf 3162371)) (node (node (lf 10404368998033136959498) (lf 1008922871206674472) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747289221) (lf 1103475376321282056) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 7674584206371291693076) (lf 7181475939) (lf 7181475939)) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 1103496268921569316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929895) (lf 101166210596902) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385035) (lf 14362402902) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 9371900852629469298742) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 7231754255613330292744) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2040053)) (node (node (lf 14295408787) (lf 1053962166686400523) (lf 14295408787) (lf 14295408787)) (node (lf 12819292335) (lf 9371954913417183887446) (lf 12819292335) (lf 12819292335)) (node (lf 1558295504352788506) (lf 1071931485487611912) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293449)) (node (node (lf 14832279693) (lf 1117012562409111592) (lf 14832279693) (lf 14832279693)) (node (lf 118211393151171) (lf 1103475376589717516) (lf 118211393151171) (lf 118211393151171)) (node (lf 195719848542244) (lf 6493992586751244533782) (lf 195719848542244) (lf 195719848542244)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 128657088397396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 134702523826218) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 7969876242132420296752) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695879) (lf 16107044875) (lf 1695879) (lf 1695879)) (node (lf 131953275027628) (lf 9372026953419035902006) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232641372183) (lf 6272568599774962565128) (lf 52232641372183) (lf 52232641372183)) (lf 16712130775)) (node (node (lf 14429905047) (lf 1144046255808168048) (lf 14429905047) (lf 14429905047)) (node (lf 5033746499) (lf 8855464095949909688410) (lf 5033746499) (lf 5033746499)) (node (lf 1810637) (lf 8781316788803793485836) (lf 1810637) (lf 1810637)) (lf 3227925)) (node (node (lf 6375858207) (lf 12215222326) (lf 6375858207) (lf 6375858207)) (node (lf 1777861) (lf 134702523645972) (lf 1777861) (lf 1777861)) (node (lf 15504007335) (lf 882787996645490710) (lf 15504007335) (lf 15504007335)) (lf 3490125))) (node (node (node (lf 1188959098322862084) (lf 9060024331) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15772000427) (lf 131956025983066) (lf 15772000427) (lf 15772000427)) (node (lf 16174948559) (lf 134703463465030) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762097385646) (lf 1071964475802632260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731940489) (lf 1080963975187660854) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 8412724216084984234060) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 7305658325498614562824) (lf 53332287348821) (lf 53332287348821)) (lf 2007277)) (node (node (lf 14563942549) (lf 15301640232) (lf 14563942549) (lf 14563942549)) (node (lf 55531042021443) (lf 8634112179761805312100) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 828759097855049740) (lf 53332690018337) (lf 53332690018337)) (lf 3211553)) (node (node (lf 15100813457) (lf 981896880496263244) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 1103489670912180246) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040037) (lf 6493992592248802672672) (lf 2040037) (lf 2040037)) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 3422855203) (lf 981901278542774356) (lf 3422855203) (lf 3422855203)) (node (lf 8043708269824413548682) (lf 134700241502230) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098570) (lf 7305703374689027883040) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187977) (lf 100059182333963) (lf 1187977) (lf 1187977)) (node (lf 97318390292645) (lf 128657893703776) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 134706147819630) (lf 132506252353741) (lf 132506252353741)) (node (lf 202317723713584) (lf 1071965575314260038) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456905) (lf 1008918473160097803) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 8634112166567665778764) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486510676) (lf 765686709752250376) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 69826438225983)) (node (node (lf 14563942537) (lf 17046683688) (lf 14563942537) (lf 14563942537)) (node (lf 13758931139) (lf 9150666049822886068324) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401054597152) (lf 936849886958714892) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309861))) (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 55528088969221) (lf 1117021361992040554) (lf 55528088969221) (lf 55528088969221)) (node (lf 114912724082829) (lf 1103500666699710496) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726117) (lf 972867685774458916) (lf 15906726117) (lf 15906726117))) (node (node (lf 13758505101) (lf 116559775957003) (lf 13758505101) (lf 13758505101)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1103496271471706186) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 7969930297422576746566) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 981902375571374166) (lf 12013723795) (lf 12013723795)) (node (lf 12013887643) (lf 9150666041026793046100) (lf 12013887643) (lf 12013887643)) (node (lf 1777877) (lf 7453367386077380771848) (lf 1777877) (lf 1777877)) (lf 3260675)) (node (node (lf 1794203) (lf 1117009263874179112) (lf 1794203) (lf 1794203)) (node (lf 56630687948871) (lf 1103490769484300296) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772459235) (lf 7969786154746709934100) (lf 15772459235) (lf 15772459235)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 125358016593996) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 1103478676869480486) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574799) (lf 972868785286086694) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 9150548930943806783542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 630578720930889736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121147495)) (node (node (lf 1237015) (lf 1053965465221333003) (lf 1237015) (lf 1237015)) (node (lf 140200551833775) (lf 8855491115348650704982) (lf 140200551833775) (lf 140200551833775)) (node (lf 990912328639266970) (lf 6124985642184786214924) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260685)) (node (node (lf 120957017686156) (lf 1035953265466703912) (lf 120957017686156) (lf 120957017686156)) (node (lf 1630405) (lf 1103492968776024076) (lf 1630405) (lf 1630405)) (node (lf 9003074083391570215076) (lf 828759098526138390) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 123159664394326) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192783) (lf 134702523875376) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485287) (lf 972874282844225584) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187857) (lf 16644137080) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 8412670172889455689804) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415303) (lf 7969669054559328321544) (lf 135804250415303) (lf 135804250415303)) (lf 16577781975)) (node (node (lf 10134659209) (lf 119858310889512) (lf 10134659209) (lf 10134659209)) (node (lf 14161584323) (lf 9150666044325327929434) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701855) (lf 6272586616372495335436) (lf 69825498701855) (lf 69825498701855)) (lf 3227927)) (node (node (lf 12819095707) (lf 15033794656) (lf 12819095707) (lf 12819095707)) (node (lf 1777801) (lf 1103496267847827476) (lf 1777801) (lf 1777801)) (node (lf 15503777959) (lf 7453205266386399789082) (lf 15503777959) (lf 15503777959)) (lf 3342673)))) (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 981902378054402134) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478159274122) (lf 1103473178505953306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 972865486751203360) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 352267) (lf 123154362794024) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 1103500668712976446) (lf 15101206673) (lf 15101206673)) (node (lf 16175194321) (lf 972891881070067792) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027202705) (lf 1144026463994478603) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 8855401042256591503444) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 7453277314084833198088) (lf 14564384981) (lf 14564384981)) (lf 1720444884026638398)) (node (node (lf 972865490509791368) (lf 981896874993221672) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14295867589) (lf 1103458883646619656) (lf 14295867589) (lf 14295867589)) (node (lf 123709823844560) (lf 909804096851623948) (lf 123709823844560) (lf 123709823844560)) (lf 3260711))) (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 119858981978166) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871693) (lf 1103475378200330276) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 7969786164642314584102) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835717) (lf 12214951990) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 7896125297933001785398) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 1103512764549021776) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 936859779476357194) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1053959967663112203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11946770586) (lf 8855419057754612645974) (lf 11946770586) (lf 11946770586)) (node (lf 16711950553) (lf 891787499318853640) (lf 16711950553) (lf 16711950553)) (lf 3482023)) (node (node (lf 10805797005) (lf 1053959967663112232) (lf 10805797005) (lf 10805797005)) (node (lf 12027736550504854511622) (lf 134699301978120) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 7674755343157132083220) (lf 15504007363) (lf 15504007363)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 136353133035596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 1103490771497566246) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 882806693846089776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 15301959780) (lf 1433745) (lf 1433745)) (node (lf 7583703087) (lf 9150566945342316298294) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 6272559592575707807752) (lf 1761367) (lf 1761367)) (lf 8523800663)) (node (node (lf 10256777031044682629126) (lf 1144037459715145824) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516129) (lf 9372026971011221946454) (lf 516129) (lf 516129)) (node (lf 14832853197) (lf 7010429357724455305228) (lf 14832853197) (lf 14832853197)) (lf 3211535)) (node (node (lf 4228128799) (lf 1144039658134208552) (lf 4228128799) (lf 4228128799)) (node (lf 14027382921) (lf 1103512759985618956) (lf 14027382921) (lf 14027382921)) (node (lf 65428391780423) (lf 7969786155846221561878) (lf 65428391780423) (lf 65428391780423)) (lf 3342663))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 1342097980609806346) (lf 131955757547606) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12396716465226540220432) (lf 1103492971191943216) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773485231) (lf 104465953439806) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957261) (lf 918834384642424843) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 9150539935839179931724) (lf 12282388643) (lf 12282388643)) (node (lf 1108004270019068102) (lf 6125039683181291503624) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 206716307161176)) (node (node (lf 12416458903) (lf 139649520484392) (lf 12416458903) (lf 12416458903)) (node (lf 15235342531) (lf 8634103170363527299168) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424664186958) (lf 7674539165976971395084) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162395)) (node (node (lf 6509830161) (lf 16107536496) (lf 6509830161) (lf 6509830161)) (node (lf 99739700883462732043010058) (lf 1103469879702585366) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16711999717) (lf 765696605356900378) (lf 16711999717) (lf 16711999717)) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1053962171115716698) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1103472079396962336) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 7305658340891777351716) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1400971) (lf 131950455947304) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 139653278580836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1103496271069052996) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 1071975470918910040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 1008922871206674443) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 8855446078252865290324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 8781442887394336833544) (lf 136904298930391) (lf 136904298930391)) (lf 17114775742)) (node (node (lf 972878685320413320) (lf 1053954470104891432) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14295801989) (lf 1103469878763061256) (lf 14295801989) (lf 14295801989)) (node (lf 1013430876934635680) (lf 7674521155976508391444) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457321))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 128655075131446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8117504253868195217548) (lf 1103489671851704356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 909828290939273254) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 7896161326730020814902) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 5534653800828964536328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859763)) (node (node (lf 151738241949700) (lf 1144031961552699403) (lf 151738241949700) (lf 151738241949700)) (node (lf 8523341879) (lf 8486511197877514797142) (lf 8523341879) (lf 8523341879)) (node (lf 1558297154224275530) (lf 7969930263337716285448) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211529)) (node (node (lf 14832328845) (lf 1026940568519524392) (lf 14832328845) (lf 14832328845)) (node (lf 15503777987) (lf 1103469879031496716) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 828747003898052630) (lf 1876069) (lf 1876069)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 123159530176596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 134701315244070) (lf 14027448519) (lf 14027448519)) (node (lf 110621361574202983892762670) (lf 972878686393663536) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695883) (lf 15704342539) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 8855473083357955145782) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426915254343) (lf 666607517949919240) (lf 65426915254343) (lf 65426915254343)) (lf 7986667575)) (node (node (lf 14429642899) (lf 1080990363466727526) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 8855446081551400173658) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 7674512144379207122956) (lf 1843421) (lf 1843421)) (lf 3326223)) (node (node (lf 6375596059) (lf 1144042956669141032) (lf 6375596059) (lf 6375596059)) (node (lf 14564335813) (lf 1103473178103300116) (lf 14564335813) (lf 14564335813)) (node (lf 13208400242012121219110) (lf 972878684648833046) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375437))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 125358956118106) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573325) (lf 1103512762401538096) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017710) (lf 936856486981271620) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288604689) (lf 981884783653765174) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 9150548943038434689100) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 7969732104954111623176) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16712130745)) (node (node (lf 14564139159) (lf 14362001448) (lf 14564139159) (lf 14564139159)) (node (lf 1613893) (lf 8855491120846208843872) (lf 1613893) (lf 1613893)) (node (lf 105785658223678075989245982) (lf 7674593209172499939340) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293467)) (node (node (lf 15100813471) (lf 981884785868357686) (lf 15100813471) (lf 15100813471)) (node (lf 129206509478091) (lf 1103478675795738646) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040039) (lf 936849887898239002) (lf 2040039) (lf 2040039)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 1080987067414872160) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 134702523744288) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458493610) (lf 7969786163542802956324) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9887797105876965343236) (lf 1409035) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719403) (lf 139653412798566) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1103496271203270726) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 972885277960503364) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 1117009265149542484) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 9371972926716181774420) (lf 16644513974) (lf 16644513974)) (node (lf 16711885015) (lf 936849886690279432) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 1302683) (lf 1026937269984591912) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 1103478674856214536) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 828753600833699860) (lf 6778806339) (lf 6778806339)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 116561923440716) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1103500666968145956) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 1071957877524906022) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385031) (lf 14362001419) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 8043744286519220420662) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 7305541231908302716936) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007269)) (node (node (lf 1220741) (lf 1080983764853276683) (lf 1220741) (lf 1220741)) (node (lf 12819292319) (lf 8634103164865969160278) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 5534689831825006821388) (lf 120410684874907) (lf 120410684874907)) (lf 3326217)) (node (node (lf 87971266199692) (lf 1026943867054456872) (lf 87971266199692) (lf 87971266199692)) (node (lf 127008023044291) (lf 1103478675124649996) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 738672808569372694) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 131955623329876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 1103496269324222506) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 7969885249331675054128) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433759) (lf 16107266160) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 9372062982216054931510) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65426780905495) (lf 6493929528659879837704) (lf 65426780905495) (lf 65426780905495)) (lf 16712130743)) (node (node (lf 100615985488019) (lf 1144046255204073483) (lf 100615985488019) (lf 100615985488019)) (node (lf 5570617411) (lf 9371972930014716657754) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034775) (lf 5682272791614206427148) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 10805829787) (lf 13691617356) (lf 10805829787) (lf 10805829787)) (node (lf 1613961) (lf 1103486372243030036) (lf 1613961) (lf 1613961)) (node (lf 16577847527) (lf 891795195900248086) (lf 16577847527) (lf 16577847527)) (lf 3178833))) (node (node (node (lf 9740061023700435124228) (lf 1105931) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452195) (lf 136354072559706) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353743) (lf 134703731900490) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372022478413690945710) (lf 909835988728627270) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805715085) (lf 1080963973643681803) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 8855446073854818779212) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 7969741112153366380552) (lf 66526426882133) (lf 66526426882133)) (lf 2007261)) (node (node (lf 12416360585) (lf 15435874344) (lf 12416360585) (lf 12416360585)) (node (lf 55531042086981) (lf 8855473108646722584676) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801)) (lf 3244321)) (node (node (lf 15100813457) (lf 1008918478260535372) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439491) (lf 1103490770423824406) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040049) (lf 6494001599448057430048) (lf 2040049) (lf 2040049)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 1008922876307046484) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 1103512760656707606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 7969786161343779700768) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1138699) (lf 112155286634503) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 131956428636256) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1103489673596534846) (lf 123709085556881) (lf 123709085556881)) (node (lf 202317723467824) (lf 936859785516154954) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940553) (lf 1026932871938015243) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 9372062994310682837068) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297302) (lf 8781415865796572561416) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 1720444884563640414)) (node (node (lf 14564139169) (lf 963870381587218472) (lf 14564139169) (lf 14564139169)) (node (lf 14295802051) (lf 9372026978707803340900) (lf 14295802051) (lf 14295802051)) (node (lf 123709890961569) (lf 972878683977744396) (lf 123709890961569) (lf 123709890961569)) (lf 3162407))) (node (node (node (lf 1138823) (lf 3539301) (lf 1138823) (lf 1138823)) (node (lf 1315073083908046852) (lf 112162400469046) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 121509793849541) (lf 134700912590880) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 828755801064947750) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 119858310889483) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 139654083887216) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1103512764146368586) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 936857580453101638) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 1008923973335646294) (lf 14161207443) (lf 14161207443)) (node (lf 12752142506) (lf 9372062998708729348180) (lf 12752142506) (lf 12752142506)) (node (lf 16711885013) (lf 7674728314962298044424) (lf 16711885013) (lf 16711885013)) (lf 3285391)) (node (node (lf 14698143899) (lf 1144030862041055272) (lf 14698143899) (lf 14698143899)) (node (lf 12027664488512300269574) (lf 1103492968507588616) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789635) (lf 936849887495585812) (lf 15369789635) (lf 15369789635)) (lf 3326257))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 126457528238156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574767) (lf 936849888971980842) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187979) (lf 15033171979) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 9371909859828724056118) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 8781280757807751200776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147479)) (node (node (lf 47832446984211) (lf 1080987063388209163) (lf 47832446984211) (lf 47832446984211)) (node (lf 140200551833759) (lf 9150639020528540401750) (lf 140200551833759) (lf 140200551833759)) (node (lf 120410617757850) (lf 6272559594774731063308) (lf 120410617757850) (lf 120410617757850)) (lf 3293453)) (node (node (lf 1302559) (lf 1053967664244621352) (lf 1302559) (lf 1302559)) (node (lf 13356277897) (lf 1103496267310956556) (lf 13356277897) (lf 13356277897)) (node (lf 1892455) (lf 7231916392896497319958) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 1333091880732508196) (lf 125358687682646) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 62128917192781) (lf 1103486374122078256) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994831) (lf 891817192172601406) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1140957193) (lf 17046757502) (lf 1140957193) (lf 1140957193)) (node (lf 3691405331) (lf 8486457149184428113996) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 675614717204676616) (lf 119311441649815) (lf 119311441649815)) (lf 16577781943)) (node (node (lf 12416376981) (lf 123156845821992) (lf 12416376981) (lf 12416376981)) (node (lf 15235326147) (lf 9372026973210245202010) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451415) (lf 7231817308207136849932) (lf 69825364451415) (lf 69825364451415)) (lf 3277079)) (node (node (lf 12819095703) (lf 15302230116) (lf 12819095703) (lf 12819095703)) (node (lf 972891882010476680) (lf 1103500665894404116) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143297191) (lf 828753601236353050) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 1008923975818674262) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1103475377529241626) (lf 1679437) (lf 1679437)) (node (lf 131407546245347) (lf 8781623044573571514400) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 614411) (lf 126452897726504) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 128658162139236) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948497) (lf 134702925856830) (lf 16174948497) (lf 16174948497)) (node (lf 16175194289) (lf 114361558089808) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674638256168252833928) (lf 963886877550231636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 9150548947436481200212) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 7674638242969750470664) (lf 136903762043093) (lf 136903762043093)) (lf 140204310388927)) (node (node (lf 972878685320429716) (lf 1008918473160097832) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15369609413) (lf 1103463281693196296) (lf 15369609413) (lf 15369609413)) (node (lf 123709823844512) (lf 8781559983183671934988) (lf 123709823844512) (lf 123709823844512)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 123157516910646) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 1103478676735262756) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 855785095410728998) (lf 16175177901) (lf 16175177901))) (node (node (lf 13758734477) (lf 13690830855) (lf 13758734477) (lf 13758734477)) (node (lf 7449600047) (lf 8043699250522946633782) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 134704670687320) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 972891875030270032) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 104465551409306) (lf 9150566962934502342742) (lf 104465551409306) (lf 104465551409306)) (node (lf 2040025) (lf 8781541966586139164680) (lf 2040025) (lf 2040025)) (lf 3514795)) (node (node (lf 14832378011) (lf 1117010363385823272) (lf 14832378011) (lf 14832378011)) (node (lf 98531217821735768159698950) (lf 1103512759717183496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 7969930269934786052116) (lf 15772442819) (lf 15772442819)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 139651667968076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 1103492970520854566) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 891813893100847152) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (node (lf 7583703081) (lf 8486511180285328752694) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587207) (lf 6493920521460625080328) (lf 48934106587207) (lf 48934106587207)) (lf 8523800631)) (node (node (lf 10256777044239291965446) (lf 1144037459110920203) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228259873) (lf 9372062999808240975958) (lf 4228259873) (lf 4228259873)) (node (lf 1810651) (lf 7231790286609372577804) (lf 1810651) (lf 1810651)) (lf 3244303)) (node (node (lf 6375612447) (lf 1053968763756265512) (lf 6375612447) (lf 6375612447)) (node (lf 1777863) (lf 1103464382010146836) (lf 1777863) (lf 1777863)) (node (lf 61029808136231) (lf 792716004097916950) (lf 61029808136231) (lf 61029808136231)) (lf 3195211))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (node (lf 10994736874783047434250) (lf 136353804124246) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901350691461298487312) (lf 1103496269726875696) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773452495) (lf 1071961177267748926) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731785) (lf 954863182198259723) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 9371900864724097204300) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 6493974564656153624584) (lf 972895731106496662) (lf 972895731106496662)) (lf 25233924214)) (node (node (lf 14563942551) (lf 12214255656) (lf 14563942551) (lf 14563942551)) (node (lf 14161633475) (lf 9371972933313251541088) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 693631314737446924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)) (node (node (lf 1297089471455674384) (lf 16644407416) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 99740291179273090748661770) (lf 1103472078725873686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892581) (lf 7453277323980437848090) (lf 1892581) (lf 1892581)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 1080983768879988826) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 1103473178908606496) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 7969741127546529169444) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 139647037456424) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 128658296356966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1103500669115629636) (lf 5839167571) (lf 5839167571)) (node (lf 16174948529) (lf 130854232637534) (lf 16174948529) (lf 16174948529))) (node (node (lf 3422724115) (lf 1008922874092453972) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 9150593983432754987092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 855785093397463048) (lf 15101272279) (lf 15101272279)) (lf 17114710206)) (node (node (lf 1269787) (lf 1144026463994478632) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 1103472077786349576) (lf 15369543813) (lf 15369543813)) (node (lf 1859683) (lf 675621314274443284) (lf 1859683) (lf 1859683)) (lf 3522857))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 131953610063926) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 1103490771363348516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 936849888703545382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 385041) (lf 14227767307) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 8265096208204882935862) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (lf 1728691)) (node (node (lf 1220755) (lf 1008926169741606923) (lf 1220755) (lf 1220755)) (node (lf 8523341871) (lf 8855446079352376918102) (lf 8523341871) (lf 8523341871)) (node (lf 1558297154224275482) (lf 972852292611670024) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227913)) (node (node (lf 10805747853) (lf 1035947767908483112) (lf 10805747853) (lf 10805747853)) (node (lf 14430101703) (lf 1103472078054785036) (lf 14430101703) (lf 14430101703)) (node (lf 55531981545509) (lf 6493974572352735019030) (lf 55531981545509) (lf 55531981545509)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 125358553464916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 1103512761730449446) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090855) (lf 101166881685552) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302663) (lf 16107044871) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 9371981917422762115126) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 8781316786604770230280) (lf 48934106488855) (lf 48934106488855)) (lf 17114800375)) (node (node (lf 12282224791) (lf 1080992560946429963) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 9150593986731289870426) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 7969660049559096819724) (lf 14832804045) (lf 14832804045)) (lf 3178773)) (node (node (lf 4228112407) (lf 1144046255204073512) (lf 4228112407) (lf 4228112407)) (node (lf 1712325) (lf 1103475377126588436) (lf 1712325) (lf 1712325)) (node (lf 16040911075) (lf 101165136855062) (lf 16040911075) (lf 16040911075)) (lf 3391821))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 126458467762266) (lf 11611234467) (lf 11611234467)) (node (lf 132505178595533) (lf 134702926594110) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855513644349823500462) (lf 972885284000301124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436088337) (lf 1008906378532012043) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 9371909871923351961676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 6494001586253917896712) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16711884985)) (node (node (lf 10805747849) (lf 14630469672) (lf 10805747849) (lf 10805747849)) (node (lf 46734412128323) (lf 9372026976508780085344) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 3326235)) (node (node (lf 1319057) (lf 1053942379906416694) (lf 1319057) (lf 1319057)) (node (lf 120410282221763) (lf 134702523662358) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712081637) (lf 101165405290522) (lf 16712081637) (lf 16712081637)) (lf 3178841)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1080989266438127716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920055308) (lf 1103486373048336416) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1062978719843958954) (lf 882806693040783396) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9887797105876965343236) (lf 1409163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 131957099724906) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 1103500669249847366) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 7674755370644922777670) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1144030862041055239) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 8634112170965712289876) (lf 12819259563) (lf 12819259563)) (node (lf 15101272277) (lf 972878683709308936) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 14698143899) (lf 1035944469373550632) (lf 14698143899) (lf 14698143899)) (node (lf 8412670172895966150788) (lf 134702523547656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806307) (lf 828759098391920660) (lf 6778806307) (lf 6778806307)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 117661435084876) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 134701181026340) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 891803991993270310) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 14362435670) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 8265105215404137693238) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 7453115184498247565320) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2007253)) (node (node (lf 1745045) (lf 1144034161180262490) (lf 1745045) (lf 1745045)) (node (lf 17114325175) (lf 9150611998930776129622) (lf 17114325175) (lf 17114325175)) (node (lf 120960977617098) (lf 5682263784414951669772) (lf 120960977617098) (lf 120960977617098)) (lf 3178765)) (node (node (lf 120957017735316) (lf 1035951066443415592) (lf 120957017735316) (lf 120957017735316)) (node (lf 8486466157489704943750) (lf 134702523580428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 195719848296484) (lf 6494001593950499291158) (lf 195719848296484) (lf 195719848296484)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 136353669906516) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071971074416656582) (lf 1103500667370799146) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140203907735783) (lf 891809489551409200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695903) (lf 16643981319) (lf 1695903) (lf 1695903)) (node (lf 131953275027600) (lf 7896161338824648720460) (lf 131953275027600) (lf 131953275027600)) (node (lf 103367511432038939215151174) (lf 828744803935240200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114783975)) (node (node (lf 118209782145171) (lf 1144050653854679160) (lf 118209782145171) (lf 118209782145171)) (node (lf 6644359235) (lf 8855473103149164445786) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701915) (lf 6124994649384040972300) (lf 69825498701915) (lf 69825498701915)) (lf 3293461)) (node (node (lf 10805829783) (lf 14228488276) (lf 10805829783) (lf 10805829783)) (node (lf 1777873) (lf 1103489670777962516) (lf 1777873) (lf 1777873)) (node (lf 16040911047) (lf 936831192174034966) (lf 16040911047) (lf 16040911047)) (lf 3211601))) (node (node (node (lf 1188972292462395396) (lf 1105960) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15772016811) (lf 139652607492186) (lf 15772016811) (lf 15772016811)) (node (lf 15101206733) (lf 134704134553680) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 936857586492899398) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 1144014369970962486) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 9150593979034708475980) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 747672311242735624) (lf 66526963769431) (lf 66526963769431)) (lf 1941725)) (node (node (lf 14563844233) (lf 15704342568) (lf 14563844233) (lf 14563844233)) (node (lf 55531042021381) (lf 9371981942711529554020) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332287299617) (lf 882806691430170636) (lf 53332287299617) (lf 53332287299617)) (lf 3277089)) (node (node (lf 1335331) (lf 1117004869317623884) (lf 1335331) (lf 1335331)) (node (lf 129206509461699) (lf 1103492969447112726) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355549855972) (lf 828753601639006240) (lf 136355549855972) (lf 136355549855972)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 1117009267364134996) (lf 3422871587) (lf 3422871587)) (node (lf 8634058124478226456714) (lf 1103469879971020826) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545428901930) (lf 891813892027105312) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 106507) (lf 116557292929064) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 1103490773108179006) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194349) (lf 972888582535184458) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879587985) (lf 1053954470104891403) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 8412679184486756958292) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248956297300) (lf 828759097586614280) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 1720444884563640382)) (node (node (lf 14564139145) (lf 1008906378532012072) (lf 14564139145) (lf 14564139145)) (node (lf 15369543875) (lf 9372026979807314968678) (lf 15369543875) (lf 15369543875)) (node (lf 123709890896033) (lf 101164465766412) (lf 123709890896033) (lf 123709890896033)) (lf 3211559))) (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 10773348921001831055364) (lf 116560447045686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130305886871749) (lf 1103512761327796256) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 828759099599880230) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 139649520484363) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1103500669920936016) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 972886377472131142) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1008923973604081750) (lf 12013756563) (lf 12013756563)) (node (lf 12752142490) (lf 8412697199984778100822) (lf 12752142490) (lf 12752142490)) (node (lf 16711950553) (lf 7674737322161552801800) (lf 16711950553) (lf 16711950553)) (lf 3318163)) (node (node (lf 14698111123) (lf 1008923970718318632) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 1103496267042521096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 7674737328758622568468) (lf 15369789603) (lf 15369789603)) (lf 3309875))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 128656551526476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1103486373450989606) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 101166479032362) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 15033524320) (lf 1187975) (lf 1187975)) (node (lf 3288719401) (lf 8486484158687564480566) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 5534689829625983565832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147447)) (node (node (lf 47832447049751) (lf 1117015861950873696) (lf 47832447049751) (lf 47832447049751)) (node (lf 1144019320927797406) (lf 9371999949413457674326) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305051) (lf 6493920523659648335884) (lf 15101305051) (lf 15101305051)) (lf 3326221)) (node (node (lf 2214846491) (lf 1080989262411497512) (lf 2214846491) (lf 2214846491)) (node (lf 14564335815) (lf 1103500665357533196) (lf 14564335815) (lf 14564335815)) (node (lf 61029808365639) (lf 7305703369191469744150) (lf 61029808365639) (lf 61029808365639)) (lf 3260743))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 1333091880732508168) (lf 126458199326806) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 62127843418129) (lf 1103489672657010736) (lf 62127843418129) (lf 62127843418129)) (node (lf 131407411994799) (lf 936853188446388286) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731789) (lf 17046683659) (lf 2214731789) (lf 2214731789)) (node (lf 1378131176212152338) (lf 8634031101774372962380) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 118211661586583) (lf 8781325793804024987656) (lf 118211661586583) (lf 118211661586583)) (lf 16577650871)) (node (node (lf 14563860629) (lf 125355869110312) (lf 14563860629) (lf 14563860629)) (node (lf 13624729795) (lf 9372063002007264231514) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 7305604284502109274124) (lf 69825364451359) (lf 69825364451359)) (lf 3293463)) (node (node (lf 1318945) (lf 15436447846) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 134700107284500) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 7453250302382673575962) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1080981569856733270) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 1103486372645683226) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245323) (lf 6494001601647080685604) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1155211) (lf 126453166161960) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 131956697071716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353681) (lf 1103490773510832196) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 1071971072872398928) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 963886877818667092) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 9371909876321398472788) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384981) (lf 7969786148149640167432) (lf 14564384981) (lf 14564384981)) (lf 17114775790)) (node (node (lf 972878684649324680) (lf 1026932871938015272) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13758931077) (lf 1103464381204840456) (lf 13758931077) (lf 13758931077)) (node (lf 123709823778976) (lf 972854491634925580) (lf 123709823778976) (lf 123709823778976)) (lf 3326247))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 125356540198966) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323533) (lf 134702523777060) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 882806693175001126) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 13690830859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 8265060179407863906358) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 1103512765085892696) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 151734014066692) (lf 1117010364661170262) (lf 151734014066692) (lf 151734014066692)) (node (lf 1564735) (lf 9371927891819419615318) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 7674755336560062316552) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 10403094669) (lf 1144031961552699432) (lf 10403094669) (lf 10403094669)) (node (lf 13893165251) (lf 1103463281961631756) (lf 13893165251) (lf 13893165251)) (node (lf 15772442787) (lf 936830092662407188) (lf 15772442787) (lf 15772442787)) (lf 3277119))) (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360931) (lf 117661971955796) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449862223) (lf 1103496269055787046) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 909828291610361904) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302667) (lf 15435874315) (lf 1302667) (lf 1302667)) (node (lf 7583703057) (lf 9371954895824997842998) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721031) (lf 7305577260705321746440) (lf 52232775721031) (lf 52232775721031)) (lf 7986798679)) (node (node (lf 84023517546408279781031942) (lf 1080989262411497483) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 401441) (lf 8412724223781565628506) (lf 401441) (lf 401441)) (node (lf 15101305045) (lf 7305577262904345001996) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 2080595991) (lf 1080990361923141672) (lf 2080595991) (lf 2080595991)) (node (lf 14564253833) (lf 1103469879568367636) (lf 14564253833) (lf 14564253833)) (node (lf 65427854647335) (lf 855785094336987158) (lf 65427854647335) (lf 65427854647335)) (lf 3244363))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 10994736874783047434250) (lf 139652339056726) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771728) (lf 1103500667773452336) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773452463) (lf 891820490707484740) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473609) (lf 963870384875814966) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 8265105227498765598796) (lf 1466531) (lf 1466531)) (node (lf 1108004270019068054) (lf 6493992579054663139336) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 206716307161176)) (node (node (lf 12416376969) (lf 13690830888) (lf 12416376969) (lf 12416376969)) (node (lf 15235375299) (lf 8855473106447699329120) (lf 15235375299) (lf 15235375299)) (node (lf 105785658228184424664121374) (lf 7453205258689818394636) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244315)) (node (node (lf 1319071) (lf 17047060606) (lf 1319071) (lf 1319071)) (node (lf 99740291233317385788735498) (lf 1103473178237517846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081639) (lf 882806692369694746) (lf 16712081639) (lf 16712081639)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1026943871886327904) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 1103475377931894816) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690250) (lf 828759099465662500) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1155085) (lf 1409031) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 131956831289446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 134703328510020) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 891817186132803646) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 1053958868151468043) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 9371954912317672259668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 882806691161735176) (lf 16711885015) (lf 16711885015)) (lf 140204243271870)) (node (node (lf 1270031589404983306) (lf 963886874261880872) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125908377247941) (lf 1103473177297993736) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 7674566191972782178324) (lf 6913040483) (lf 6913040483)) (lf 3162411))) (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 136351656640566) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854107422429315212) (lf 1103492970386636836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 972878685722574886) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 14228217940) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 8486457137089800208438) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 6493884492663606050824) (lf 48933972254741) (lf 48933972254741)) (lf 1108019663920054450)) (node (node (lf 14295408787) (lf 1026940568519524363) (lf 14295408787) (lf 14295408787)) (node (lf 11732696719070564040734) (lf 9150593984532266614870) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1558297154224209946) (lf 8781623031379431981064) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260681)) (node (node (lf 14832377997) (lf 1080983764853276712) (lf 14832377997) (lf 14832377997)) (node (lf 15503909063) (lf 1103473177566429196) (lf 15503909063) (lf 15503909063)) (node (lf 195719848542276) (lf 6125057705276382412822) (lf 195719848542276) (lf 195719848542276)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 126458065109076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1103478677137915946) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735787) (lf 1071957878195994672) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433735) (lf 16107233392) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 9371999931821271629878) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 6124994647185017716744) (lf 47834326425623) (lf 47834326425623)) (lf 16712130791)) (node (node (lf 14429708439) (lf 1144042956669141003) (lf 14429708439) (lf 14429708439)) (node (lf 5033730115) (lf 8634103167064992415834) (lf 5033730115) (lf 5033730115)) (node (lf 1810645) (lf 666609716973174796) (lf 1810645) (lf 1810645)) (lf 3195157)) (node (node (lf 6375596055) (lf 1144050653250650152) (lf 6375596055) (lf 6375596055)) (node (lf 14027366537) (lf 1103478675661520916) (lf 14027366537) (lf 14027366537)) (node (lf 15504007367) (lf 1071957876451164182) (lf 15504007367) (lf 15504007367)) (lf 3457357))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206735) (lf 134703329247300) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762365821102) (lf 107764488323140) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5436219409) (lf 1035927978913873974) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 9150566957436944203852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (lf 1121531563521802424)) (node (node (lf 12416458901) (lf 15033172008) (lf 12416458901) (lf 12416458901)) (node (lf 55530505150531) (lf 9372063005305799114848) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018385) (lf 7453250294686092181516) (lf 53332690018385) (lf 53332690018385)) (lf 3178785)) (node (node (lf 1843361) (lf 954875282731991116) (lf 1843361) (lf 1843361)) (node (lf 129206375243971) (lf 1103486372377247766) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974501) (lf 6125057710773940551712) (lf 1974501) (lf 1974501)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1144039661221429348) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 1103489671583268896) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 936849888569327652) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1207006482650996746) (lf 100067101294603) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 134703462727750) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 909835982688829510) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 1144030862645379156) (lf 14161191059) (lf 14161191059)) (node (lf 12819259547) (lf 9371981933915436531796) (lf 12819259547) (lf 12819259547)) (node (lf 15101272277) (lf 101164197330952) (lf 15101272277) (lf 15101272277)) (lf 3227907)) (node (node (lf 1269907) (lf 1053958868151468072) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 1103486371437723656) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 7305703368091958116372) (lf 7181492323) (lf 7181492323)) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 119860458373196) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 1103512761596231716) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897103) (lf 7969903258232626429990) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647199) (lf 14630469643) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 8634040096878999814198) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 7674476113383164837896) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023543)) (node (node (lf 14295408773) (lf 1144034160575987723) (lf 14295408773) (lf 14295408773)) (node (lf 17114325167) (lf 9371972927815693402198) (lf 17114325167) (lf 17114325167)) (node (lf 120960977617050) (lf 5903624713299868942348) (lf 120960977617050) (lf 120960977617050)) (lf 3195149)) (node (node (lf 120957017735308) (lf 1053965465221333032) (lf 120957017735308) (lf 120957017735308)) (node (lf 14027382981) (lf 1103489670241091596) (lf 14027382981) (lf 14027382981)) (node (lf 15369789605) (lf 828753600967917590) (lf 15369789605) (lf 15369789605)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 134701583679530) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 7969903263730184568880) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695919) (lf 16644104312) (lf 1695919) (lf 1695919)) (node (lf 131953275011216) (lf 8043735291414593568844) (lf 131953275011216) (lf 131953275011216)) (node (lf 103367511432038939215151126) (lf 7305586267904576503816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783959)) (node (node (lf 7896026205551422750854) (lf 1409064) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13356277955) (lf 9150621008329054142554) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701911) (lf 6272568601973985820684) (lf 69825498701911) (lf 69825498701911)) (lf 3162391)) (node (node (lf 12819112095) (lf 14362706006) (lf 12819112095) (lf 12819112095)) (node (lf 14564335753) (lf 1103490770289606676) (lf 14564335753) (lf 14564335753)) (node (lf 16040911015) (lf 972859989193064470) (lf 16040911015) (lf 16040911015)) (lf 3244369))) (node (node (node (lf 1188972292932182022) (lf 1138728) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 15771984035) (lf 125359358771296) (lf 15771984035) (lf 15771984035)) (node (lf 16174948557) (lf 134704671424600) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 972886383511928902) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 1144014369366392843) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 8486529206778466173004) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 6494019600652427411464) (lf 66526963769429) (lf 66526963769429)) (lf 16376496348)) (node (node (lf 14564139157) (lf 16107044904) (lf 14564139157) (lf 14564139157)) (node (lf 11953868503918561476612) (lf 8855491123045232099428) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457315920) (lf 891813890684928012) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326241)) (node (node (lf 2617548835) (lf 1144026467081896012) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 1103496267982045206) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 7674593220167616217120) (lf 1925227) (lf 1925227)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p33623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c412c428181260a02261c6bd0985057e037815e8b871aec2e144c98d7a1322262c6bd0989130635e84c0898f1af426346f78d721bda759c0711d653fe60448113032d3fde2d680389feb18bc37f43bd80e60ef27f9c4a90a853fc631382929fdf195c38a4fed8abe282a3e8c7b10fa11dae433876a9fd704440a44fe9806a0e727f3c68d05b53f962fd831a9fc7082c7f0c2bf1fb301c47ec4fdf83ba03827eec03707393ec610582349f2f0544095474f857619ea061c74f01851e16085845301c102763c2809c8ec70ad47cb475b907a1d6a3a6c065018601943a688570ec63ec40a44fdb8cfe11aa7ecc5df04a93f5e3e087309fab019404687291f753f4e3b687c29fa314a42c54fcf90a620a27a8cf5101853cbe1518f2e9f9b042c3a447cd90d21f323a4c093055e0382203c095080d01ee03280c30e92219c398807b000e3eaa7e5c2d501c13b5e0328ed69ea7030c7a9814a8f8b030c3a4874d10ce215c39887c51daf01e400483a493ab03f47e4440b812a102a4e8ced708dd273e4e789d10c8e27527e4c071056203827e3c1d101123f1a7dac0651f691e3617a878c9f8f045c17a8f6e9f8b033416e4fc38cfa11aa7e0c03d01393efe18b816b06213ef639a879a9f7710f40328359074d3ee603283a69f6f1f6c2354fb5801201e23a9c75301853ece032814a9f630bcc1294ed58af63b527d7c7350fbd1c8603287209f5b1d240614fab846e091a429c86b10a61a827d4c69505b93e9e032825f008201da7d2cf4900fd3e8e0768261053a1e327d0c57b08dd3d7606480db0e06194479ec67d05b91e360328f5d101a1e341228013000e3cf27aec0650e721d9c7ae4f519ea2092a3d7c83d0f5d3e7e34a82da9f3b3d543b74f438032030c7a1871c8f3b20343ce47bd90ae1ef27cdc20d05253e663468eda8f971ec43e54f978d1a0b723c2c78501853e5602b82871f270834117474b8e96030a76ac0c308de3b543a44f9181fa0b5a7c7c20b0ee13e3603280e5013201e47c5c7350e813e2624d855b0a693e1e2ad8b6c9e5301c47944f85892e12e2135c08b04d51e4e791826590c2212c3c982649f073d543bd4f818fc61ec43a347458f3a20343a24f7f81fa0a2c16b47278e4e1f8a7bec84b0f253cb60618f2d00f11cb639687ec9e530ac47944f7b9de216027bcc8710ffb21ac3fe4f778b023bc4377485d90be21723a8c75101851fce3f9881910ed1f9e43587e69eeb1b2c2af870890db21bc4368f168eaf1d5c43487328f331154070426d84da030c7a187988f2f219c3cb4f73840a1734126478990ae1e227b8c77b0e6b215c39a4f6f80ce030c7a9814e8e7f21a439f47a18f420b427b0cb1310351e1e0458069040a3d8413687871edb21a43cc4f519ea21e227a7c0691ec11e163a488670e791ca63e5872781861ca43a9471b8f0a1e3438d87270e621f247a74f6b8e9a030a390c0c30e921d3438d87210e621f147a7cf4f00f53da61aa8f6781860e9c3a68f6590ae1f127b1c78d101a1f227b0c205048d3d7e1ac84d907593d7603b800502913d6e04a8f5988a203827abcf5301851c9639280c29eab215c3b14f538ec63d4642b874c8e4b1c943a747a38e4e1e8a7a7c009074d1d7e433875e9e9b019c02080ed1e9701dc7a4c0c31e5b3cb43984771857a01c417e82528ecb20f43b847258e4a1d940a44f399e721e127a3c1cf02913d1643387848edb21a43b647c190ce1f027a1c8690e953d063bb81ec9e7f032416b478b8eca20f43c54f3d829201dc79dc75f1e73219c3984f378ef23cd643487569e671c9c3c64f3190e220c64358830846f1e3406187270ea108c61188021046d3cbe10282448f43030c3d08f2d90ce1d22795c071057a3ca61058252909321d4341872b8e562122793c6c10e5e1c1a792c023006e08ba75cc6c11d713c8e36086ec9e431af41c5855509813c7e10a82170d6d1cb639688628e5f1cbc4364f1d82b20c5278dc0a308713c6636186ea9e2f1b04384472f8e5e21643774f158d821bba789c2cd0d053c466d880389e1f1fa425d4f0d859a2872785c6cd0e111ea643787a89e13079c09e81bc9e0f1af4250850f0aae04f42614f05892e12ea42ac8550d411fa642f87e89e071b5438847e58fca1fee43787fa9e031fec43788589dff041c16b47ef90de1fba77ec32706520bbc14046878d0e1bfa77dc559014607e40df4ef984360aec1404ef7856e0a0277ac7050d0221b443788429de71bac2bf8ef190ba217c40a4eef892a12e2776c20f041a0caa775c3270656024c10682b9050113ce1b384f29dd3025422b8367081500060048005000210fc26a83a502963b9e3e38ee5907a1d92771c0d301b200e26d8c20f04221ada6d4c11f096536566d88d9509aa36a2402c86710093b862a884389dbf18cc37f4edd8d721b5437b4edb820e0b7276cc4691daf1f0476ac8670fb53b4e15a867889e7025422b840289db13cc35684ec9da30efc2764ecf812a0d8420f845108053b3631986a71d97156437f4ec987d2181a763c6ed0b723b1642d881d90d62072761c6a70c663b062a886fe9d7f0fa429c4ebd823e04a40de4ebb88ee122c0704eb98dda1c1c42c8b1390de21b2585cb0b162613ec59a4b0b89fa13fc5854eb78d8e1bba75ac4a5094e00e2759c213056e096a758c55b093614ca757c23f04c9) (ReplayFast.packedGroup 6 0x32c16c513385d20c92898c559015a070a897c5290b1944b631e8682a25708fc71651298b2e16e2893c49509f212ea892c5d32247203440d5119892a4462890c597103a16e288fc4f9223b157c7ba911b8b02205c43b511989f23dd425d87e910e5445e2a9858ca22b153c37f51138a9e1302888c63b0e0d443e1b9841aa21b154c807510b85720d1a884c4a30981441e31086fea20b03fc24851038c621bfa880c5b7103e20ca87fc6270dfd43f63eb841aa1f715742c050f98a92128c26150f78fce20742db869d097143d61bd841aa1e7128c26350f18d761bfa861c0ad218543be0d181c0a1db1b9c18950d7a1ae181a875c391099143a62448592a1cf20b430450e5872e170a871c6e702b20c4a870c2790655437e27b858a8c0f18ec30350dd8b46185a86dc6a90dfd43662a583f90a79435e40787d2a1ab204c2bf50d38aba14da787cf0f0ffd43461c68438a19f216c3774ff58d763fd2866c54d2197068c29f50c986e616da863c5a70b4a00e2862c4ff097612e409683732187070c21c81e708be160a860c4a30a7942fe356853c9f970b4c7e550bd8d461bfa247c6610cbe03840fc848f0b1d42ee33080e083f307e40f880e0a17304f426150b78cea183c37f50b584f21862859c279064942c63eb8800a15f083414050ad811a021c85250ab811a022c84f50a98c121bac853c85d106542962328418a1473e24850c7ff10ba1bba84fc5990c11427624b8538a13701a43e48f651e663dac0078246a133023c07d80e0a12f007c11750958a96150a7e7cfcf0ba5424e203840b06c23b82848c05b0469423e07880e501de35ea846c3a71fae01da845c06709b22154773814e8e7b011403380e70132212c3af873ca1131aec11a50878b52185a842c043074e420e7eb80788d1f0ad434784550ce942063198436a0ff14a42c8477981321de40f6507d83aa0bd40a4507b8b820e741ec8549098541e625485470a79406e0758049203540963119024a0ef1cc403b4ff7808201da755c5af1fed3a76755844108963a72755ceab087e3a7a83ac68f05b941ce2aa90718d7a1bfa837c08f03810dae2ab86fe86d30dac1b486b6a0db022c152826ca0d73ce4123506985663ea2833c25f00f9419625084c0a0c7197c387506185663bfa82fc4970a6541767768234a0b73b9482cc73700f1415e0ff8fa71e7209127d4c10b1f51407680e877aa0ab110440c505380de07940704ffd85463ff2828c6df0e25413e01e904d882a412e03c8f8b0135412639d87e308dd411e2218f2ca08b00f403c5043800a01e2820c6250c393d063af8f409fcf0ad47f3503f87c606327efc06f1fbd1a4e34986fea07b09ac80e879aa077010403c50398c561bfa81bc347206b0ba419550338c5a0a52818c62b1d9540be2d4861c9e43142c2508f20a05b15f4234502b86aa0e92814c65901c1409e31382948237046c0af47798e7e1de2812c5a30c39408e3ac8740a043188430e501f9f5e11a280ec73500f1406e20a809aa03315f40f650178bba0ef280ac14b20271e2c12646918d221bfa808c77d03d9403e35c86fe9f0715e426881ed1f06052a806c4d9029d3ede40c8fb6a0170b0433c5009896e04c2803ceed045d401640c8f409f3b052c7ce819880331d6c00c4ffd840a3ff2801c4cb0b8a0ef2800c28d0dfd3ffe799873900fd3ff63cb826e9ff70d541d34feb808a02627edc7db08d13f5631286fe9f8f1cc403c4fc18e6a01fa7dcc73100fd3ece07f842d015d214601e885086cb06dc37f436386ca0d8c35b4fad83a620627d5c0771e763d1a7d1c6df0e1d3e8639a80769f1b205c2bf4f739ec60e9a3a6c0710e993d762278f5c813b021c04e4f5f80d23eaa7a8c0691ea13d3607b8fda90df11147ea471b80d61c6a435c1c91e9921a6078846890cf11047d0485f85523f1a42bc06b1ee521562238f5e90a3021c7c6484b83923faa3c2c0730f0921060e48fb2907f07247d1483d887e3ee241cc0871f811e1e151878680ef019403b407d80ca01f203cc06500f101fe032807e832f02240cb424580d209120ccc08903310ea603583a8874f01ac1d34099810e02621f6c08d07d90e9603583a4875b01ac1d643ab80d60eaa124c06904910936034824c848f01a4123424b80d2092a0a7c067029d052e033814a829b019c0a6414980ce05221f5c08d07d5026e043809a813f021c04f483588ca105a137c08b04dd0fbe04683ee905f217c42a482b90be20aa3f8c85f0fe11eb642f87ac903f217c40f47d590d61f5238fc8570e3d1fde42b87f68eb3215c3ac481990ce3eb238cc8670e311ee643388388f6f1ee43db47958f721e5240bc819102d200e40c88028fdb20643f647d990321f62416c84b1069209e425882c8faf212c3eb482190962082350c86f0d41203e437882e901b21bc41347b18f622102405c7b1101d1f8e3d887e28f7f1ec43df42e7901a0b9a3fcc80d107d1e0e40687828f7720f440547a7907a1fe23bec83d0ef91c76434871c8f0321a43dd472390d21e02350c8510d410b9e3d382e680331c8c00c471f8e3e006238ec71d00311c6638c80189e5f01a47974f47822e019c7a34ff9838e3fe277cc0931df13bde0498ef68807025420140af811e02ba129c07104a5101604a840488130254204425b80e2096a12bc07104ad0956038825484b3)) (q (ReplayFast.packedGroup 6 0x97491f4fd581ae031c16e4d2f9a5e104c65f4f7b834648ea7a1c6e12489082612f8e1e840f082410386a09d5b1bac752c6a110b13a663e38f651dca3dac006814a9d2f1ac435584f09c7b0aa43c64e138ebe05226eec6c10e09376e31980ad087137667bd86f09b83073c8c84dbb8a921bfa6dbd023026133e68a4807899af005c003908c925b079c0c44887881a0e72379c5970b6d0516296814510fa035c063807100da006c01485f9046a1bcc67d8cf304ba222c68746f381ae031c038801b005208d43798e1504c6222c71546f381ae031c12f82611116386a0a2c87d028a051e36d83190ded05164438145028e12d422f80d7018e01cc037806d0056006c01483e50bf217ec1ce823505ba490c37988c309f222e42788ecd113124a61aa9084911b0b3446b4147828a1ba406b80c700e201bc036801b005217e42fd823505ba490c379888d1252335c67a84d5028e0b344964929911a10fc038806f01e224a46db84d50a061e9c76b492980e201bc13180411b7a01e426a87370f4e140a446c07300e201b467c8e1304c638a2445c5fb05b9051e0a388b2910f17cc4434889859a23e2443c8a9047e23321d1c25d04be343a1d0c5f9046a386a0a3c07300de128427841458a5a01cc4438ea700e2390c0378ddf1d5a24a4672888901ae03540318319111621e44408147028a0bd474c83470daa1c3c83a85f307aa398c4468e9b053a03bc12083a30742010c7a1488b84c23ea473148878a5a24a403788871bba339403780731bb601c46e080d901ae031c00d80290bf20f542fd8fa9046a37642488dcd1b76010c1aa840d01de09847d3888b0e6613e43c0c78106fd221e03880731252135471e8ea50a5a339444480d701aa0c64926888105ea3a5c1a386d50e1e222c35c80d901ae031c27c88870bf617cc24886750aaa3f52926c07100e638f406b82611f523972672c07300de01b469a8ce509aa34aa494c06f0a5a01cc27688b8911314b4037807309da01c47488e811baa38e426a86f70dae1b6c49488ef047e22227c6cf8d10ed492e2a681a3037941d606b80c720e9492614182d6a48f153437f524580e201bc19e82e9062d490e038806d19ee389c1318e10a483098412f8e1686630cc417b4ed78e6e1f1c76b523f853a3d7a38dc71b048d48f635886b5043948ee1748326a47307fc91bc2ab048d48d61d380c1048d48ce2348fa19f421f7a918c7bd0f9d48be2d4861ea45b178c8cb522b885248a61b08402a44f1b8438852259e3e094a911cecb015d488629881988e8b0a6c3a2521f839e045c0a7521d80ce075c3a8521b86de1ada90cc0c7018a0d8402e8038a42f0a8c1264ac195821b1c828833d14694596288858b22ca3aea90ac4590c220dbc2024ac18d8a1b1c560920f867a483a909c485242307e483f520f8d7e1c4a906c82d1001482e0388255005e0382904c85b103a16da57fc5990b3e2bfa32ec65d240f1b7438752058dce1ada901c5990b6d48060ef9154a26b157489a869d0d36180c7988704a26b157489a91f6a3ff0fe421b51fd8fb2208a8fdc6e709d547e631d91018b32440430151f78aba14ca8fac5991036203c30151f38c72167c30151f18c6602b414951ef870e0e5401c4fe9803e3fa2817c095012640ba8f6c2c50d0547ae10f85b8a3d3207c423506ba0d601da8f3cdc31c4e0bd472451e58fde137a8f1c095012215342a051e196261c1a8efc7ed097147761f48eb0a3b7156421a51d98c3a187c3108678a3af18dc38351d58a3213ba8e1c5472385474e047801d012600bc11a8294a3a3023c0498293051e18c48d951cf8a3a13028e6c6fd0525472e04780910aae04f40e051c98d8e1bb28e3c6510ff21d428e2c5990b71470e04a80910a8147061f48602a37f0fa429951bb812a02442a491baa37b0fa430451bb8946150a2eac5d50d6d46e68448294a36f18b414951b5852a46ce00e802f046946c62ae8534a35f00f482551ad811e02442a991ab83ee06fa8d4c6d90ded469e4178872a34b195c34b51a38db2146c37b51a1856e084c12a519f9e7605228cec2b1232d086e10c821b0d6d466e75884fd0ab61ff44098580a333022c14d8750a32f082c12a5195821612428c9c5cd0755464608b8f52a31f02342238818a31b0aa40ec8f6a844b097c0ff8224a31715dc2b8518981fa0a1405751878d921c1a8c2c1072307077c07051818d2a0b62436c86d10b145fe2cc8ec6a2fb125c29a517b8b7a45e676286eca2cb01bc8b251778952432a8bac5990b7545ce8aa80e101220caa8b8c411081e35328b7d0a70c0945b6341916b8e562182841d083074945a67bc8534a2cf187c3128402a2cb01cc2765163821203ec6a951618a620faa8afc7b10f3d1d1604c874504d545760e78117032d456e0778078a2b308148abc60104dd40260269008a2ab024c15c80e0a2a73ba427991518c4a18628a7c0f100f1453625b85008eaf12dc3ab8078a297044408b8d3c8eaf1d5c098442f885e02bc3168490a093412403c51498e3a1cca8a3c7330e7e02628a2c03f00f13d4e0338f529f7b3ef41355143840a09aa8a0c05f0b8208d289fc05f007116ae2d586e50d6d44f614d820104dd44ee0f0812102bd3d5e0e48f57029944e63029137865e09a41925135900621dc400882d0c76180c34c870485bf03f405742d985be) (ReplayFast.packedGroup 6 0x20c498ec8450d014c6e364863d0e094c6652d913514a54c5e894868304ba174a98ac08100c14c4e36c85178a2e13aa988c10b05b94c3e31d864716dd4c3631d8647152d4bf635c86d50e1e1164205836d06de4bf297cc6eb092e4be2985c49723ed4bc624b91f70d824bc2984c4ad0d6d4c1e36a9062a60b0f642c547e5892e1f9484e530394ee2a0c54f8aa1092e13fc8fb87e58fca12e2980d0bd20c52cce2b28b32a5ff43dc42d52fd8daa1adc18e8712a5f70d0496a52f99e0247da97bc0f71f6d4bd60118234a5e74274978cf010dd94bbe3fd909ca1cf16648738800a5db116434b52138572484c8aa52eb8dba17f2942d28503213bc62c18ef10de13b362a581a31d9a14fa436c86d0ddd182e2cf86470c154ba610685c2a5cf11f4293c5270b154b9658992d8a5c714fc970c6a70dfd4b7e31d8f26a5bb017c21c52db90ba3c8a96cc63d230d4b5e7688608a5ab42f43894f5780ce3d5a853d0a71e314b4e15782dca5a31c5438986dd19ad4b1e1e492c6a59f1b5438952cd871e10e2961d2c30aee15f461252cb952e191c55252c9857619da963c5e70bf94b1627f84f914d94b0e611857b19594b0618d8c7ea46703c4919507b80be41ea3bcc0e70ef13e0e0e68f82a0db074483652bf81e249da7a0c0ed1e811ca62258728a3731be48dc52438d92490a76bc0f11dad1d160748744a31b01a48c652bd81da07b28c5c4412315422e0eb908a866f0a9419b4f4d88863d32437c0f110dd499e3139266808f011c04d525380d2494a89ac63b226948860e99220a3ff152c8ff442f81fe10ba112c0410449464e2269192a30b0acc8c24f9f82163e7a827c0eb209d4aee152826a90cf03d44334857854e215a42ac06b10a9473e2a791cea54f15349534b898a922e22949c215252549ce02f927287d710f41f55251808a49426edc5591bb53e6615a8f98a5730ccc78551778a9a45da425c067109520e60728838a1bb188c86e52098bb2482277cc6131df14a7e94f92b7015d432e203840506da432a95bc02100464ad614080df08094ace37e870f0e2a1ab4190853ea563167c304471b8b9a1c6a957c69d0a714a9e0d18540a54b1bf4951c1a3254314fc35a832aa53f032c0668281006e101294ec13d098d4a6e232857e925702344958eb1127149c635783249da320cc764c85d0dd92e260d19270918b082c129450b85d20c4220cc4191da222ba20cc50b253e2324046808708321f4c4078b888a174a7c464850b254a236404680871da222bc23288c51d921f5c20d837306f64a8c45a4ed18c66226a764c86108be1bf42c584f70a4e1444953450ba54a236494e808d010e022c45f92b1115e142c40087d7083219fc768882d1d913b469508837171342ac94d450b917e142c46292af116a147437e8089011a14e4249849b22262e2445d858b0b1a058476852a1a56222bc28588c50dfa023404387d910064a8420d52b18a16231445f92af116a147437e847d0b154abe044808d213a200441692af0112023484e8801105a1f5c95288d9253a021c045841b08320dec33f8ec991923b2431188d28a1722fc044808d25622004285909d1169142e45f8089011a4ac440090d311ce3ac445d86df0a72124c37e850b09820f0c27552b1a54a23643eb882d215a4abe457862f0c4a232485588d28a17023427b85210a16238445d92ad8d8a4aae8508eb0a553142c26052a791c2452445d52a38a3a4a8a94ed29d11b24a96316889aa5430224046837306f622d428e92a509814a7694e929ba536234a94ed29d2542233a94ed29d1062211431c8682a54b124c2518539117d4a8695085f311c14a76950929d11c14a8e2519112a5434a6c46992a1106620c442e88450dda3c8c34186bf11ce18dc38752a1a156232494fc63111354a7604691f32156233c2f588c8a537189c44d52998a3213b294bc2b104b14a56019801f04691f163e280030022420a949c2f904ad4a461058256a51f100c8125167a2ce1862946c68522d61bc2945c0ef0e354a2635a8314a50f0d541d452858236064a66bc4590576185433a471b99ae1c6a90bc205242d4a0e1bd91749713153c26146cf8d9e1b143658b88a503042c0838590a4ff040c16e527d86560a0c775527b8b7a49e68f48682a4ef15f4237527583fe0aa41225273850608ce2e0820d046549c6251853e8e5f1b0439743eb86ae103c1f54ef784263bda7a0c1cf1e823d1a937c6250b5a0fdc30b526d85ae18b416e526b8aa641d2934c1e5068d19ce105825a8ce319c406f8672a4cf09e414852658c7a1c1c43987ad10560bdc34f85d2a24b165c894863d2249482635586a50d623c7c492c2b104a91ca6044806b099e074c394902a92231b0c2cb92090dd92436492891109fa2432492c4ff09f62492752cea50dd948de2e69236a4c715640e152618c5e1aec760472f8e5e1c12811c1ff2045497e7998246a4bb09ac3ce9198a4b73b9c1d64425884a1bfa92cc06f031d495e0eb925589b2052a929c08b040a1c72928c0e70135493e3738316a073154481c524d80de062a66ac6b1098d20fe17a883e9993218437847279992173466a446d8e4e11b2922c1ff0489490e31e85d08e5b1cb4378523f8c7a0ccc8c351918d5e13d28a4c6c50ddd42361028f5e9e9f0a8c7a7505784be415a842c86d1e4541d631686fea047))) (q (q (ReplayFast.packedGroup 6 0x42a62a9858a8acf42a430592a525060f9c20384510aa6162c27b8567152229ec525849722fd159e98284971e2a216c3f387fd097612e4299909d022601342b39367832e1dbc3ac812ea60b29cc2cc855321be4d9a854d0a90c154a0e2a89304a1534a941f38a9314fa154c37f86a92506120c8548ddb0b160cac1b984f7032a1f92941ca7d092e0f9c2038a4d08a2437c94152f987ce4be29a2c269065544ce1979132a5f327844f1930b0aba4bc44018a9910ee49a632386c90e09182e2fb860aa3230dec87b517f86f6439e9b987eb0971182e30592a507ce27bc4f089e325e227b2787cf0f23e1182e9c892a507ce182c78790e7015a2a4453d8a87052a4c2c10f87ff103e45d41b9847f1bb5439e36092a507ce3c3c0568295043e439c9a2917f14fd439e8bf8a728c173ba41f384070812037c1b6860b1522292c53d8a87092e439c941826909ee4da4962460ba5f229fc5208a71092e4a0c27b84fb14c64a648fd919124d217c4134860b15014be636084ff2726166497c9367a6ce28fa9c9c4ff0d824be45395391a54a0f9c5498a7d154e2a2424b84ff2506430c526528386f612e43f588210fae20b4941841b213e087c04b826905294e3e2418406a67b4a7c99e8406a71709a49c5538d8db21ada9c5c19527130b8419553839a9e4ace26c8d56a54b4d5c315938321971bf495290cb08b24aca9b1d36313d94e1e134909ea7074d5c315862d27054e162af8704a7071bf410c92a4834b06941a0853f0d5a1c4a9c0c80d10b14dfe2cb86c31d8d4df63618a30a6f713fc5404eeb8a960fc40d192a30a7e1ac435a8eeb064e170c15c8429050206fc051802924014de625491faa6a714ec35b40a381464d4a9bbc6e3076e13aa9bac6d50e1d4dce4109202a6e347f4901536f948a4db636186eca6c727944ed936313cd4a8e2a692a2a4370db490d52b589f613fc598529f81be03349b64efd8b3e191c3014219a56a4adc94f8ef7012a432c0d181bf01be03741fd8ee30a7e070477e82190d5a05840bb8315068d4db616b92eca56b00cc01a92b4a6d711442c55369a3f646468c884eb068e49c2998d33110e54d9e1bd85b71d8a3c52976c45125d94d965238a9526c70dec4885361867a1b84389535f86f63bba9aec2e90b554d6e1b3845708094d6635a8326a6af1534971c1a325c54d56357832aa6a349c43895191a6a2078c0f2919106554d4619283290d5e078427a534f83b6077c194534d85d20cec19253498bda233a9a3c6df0d6d4d0637185e6a67f159429953338816114421c532d81ba0d1a780cf010a712c9e2af8b26a65320cc40f9202a1ab1ff486a52fd892e430e05690c29e1f3b3478752f3871a376a96bc02b269d4b4624080e0a44f17c45b451ab82b24a62861c4ff26961bc2787d34704e209a41f390a921863c3c96892d71062489c4228a5514b646ac52f52d78c1216645498607151d4b465398a7914fa181c8d5880f1085489e24b80ad0ab202541f38833106e1fa4401909d032a070409684bf06e6376c228840b00564ca28d5c63b23f21a041b9845f1bb5431636683330e0d3c3e056855907ce29dc52c8aa1201e2a7c78786c12356065497950c3a1523ba413483e725fa430c9689227265a4cfc8628a5514ba4b5c51350c5815a4ccc24b90c5145e4d3453f50c58ab216643048833106e21743f48817218a47245165333892e02b42ac8a910b32182441988370fd2200c84e8195038206fc0968161097612fc27b837309da376c962847d150d4cb65398a7b14564b5e2cc86c725ad4b4613880ad0ab2025422c840b00560d846ed932906424b42994c1bf02124b560f780e0a18742a497e80ad14ee296454f84972186489c51986c70dda4d2c9a050c394ee125c54e80ad0ab23ba41f3863708b2335c20586dd06da0d849968ddb08be1a049a88844a15309c405685591dd209a41f3900f25aa430c8548a5514a2297c52e85990c1220cc41b882d103e200c43a932914a6120c6ed837324054ca62ae90d31e2e4ae40ca832f2476289a854c55921524c1624193051bb542a62ac900f015a0f9c854849721ce4ca4360934514fe16643048833106e1fa4417880305c2427429981950aca07040df832714c604b40ef84bb068e13dc99953298ab22a4c54485990c1220cc41b87e92691439e5488aa721ce2a1a854c559201e0f9c5398a7b14e229f42cc84ff0d8242a2861ca772186296296ad2d526024bec190932926a707d40df53518fce1ff425d909d025a06540e0534f81b2102a787ca771e1e29629a6c4ff26963ada913c33d244d4d2e2ac885b10c61f9c9a4c81721894d1e2ac90f0a68b125c2ac930b0ffe1ff43f4881321894d0e1b98ddaa18715641f3900f1e1e120c7e84f0f953e2a842ac8a83260613fc9858f0f06e61ff4096881321854d06541933f9d821a8c387533d8aa2403a752c59f0d863a9299dc7ed10454ce636e85e6a66f0aec38a531994a24c6452c5335a6364b6e96d8872a667056427653258d621aac275460b892e167c364860b106620dc417880305c24c9484e533190ba3c52997c55108fa3f42996c4f709f613ac5344f0fa616125c27f8f0ea6334c6452f4ed18c0e1b0476850e7a1ce4c2a995c85b0de1429e85391f2a653102c0159154a64f0cbc992c195064d4c8e0ca832f105e4c861708326a63f) (ReplayFast.packedGroup 6 0xdc484a9401867e4b3a1b8c2f105de4efc1b88383071e3b8a1b8c47101b21acc35a8559086602a49d583af06e1425633a9374814715649e192f906560c9c10d802905720d049fe80a2884f05940b581bc88430e2c9cc43f58ab245dc1f893ff0d6a42541fa8421084e10ac1de83e5030206fa9ffc55907e24f0c97c832b064e00a415c834101450fc61f88540a7fb0ed427652d188e24b429fdd09d27f348343015371806e12ca25fc4bf2676480a860c27b13c91fae2ab90c0882f0fa49b884168fcb0fa41bd8f850fca1fac0ca882d270e0caa3ecc6b904f617ec31a86ff0aae15344f089dd13d2276c1f489e506f6480c41187d9106a27aa10dd2f9065600cc10d53f78ff6206a9fac3690779086e01b84b3043543f687e8800a1471b1485153f38c6e4dd29f8c2cd25194fbe06e8490a7db12ac9a353eb89560ec41b8516ba2d61a129e5c683108a4f2c42153e989561ada9f3c451080d4f9631d9394a7c70dcc21853e1832a4f229eecf350f854f2e4188b1322714c6651d8a5114b20fa498c52b78abe4c6a4b1c2cd12c54a869e580590381442e31d90c4a14f0bf41924eeb8656442c193480d867a4bea13dc5f904f5169e4068842897b18e45b8427b93da4e74853930713c63bac4ee84ff0346169c2a6853f2542478c2a08493095e432c95b93dd04f604b41b984bca7bf15348784eeba14e068c2a68eeb0a814f769e581c100ae01642e150a793c227b498389e3273a27a44ee89db07d217dc27f89eb214e17b44f35365832a4d929edc2e505c6006600c812ea7b317b454a53d78bda2a029eac2010e3e1e6c135538984d24e229e9c7d70fd54f460ca81baa79f42c420b53cd87d24c2a9e5c1bd038203ec057524f82b2493a9e4c4971d7d4e6e232939aa363125c8d8516fa2de1bb2999c5590c5e008c054839b2665499617783248e5b1b3493244bd8e5a12f22d3c6b30b4e4be29e3c6c315350096048802527654f169d58324a787024401792f88c171b0436386c315a909ee30580d704f64eba9e0c407277f11649ba53bd8b3e18e430253bb8d8e1b1451453b9a77229f42ad8a6ea773157c2ae8a60a76f29ac7ba8aa4a76b119486a53b3864e0ca404993aaa76302440498328a75f4eac01c93ad833e4be2730c57b1cc14eae17782f1007141be048906ea75307d40e180f903154e9e06f80cd05b54cce9998436a74b0aec3884ef9864a3be435b53a382623cdc0f653a186c210129cfc3e922694dbe2ab936ea1ab156c86a8eb0a73b0e449cc51398b3e191c89c9186a73718ec34053998aae04f429184c8a72f065475f4ec99d92211a9cad16d1e451436250850d09814e4e31e8680a723155c878c62921e14e3e2af84fd0e5d4dce0ca8538a67f126c99f52fb8db60ba41928ef725f54dbe29293028147028c0705369825a4d960f381bca6c706549aec2e9067a0c9a99ec269264f0ba419e83249dd7153495182190c5e3baa983c6bb0c5e3b2a982c36108114c0e09e84c8a60318ac8074b278aba2c9a97dc3190a154a961998f74a53b15942ae8b36a0e74a94839840906c20db40f8855725394be6195832705720a02974ce3504c2346a839c1f10c5641ca598c56516614aae3598324a53f3b1437551798dc61ada86fc2e906720c92849c52309853c5e2ae87ff10e6434c2b3d3271e2d07c60f8856714b13cc63238efd1e62461a2b3c5fb0acd3c3e35c82e90db61ada305c60b05012a868bc92028cbb13f4955456783e229742b38aa10cba4b5c52a465d83e2197452b859f254a29441f3936d10b620c484f860304d218dc3878fa30d5e293c24d909314763c3c4ee5093a6da216c3fe8ebf032a0caa550c1f114be4a942b3909314ba0f9c5508efd106621742a990df1e31159e0f88a5d254a29441f38a530ace197452b859f26da216c3fe88311d62180c52786371f45159e0f88a53254a294452f855d07ce159c550c5f114ad159e77e8f3124d107c62fb8567254a07c435c93072062101a0f8c56715423c3c0f889e89543159c32e81f1151a4d9454f41f18ace2a8494f81f125af1aec314858ea53f4a9498384070c563c3c99e41f1a54a2a848498567253e18ac2a88f0f03e1477e8ef8822a53f159c94f865d26c54a7e2b392a5080e418c351926b154317dc550451786da145a550d2a50ace2a84787862b25ae025494f840b006e0d84974866105024d441a080e1090e3c6e2ac8f1aa5d3159c550862b0e1e1a8c765529f8ace2a84787862b253d3c3e31592a525ae02542ac8f0f25f64c047e54aa18ace1974952840720c64c1c35786a30d7e1b7c5504fd183660a52550c409004600dc9b183e70c5a1bfc11a8aa10b323f44419909f04d20a540d9832a9fa3217440f85b706f64dbc5254aa194fe2a445398a6509fe4aaa2b3d2a50ace1bf43158aa1080e11447e84aa18bf64a942b3862b0c520f9c5508a8d26060dec5234aa1a54a159c316862b080e116420480df13de037437c803705020dbc1b68ee925f24d741a383250d5e094c2f345678bf6159c95290932505182e2d392e88acf4a942b383e7154229dc54f92f11505159e2fd860b0ace484e35d858f8aa61bfa2b3d2a50c16424c2b3858ea12711449c7458f8b1e15440f8458fa53e101a0f8c58f253e4b5c04a840b2126008c07d922303561aa4195832703e2484a941c1f720fd)) (q (ReplayFast.packedGroup 6 0x8662388018834b1b1c756401993d2069400c821b13ba08644f087e513b6028c10c89e10aa6120c4f786c10dde18ac42d87e71f0a41cc9f142199e120862101c2b3068d069600c89dd13d2281c0d293c313c21f9405189db113240c43518472803327ac00c821b040627a2219d1372129080e4f792df0692428200cd0c1043627744f493c30146166444b889b13c2125c873837d06f210cc4ef86c50dd63b1442d87e710a612ec10181150031430610d81a3034a0c9c19789eb13d24b7c4f750a18c7645b478a448f8a5243a210dc21b091e27b277cc5530c6b1454289c1f70b19123e77c80a30aa6403c31a81f70a561aa434885928437086c85085131446086c850851322ee43042478a7a8867154c503843322c9430610d90a114ba144e05185530a26403c31a86b90d2212ca4fec2692625121640e931c8437086c850848514ba08644fe8a7a8433068c10c447b88f6164a850cef913d93c263158efb01452b0e36586cd15853bee2a992e29df3028c2a992e6940f0d040cd83268cc30cfc33087108a4f154c29344b383ee164a10dc21b0966121450389fd9446123e3f289fc890b028c2a9900f0bf618d2239c553091e1c3a219c33f266e0c9210dc21b07e31b544f6421b896627b40d280a322364f0c2a986b92602086c0ca819b08e6121435b833f0b2a27a44ee889913d6125c1f889e70c72439c9fd837307ce10ca1f8c0a303360fc4387907f0cda07e2586c49709362c32259c1a513c1121677c871088e7066c35684b300560d8c1b68433067e4e9419244338aa60fc421981ab20fd0fc6242847301c1069605193c30aa6068c19392f9034a4a9c971833f0052432c77d83f101c12c1e27e8b06814743044f180a31e0e457208cc443054e030a051d15d2142028c08c82e913c2277c27e8f08a2bb4284051811905d24c82850c471023121b61db91aa8fff13ec59c47f383460c9a2b3c5650acd046608c89e28fe31fcc26f477394d23c1c52c4717892e159e42d88590ffa2c4c2b385348233028c08c84fd09fe277c78389dc823327a408c8f070ffe028c38b86c10aba2774173832f064e065485042e78d8221b208cc7ff01464cc408c935d032a428c4ef411985e6166429793b913de1b044ef93690936498c7ba819510e221cc97c88530fe207f408c84df05ce1dcc8ae53318ffe028c7849330a6d30cbc193819521453c262ab89df13b2156c75b90a310c6065440b8f090b014cc63ff852f01464c8699089dc999333242dc51e5a6623dd23ffc7ff22ee2782500c4fd09fe28023ffd3af0ffd44768f288588fff4edc4f087010146068c2a68327065e277c4ee84fd223a4da43ff53b78e2e4ebe5c489e0a14713f485153ad8d8a1b1c55d538986e64e629b7c3e91e2d1c5e38b89eea653025c20d517d8aba46c47bc8f0a8e2f430438b89e294173e042344717941645dc4ee80a326521b7c27f89e113d2125c38b917d13b11c5e2cc86c71d6e216c42982e1064a09a438b5329867a4c8627f89e113d2226c44b89d9092e16643638eb710b61f9c4298f8509760b8c172837906fa00628bed32704d21c5c9954cc990423322850d0a122f94c4e99490948e2f20c484a86370e2d497614d925c9417278c4ee80a3262613fc505935d032a1bc442d87fd13be3e244f04a0b93d24eec98984ff13c227644ef8eb70cba156c505885b10c60fa409687fd102e276c7c485810ab24d92989c4ff13d2068c9ae93bb0b3227644ef8eb7092a216c42c86a10fce0b8425c931306f6276a051c0a313d94c4e0d193fe9d8b1bac76291c4941713fc377885b0fce449c25d8497141545d69fb9174a61f20943ca8eaea3c3478442152fb81861eec2b65279859a49e48e252638d96126c2b29169a2d21c2288dc03327593c7605492629def1b540e081bf02ee05e437b44bda61e12f45ba40a38146278a4fac49f05ca214a3ecd11b0e111c2e27c935e8147028c3ec450d9eea0d2c2c0427b832a4c820a3c5570a19028e13d89e50146156498089ea814727a498981470aba028c2cc863b1dee125c38587fd106246c4302819504d227d419589d905c21b34429470b908a21c434183490e153bde79089dc93eb1b6417483191e3a3bdc1954147828e2782051c0a3032a15649808147262627ac7f689e113be1b2c7c4880310ee4ae47ba8705065e18ec97d89f4965715742af8b2a81474304051814726de4c4a7f6c55d1fd94dbe2ac93010d724ee49c482e90db64bec10d832f26de27a41b9920310362c4c9db863b0e154e269dc8559260227a42cc89e113b227ac4ef86cd257218ec24d88711062214c9c49094a627028c4f750958b321812406d30d085718e454d41478146051c0d190cd0d6a0866195854d034608642a041478a5a051c051854d0856403a3ffc9ef2232277a215c42b08e31ad4866442b8a9a068c77581ef0a8210ac0df4427a3d21a12051c9e90fb21ae4765862b101a09ec0518195034617cc1188427280214b42f986d50dee02442ac880d04b21ffc06c8471076a4ff4967931302ca05bc0b58321095648f40e183e500b24eba3ffc5f30d723b2c3159094884f27844ef8f890ffe20ac4f589e712be27641fac59f0da218e41b8c23f0ba5028e35c87d91d96156436a852d0dee17cc1fa8421084e028c35c8ecb0c560dc406880d321290dc635c8ecb0c56) (q (ReplayFast.packedGroup 6 0x516077807680c7230c0a282071172239427b914910b22c4c7ba855f0e5e0ab443d8863102e1fbc42d87e70d8a01c403680630a4622cc24a91271dde3ddc2bf84df09ba12740e480f5087e3dac3928735223a509241fc5a92169081e0a2852d11bd051641f88c300e601c40378919028a1b0448f8f1510b22c4c45c855f1eea3a9c7218ddf1b2a50bc15484d7284e04440ea8149040e404a48fc145118613f445c41459186246445c855f028a237a48cc83f1186035c063807300de01b4498818b03ce24644ae81450bf6248c16e889512b243e416691951b96136472d49199262230c039806d09fa452442d88630fce205c2c0892321f224f448f483f827a20fc498812d118601bc0369195123e449c3f687e710c6204c48c819103ce50e42c049199262035406b914912ba051418c8923068e4334486c1a326b120fe09688c300e201bc00d8029027a22e42af8ce5028a24347218ddf1d2205dc70580ed123250bc154883f20ae398c711822f051621446c749198abe0b9c88c8918a87b1ab4866543b888607ac7db543980e601bc73f84d91ba524f6777893d0b051276088849d09bd50de12185d2a86b01cc0379299117150ce73685cd1cc950c61f38616a173155c85c542f80e201bc72182f51bbd50b630a8404a85741d405150938aae04f48495429892a1372a13c5cd0e5d447617382f5223a4522a12d08319f924f61b9845f07c9248e461893d0abe157449154238d1a19e23f9c32f0fe53dde27f8f76a843157438b541f843e44a2764cec90d055076038806f0d661aac18a541b99ee173468c541985d242caa0bc81d106244a4a0ad095043e09a4148541380e601bc94c53178b2e21c44398875103a20ac395931699ab18c466a85c2a82342d413c92aaa16b189c85a540f80863cb2a06c6e9128f16cc2fe490d8996243448c84f9128d502e2f292dea24b1b248924ed7887e3b5a19bc1d1066d4ed631093b495ef02b457b50e58c5e4392023c0e9008d47fe31291fe9fd7039c7f541a18a9a0682884c5492211500e36d831928053d761568f5c8e4b019c3924e9980ce3a627b9c5cd1ee648daa04c1c9266d420e021807890833b5c7728841002a001484154078b1e028aa02c6dd0cde1c428b5d16b0dd9500e29586f68f3304243cc50bb8cbe42ea9e8c12d27a13c2e2ae8f0aa7ff032c0668676a7fb023c04a8436a5c70bb497140258122024c06780d1206e0092980d3ab007204d40cf84ad260102be07c80aea5b71b9c278529d8eda1cca8b2d3ab0aae3ad48b2803896ab4a7496d8b54a7ef05ac27653e98ab243c29f1c039033e4eca9e3c6e727d13e5e0cf89b7826a3e5a367c6cf136d4f0e5298f8514e14ede32d93af0d2d4ed632a8618a6a30244049832a937302549a841a1834226e2902c4a92409425e06f9096a75f0abc15a8618a74b0cbc75c4e619cc2381279fc0db1e7d425e06682d69cbf1a3430c4b2d8066425a0d2cb2d034a2d1271fce3f1a62098472f53698ff6434a9a8c36100714cde088814aa6630db420153038aae4c0a990c31102e60c5a98ec2bd04a94c26160867aa60f0c5c18d4dc189b23702980c15302554be67348e910e063a4a973c4b10a9a2b2c29f840503423b8a0cec19d0a7d49062e68928a2cb459409c819f025605b40de494b929633c49208e10a5c71b9c98442ed85d60bb27d9c0591f6543460a8818a9297252c86842ed85da00e296fc2bf04a94b6e2af8b2ca5ab38dc710825f1a39252e131825d19ed24f64a5893d0ab624c28cac91f09f224c28bac6e7095a0bb435b51658aae3ad401c8139098545760aa818aa1cf02b48ed50d19c4e490468347c580d61f12860c627201d2b0e3608ac2a10315648684b6383ea4b525afc2cd15492bde2ac90809597153429e49b9896214fa4dbc6c3168116ae3768f23278d00ae13c92a30bee457435d85a30c4e09e430c861d08b24c1c201836d06c216ac0158037136e13cc04a83e721ce19ac33190c104a60284149927f232a17e418d89b907ca13dc28c8a4b14da2a8c9da8a8693732bdc4dc8b5515962d8c5af8465047e38d2873c5a30c4e09e430c861d08b24c1c201802b012a45942f690e6a2db0ccc8be50e78cf2402c06590e70651459635d90fea2bb1aec85050e995460b344c049b78b46189c13c86190c3a116435d840306da16ac2c789b696bb4b6c6ee45ab805609e431382e9264e4d342d583250672402c8b9868d1593028414949b78bee189c2d182790c3a186422c840306c2170c10f836d005613cc31b86bb21d2032c0508293058a465493f810722ba198c1f284f70de2216c43087e70e5626dc5ae8683273213dc5644b5d864a1c3435b4ac9959206ec0968f0514b52b2618f9350936f1bc4430872b1efa1a0c56489b71d5e2d728aec0cb0bda19e288dc3331e4d43a62d1862704f2186430e8459012a43a4860c66b01c20d0486050e98d761bfc87383290bda402a873c19b0366038415a8292a1971aec92350c183360ca2850c6270b1d10ce21991108e0b3d843824f099e0e29ba3f2d32f0145006600c87e501453ab636086c51695225e36086c715b1006600c851f014511c613484708fcb07dc88b80a288e745d475f447187ce182210dc0cb01920d1a10cc5990c0506961f48af2803327a44ee801905d20b8410d82190b3227844ec84970349) (ReplayFast.packedGroup 6 0x19f43468f75180a110c95f54fb81e203b4610818518f94b0635c92c0a09303c482454f997b253dea578132a9d74b1ca57c6b90d7a52bc27c84fd14b952be35c94eb295d53d635186a709e2320c63f8bf518f2311426a85cd14cd53ce26a84cf180552565fd8c9d17be525409954f18d2a2e9aa77c6b906362e72a76c17f173953ae27d8a86a9d346848ce8294a37300dc01191b8a9cf3d4c74c94e5802a0e92a71c32b03c60c92a70c1f30b21537e0f9858ca9bb1acc309832aa9b7087c9335179894245e2a6cc55303ee123a8e9c62d23a5249e06880c5011e024c16e8292922b02540499020921f243c27d84ff124d243e48784fd1229535e2328582a9ab125427d84baa7fb18bc2aa839727f940ce047809320654fe61f493f90a65534e1528724a9a3189c817522f812a024c91751d9811e024c8db50358126024481a4fd381a6034404a809323b1215642a8fd32441533e2548544a01f18b4807529fa53e480aa66c6331d95532e21c843506e60f9c8fc54c9827a44c29d9c039034e4ecaa63c5a3006a09e417890b5204a0cac22c81a70805531604980952049530e35d9102a41346849048618a9831aeca6054b586f6480a805c4592015527e52e837b149550260788928a58f1ae435e92c68267531435c86bd02664b1ea618a4e826704cc27b86a30d4e13ba7f4d1a106493f0e07880ef18d93dd65ff869517e5275661c8695185909260ff825f049104cea04816b026605644ea83d518ee12dca5a49d58d7a04cc0ac940902d605a45ce803f18fa03c403c87310e761f043f189d5096e293a4eacc7d293e533c63c867d087e531c2374133a81205ac0b48b9d007e077435d86bd0266057ca5a84b718ee527c1ea8fe918f231f4206843f01e201e4398873b0f821f8c7e194ce82675274a04816b02d22e74a6489d518fa03c409949d5a81205ac0b48b9d299207d40ee84f70d761a9435186b91eea037c09980e501de2ef46318695056a27549634133a81205ac0b48b9d007e01e43998f3502655326a04816b02d22e7401f84b72992532c63e80f100f21cc439d87c10fc6533c33e94cca99f1aec35c85fd293e171463c843f0755533623784411901532e1ea8c76a99305ac63b94c907aa31f2a64c16b298f15dc64054c583ee5022a5dc3c918f15026a0484f7296f1bec2c65409a97613dc096940903161ae4a5b815929874b1453154b789ee04b4a0494b6a3fb1ae418d441d883a47f42de54c1851608c2a5fc2610e3552f635d86b90bf952eea5a84f7025a50240c58159296f1ae418d8192a96303b403c5409a96212dca5b83db07c231dc649816f17f250240e494b99eaa1dec80c54b787b6307aa58c4f70d461a9ca5a94b1183605bca5b54b1a96252bc2be94b902de0f8463e54b9a96a13dc35186a7296f0f4427854b58d7a293aa59c7c10fe952c627b86fb07c2164aa57c6bd14a552b67eb895ca4bf1f240ff829d24bd52ae0ff94a9853a091aa52c4f72586529461054a78aea1242a52c5790afa32a2a51c429073952861e18ba0a93f0f0c63b549b81e2420a7bad49f29361a8c3538f7501c1527e35186a703ba13baa4ec6a926a1526e35186a700de01cc27854998df6122ca4bc1fb0b25525626a84d1193d524e3728316a6830edc9a054918c4e1b462d4861886e31b441b8516f8b3e18e48b7548f8b52198c30c548d81420a5aa45c2c510410dae35e836aa91343dc867548784ea0caaa42c555072e1302971d2e30071520e21385bca9030fe49534cdf80ca019c0358cdea8ff0194077829b018551f61059090a3f712848fd4dbb8d7a36eaa3dc55d1bb951e6362855b1de51fc636587f10e1151de28f84c8a74704440e493a2a4630d5c1f69231070102be02880aea8eb1b04550405d80ba13028dfc49b237d4d4e9a9832aa76b16a49da54738d1a335a08fc11d023e14fa263c557098d4aa625092a8a8e31954843479981260aec3cc471b889a1c6aa37c0e500ed51b63898670a8d715542644f7386aa08142268f72a8c30104a30546984b209541828f1ea8cf045c0a550718a9e41c2a32c2131fb1518e2ec86b6a8c3098c03b545f86b211141d3545d824a057a9d0c4512741516e04580891ac551660ff82468f7f1efc3a354578c4e443280cc0f52031515610982b704a5514e081945185620b72a27c45706ce0ef2a26d09b074e512e00880171ebd512631e92d9288f0b344244ed3856a3f14769487b8c4621eaa22c44f0ca5510e3168290a8830afc12c536ba6d614f2a1fc159032150e62ad8580a85f10f423551e589fa4792a13c6b10a7d469e8d38708a84b153480748078ada06643b68806a82b1a048f485b6a7a718ec5508219081e1a029acd2ed0cb2185a98fc32f04720c42949c82710e94a2e25684f0a32b4b647b0912890431664410882d282a16e288ed31f0c05441602f89b8a097108c882501389f220d49e98eeea01b0a749454f7588a613aa7acc27d04e2028a753c1db012204247ac4e6380ca3d2a721cf1f04ad1e9607b82d108d61f8c3d24e23807e044c0768199253a01e2705d293077a4fd401b830504ad377e0eb84d1266d3656225902a9b1f10fc26a902a99cb024c15b80e092bb11141ac83a4927b104c82549318af2073495e4757807e1d5a491c1d72019247e25b837e92331854964487b8b461862103c6570c31))))) (q (q (q (ReplayFast.packedGroup 6 0x1a543bc89d517b62f045fd873d17bd2f6e07a847b0fbe1f747aa873f2a022f560e484d502991de60bd8bbd17ea31e463e81c90afa00043bc4bd18d461aa49608aaf02f60c525dfc46d03e2046435186a90cfa53bc5c78ba317160c540e480e70e7a2e340bf8ba909aa05343b487e329e211ee21f927688db07c403481190cfa11ec1e88b8f1716072404380e70e7a2e340bf8ba90d2a2e9c2be868d175a0aac221846d082a5282557cbc718021cf45f249d5978a2f8c39e8bfe88f7079c08c86fb0d461aa4316831529de2ef45fa873d17b205f463f848f07960f1463e843918ee15f420a8aae83e307c434681190d461aa418a94ef0be20f8c1e894f483e3079c0f882850d1a2f5434a811913aa0f6c1e8847a93ab079c37d8b8f17322e9c5df808b01ea110c0bf8f571fba2ea223dcbd503ce1bec35186a7091e11ec5df83e309e253ac4ea4bbf971e2e645d38b8d0392022c07a844302221c924eac06918ba32746538c010116215c21f80f5039208da23dc17b02fe0f920f8c68d02321bec35186a7175a0f441f1848f09e253ac65741198d7207c44ea8285177e0c6c179847b05fa0bfc5e880ed0d2a1a3408c905717ab0a8c1558c60823303b40328c4117de2f546278c5501160724772811897ab2fbc4258f4717a606bc6054bd1977e1ae418d847b05fa2f4417989d5050a07c460b8c150546415c07894fe88f72f445df86b908f605cc5ed8beb02fe2f3c0888c1d03aa2f5418d82f30d2a1a3461094fb184e110c72f4bdb97aa022c5df847b02e607c40208065058a03b45ed8bf703960a943468f75208e30125edc0ed03e22f541008bbf08f605fc4ea81c917e22f6c152808b00ca1a543468be317d2110c3a58f6b1eda1cd413790830c022f749208be097e303b40f886b9177e0c6c179804120b6212a5eac6b9177e0c6c23d817302fe2f4417989d5050a07c40208bf117aa305c42580ed20b511ee5e886b9177e0c6c17989d5050a07c403a847b1e5a062c0d78c07181a2fc462e8c171e8215f434a8c5a980f275403a86b9177e2f440f88285063611ec796818b035e0bcc1008c0f183a2fac6048c06981f275403a86b9177e2f440f88285063611ec796818b035e0bcc6088bf7181e322c7a0857d0d2a3222608c1f10402275403a86b9177e2f440c581af06360bcc7da8c01182230266048f469f6b07c41008fb525761e7c3f194fc9f6b072c35c8bbf17a20c6c17986fb1f6a4af43bd8f55029a1a547eec593295d3ed60e581f104021ae45df831b05e615d4a578c0902993cb6179816506062f3c5ea8bdb17a603b4152905688f72f4435c8bbf06360bcc4ea828503e201d437d812d031645740378303236a3cb423d94f69e5b308c62e8c5101da0a8c82b4e5f8116534a604c7611eda4aea5e8cbd113a92efe4ea8bbf17a30a1435481ab06552efe60d80ed03e227541428c5900ca1a543468c7d1906110c5df873120752efe153808b1032073464049d583e20104604845f01e201e4398875f10a22ef435c831b13aa0bcc5d78bbf030a05cc5d9884b17612efe4ea8baf0df62f1c09984b3295d275635c831b05e61bec0bf816502ee2f1c5d88593176652bc0e4814c910f135409941f19e5a03c44ea8bd1050646e4316867d03e2221c72f8bbf21061cec3f1846b08822f2272fc62d13aa2f4414191b91e5a07c444380f10d7619f402f823504162edc3468bcb08860f0c2358bc10fbe17347b2873519233ed441e48878d761af420688871787017c1ce4887881a03c4032867d177e103c8418bc30e621cec3f1868d0f822ee404586a50c322f2c9ad8443054e2f245e0846f10320d542b083a483e33cb44ea8bd1050646e435286bd0c5a221c7ee8411082a324472f81f09fbb03c48d7488781e21aec35e805f110d3dfe07291ae9e5b2754604c8510d2a2f125e8cbb513ab2f444ea904d05160a14316867d015a1a341e18c3318561a9430c8c3f26b6110c61b83572a052f4634689d5051630d421f904d050a30ac7bf82d30cfa30fc7969241186e18041ac8bd1081a4afc2354bd19fba17c40d581b504aa30245e88c29007e044c03c92530e65490602c86bb0d7a528a796c28b050a30ac61f82a70c5a1a9430c89d5186a10fc22f904d0116023c7bf8c3300863cb403892411851540e207942f0c024afe3ee87cd07d93cb661e8f2d18624614839845c9e5b01940ec8f2c93ab0a2c16289d4a09b0a2c16280f113a93dfe169904d01da03946098f7f1765413682686950d761af416992bf1872324c7bf828300be2f148dc8887910e46ba95fd04d257e2ed4a818851177d540e14191b90d761af402f839d081a540c8d78bb2aa071aec02f823504160a0c35c885117722edca8187df0f122ef434683c306362f2c5e082f310ad540e33e9502976b21445da52bfa09a1aec35e828b1866016495f94a386c2528a95fd04d051630cc609867d186e541403c8005007e2f440d78c09038e4afc3ba81990a6230f295fc43d257d541621e873b257f1f8c95f83d91875413634a82d300864134a8280790e760a2c61c867d0fc6219c61e550585a61a5482680430cfa21445e280790e761f8ca81c867179150be207942ea09b010c6098c211efe41345d95501979a3fac5d84fdd8d761af40108fdca36b1aec16a862d1f961d2404791b4a9ff1a5461054fd858a) (ReplayFast.packedGroup 6 0x4e0e2ef84cb006e4e0ca88c45b077954061538d590536351c2ef9500aa1f07940af550d853e0ab46a38d59021611547e4550ba8aa3512a84c2b1233a09648dc8d40aa0f10f41ab83ec981b10fc3ef8f65181a40aa92dd25b029940562e282b71a8a019ca058f650bc60eac6a7401383aa019c17a90151ed63dbc3c4801304994056006800f2029487e126878b243d4bde33f92f6a8b3097ca2c55058216494c6a955039e7201daa80c10b1aa6494c0818cb10216354c0838d3f2a02350c06595051a9e540c12a5505820e34fc0818cb10216354c07192b31081540e07181031962042c6a981071a7e54046a18215042e00dc0e48065019a2ebc1de84e10996355481d8d570afa1cc439a875f100a502c0a685711a960bcc380821aaa03022c151825f24a621aaa7fc4cb1a7e14646aa857d1aae11040e68570a9fb0a6c13554fb89961364823508d83ae073469d8d3f02d242346584ed588823b52a7cc3c91aa553d66a48f8f1a8153c604a8d5107c2354c1e8915f1a9d508e2e29422a9a701b408180e080eb34fc0aa82f300ca01d4071819306060bfc6a18d4b0552072c40c90570116000c6a08d4520920a0c33e82d8a97f355ca5f84cf28ca3552a5fcd570f82055407183a5002200246a4807906060bfc39a8d43231a352aa5bc10b1aa6041c69f80e31a9a45c4841873b0fc611a42bd8d56a95f072c14f8818a817022c1528f6a82ab502ca328155294705ac6a4546582e63522125cf3904953f3614e82a31a8e3f346a2540ba4a6354c1e593a19fba353a0aac15908762ebc0c9830705f60bfc6a581551aa610fc2218d4f1ab24b1e2ee93f482ab34fc0aa810b24ef0d346a3415582aa01bc1798bcf1962064c1818d4324ee4af61e48d4ea4ef02dc060843b088a11346a88d59012a038415d82b51a8a351c10282611ffe0912929c4411aad46e612f91b59a920c0c6a1513f86c644fa8d7c1d51a920c0c69d515f9aae0f6c8b880f5087a15ec234915f0fbd466614c829b053a0a846a28d4328ca35628afcf6512ba13642678d3b02e23552846cd4701ee098c02080770e721e8c39887c1211a356422c8d571aa2257426c84cf1a7645760b68d54a11b351c13180f7054219fc168464f8c9e11ba835c10122c632c4131904d80823ec2823c15f1a753f762258d569f6f40ac1eb8d4c9f6b1c0c8c54fb181e201da41dc47b1a86082c07b87b90fb620ec7b287f9089a01ac237864f0b8a46848cb8d45057a46646a581d51a76095c7d0c3031a91193e226883d0756193c2b08d569eeb23146a04f51854e09bc8af864c9e834fd46a74f2d85fa352272fc3211b573d1c69e4c8981164232630cd4518bb0c8469e4c27811602346a28d5108a24552610c24b1ea23d140019076983b06046a44c1784c232c4608c47b181f0f846a9447b8b9a113407b867f180e32c46a481870302355469f847b0fbe3d941d58c0d899e355a605cd551813061c6a44c0781ee0aaca5f441f883e4e825fbc003001e41aa3c6c78d1a752fc65d786fe8f632fbc6a4464f80120044150867f01ee10fc03587531f6e1f8c3d88bf10c9a193c2e285cd1a862fdc6ab4c05a34235125fbc0f70cfe11bc150857710ce1c0c6aa8d3f1a96060c15e8cb1232e398c1318d4097e30d641aa835d002e03dc21f806b08361f4c407925d0c112fbe5ef8be9839a355a5f0c0ed17bf05ac69f4bcf82de35223bcc5cd06aa11341d645d58bb61752271d06301c1138627184e10d6d06762a6819c8e7b126c9fc44318ab210c2247c48f1b56104c6a9448f882a103c6a841f181e23e84a174119823207c42478b930e7a05dc0c2816b171a2ea45c7813309a22eaa39ec119173a123e24781f10e7a06040c3816f179e308c5f5813309a2309239ec1f118361cf40c18c7e8e7b123c5ec81f1183604cc0b48bf509a23202247c1f102f605d460d41f182321ae433e81f105e60c6ca77848f02c605f45fa92c103921a5463e90190efe1f8c4338c80891f1ae40f882f306362f6408c94ef03ce1bec24794f707c64b020f8c1e7023207c45f4877929de2e3c5f08189171a0bf439e884b173e2e2c3b0828505163db45cc8bdf17292f865f481190ef22e3c34a8ba717de2f840f84bef839203d40d78b911e8e3d543bd81ed0af62eaa3bcc3e30ef12fa63bc811902e22752557cba124822e923bcc69503ce1bec2c98aaf0ef22fa40b194f918fd2fa60f38aaf03e21aa40c68be1050a06bc1954be18c5a2f462f894e88ef3079c3bc8190955f07c40f381190df61aec35186b90d4e18b418d830305fa2abc5c78ba903162e7ca3e8b9517a253a434a85930bc62f6ea5784f1258d2f461428b99035e08046048b90955f1a540bd81f10d720c6c1818aaf179a07245f281e717c62f4426594b902992abe0bd86b903e20c6c17e830303ce2f6c6008aaf1916212c142828b0ec2317461d8f6d17bf080495d4bdb8266132c34a8bd18df6164ca75446d88b611b25dfc6bb1f6111b6a0585e5006e0ef20f8c11903e22e5c2368c51188a05ec0b78bd317de04cc26a83d1189511b60c38c4483e304640f8846d0ef227560b98b9c8ef304640f38ba9296e2e740b294f7171911b60f8816302de2f640f381f102e252dc0b794f718fd07c60f88bbf08da1de40c38bf50e7a05f40c38bd88ef3061c5de446d977e11b40f8867d17a2)) (q (ReplayFast.packedGroup 6 0x351ca398d572106123c2bd901e9b1f0cdc6a783c31a9a3edc6a987af019e350c03481c5281d2f5639a908290d73edc6a987af066e353c0678d4300d207141558f6b0e6a1d36841874c90bf3edc6a987af019e350c0e281dd03b6077c42f8d3a8f5f03c407a886a82b70cdc6a7815b0ae30f44658415b8ae2033c6a182a9048608f46a58f5d02b515c619b8d4f0ae21d361e18d4c8ae3033c6a18069038a010c8418dab0e6208fc3af88190112003469e814903c234ea19bcfb71aa6033c6a18069038a037406d843f0e9a34ec0f281e103ba352c69e8d571a7e0aa4044857b01ea3dac06188191eca1ebc3ed8d8f19623b54234867d0ae2133c6aa8bd51ab252e42e286790e020f646a68043091e398c66b823f066d52e61d3835507b235325eacfb71aa6363c65880cf1a8601a43a68d3b03ba34fc07a843f03c234f404481c503ca352c1548f6b0e6a3d942e6807900120e9a2b8c0cf1a861d3469d81e51a960aa40e281e11a7a02247db8d5303ba34fc07a8d5700d23b5433e843f01861eec7b58f650af6037406d8bd50ae1363e7db8d53087e1d3469d81e11a7a02240e280cf1a8601a40ee8d3f01ea07946a582a901861eec7b58f651aae037406d8ed50cfa0f8c6aa84cf23162f561d591930e02171433c8d588e9b4acc3a6485f9a9634f48a582a905ea549a3a6cfb71aa6217c69f843f01ea2104658874d1815217e7db8d53087e033c6a18c1d03b6077c6588d3d1aae352c07884d910bd1d367db8d53087e033c6a184d50e9a34fc60e81db03be32c469e8d4b01e2217a3a6cfb71aa60714a5c80cf1a862f543a68d8e9f6f3edc92ac3e119613ede7db8d4b03be07940f18d3f1a76452c6ab80ed07aa0f246a68d4f0086416c92b4fb781b63edc92a54e188964af27dbcfb71a76077495dc34d1a7d49d61ee8d549f6f033c6a182f5038a3edc0a68d5709a213646aa83c71a9d3ede0678d4301b61d9c7998fb704c249567d48d469f6f033c6a182f5038a036c71e92751e5e03bc6a08d451a8e3e7e1418f9e9b57033c6a18069038a3d2c0448d3d03c2078c6d54e0b889e355a6d5c78d1a95363e17a8d4a981303cc077886b9a7e3074658474d838a07940f18d3b229649546ab432d81de51820adc1e503c636ac69d40cf865a033c6588fa11c15033e067832d03ba34fc07681e51a96363c06d80770e621e5c95d8fa10659033e19680db01aa033c5d78041008635046a6820b04aa094c372830b02b644fa196cd8f1a760cb46ac8c0919623edc435874ca7073cb46a550278bc609527dbcd3b1b1e0714658874d01da409ca70814d1ebb3b9439b807e865b54c41968c0998123eda196c32d1a76079c813818a8e9b34fc0ef8d4b1aae076c69e80db065a095412995310b8a0bcc6ac8f47089e0ab43b3874d0ff203bc7ae432d9a7e077c0ed821504260cb2813ccb11b1e03b4a8b8d592a62082c6a0804100ee1cc43af93831a960d348135383838a078c9c1914b0295545e65895172a4a0104a908d40aa4b363c43580ed038a549403b800d233d54960328d8f038a03b44358fab1e9634f415681e31a9553866aa84d11aad3ede1e88c1d1aaa34ec70582f31a7e363c6a784d517aa1da43e58d5709da112c2bc8fb729c2269a705cd8f28aa036c129821507a2353c7058d3b1a92061c6aa84d5183a34fc6ab92990af2269c773c3e10b21382e0f281e10659363e6c78d3b179e382a6c7cee71b1e382a8dcc7690f960eaa773ce0b07a2036c12c85df1a9e382ca2a8d45011607146ac844d054e307469f83e307c235546a984d501ea539a6c7cd8f0b8a177c2f18d591a9e0f6c6a682f3183a34fc607844d06aa03d4a9283a71a961f1c0f18ee52296248c6ab4d8f81b609641798c1d1a7e0f8c1ed83d107c235546a68d4f1aa62f547738d8e9c17071406d8cb12a66465c8d082591a8254ac6a282f304c646e46ac808b054e351c69d8d4905fa3ea47058d531a7e494c07881db22961c92a99ccb100ca071406d85c50bbe178c2f08d591a9e1134a998d3b03ca07840ee8d4b1a7a34fc156808901da24a43a58d4d1eda54d495dc25328aa07f495d8d44aa6b03540678baf04a246e4185815b227e3502a99c5df1ab2178c6a7844d2a6a54cc6ab55359962032406d8253041635041318d471a920b742f7831aaa67353c26c85c5038a0bcc0a687690f963d5aa98c0db1fb154be773814caa5b4a1c6a6552b9a82098c813d0271a8d54a62678d950ae21eec3e35517889a110c6a783c71aa53d767ae8d469eaf13641d54337866e3512435c2f328aa3514153808b01b6094c1058d4104b207146a4886b07a2061c6a78d55089a1354a7380f5181d21ae658886b089a545a705ccb101da352c0e280db00ca382c17988c528aa09646a08d450bc6177c6a78d59089a502c39a903a9c1732c40768d4b01ba2ebca908d4104c6351c6a490271ab20ab4a928d4f0bc646847058d450996022c6ab844f1ead409e06e80c901b61a342ef8fe70cea46848135525838a0ab422692b32a49549e0448724aa4b3a647ab808b2a4700446a283ad0b8a4682a90ccb101da036c105922d232e353c2e285df1ab2113449491411a99547ea2a808b1a89547614182da8e9b045c04481c501b61d32a8dc2f304a541de40c800720ed54660788e62aa2f178c6a75515a56634eaa89cc091961) (ReplayFast.packedGroup 6 0x34f40448125024602e40878035175e1c3435b8d5703a618446a884470c990a06016802702a61f446a5876f1a86048469e808901720a046a783c307920f446a68d53196209846a391851a7e071c6c78d56850300b401380cf02a6038407187d11a961dbc6a18069024234f404480b9021e00d41408d590b9a305c2268d4729a646140858cb11a7e354c0e38d4901861d4443782ff0eca1fe46a8821b03321c0429786530bfe102a140c02d0ede350c0a98027019e03843e88d4b024a048c5d785d50ef2351414086790cf61a3434586151a8e354c6a88261196230748af8d3e8503048c09285d5006a00cc386921f0d6e0a0433a85b105aa18b42df82968ef3048409193448c2318447e6442585fe35220a9c1210246054c212832a8c9b030c3b2922082a71dbc6a181211a7a04943d78fa71aa6356422984511a9e355c2a28d510b9a14c43268cb101de03b46a38d3f02da3554267877902a62ca2326c7af181d10963d8843b019a1dbc6a18069024234f404480b9175e030c3a88f6b0eca3ccc3fc8f651fb2356494e84571a9e173495f801706aa48dc6a68c171a8e10942ff8f3d0c991096087803500660a040cc852f081218cc21252bf88760e9a94ec1211a7a022405c843b0ede350c03480c30eca043c3ba4fd9821e11643bac7751aad3f3620584050a9614fa7d3c027005a033c07187af01c211546a947d182420cbc09183268edf3e840198252817302e414c80330ede094a3bad2211aa11dbe05c876f1ab20ab49c1476f81720a640198fd8817302d414c810f006a007c013802d0066033c6a182ab05520a741518d591a96351c6a280b929a632c49d583211a7a1dbc140927d1f96350433a8d570eea12c42058d511f4e4a749104775975e17523b7cd571a860a8c6a282ab1ab218546a885ff0552352c1908d3d053a351c067802d053202e4a698cb1004e461469f80c1021e14c4910876f0eea1cd43e883ef01770024a5840b99a860aac6ac84591aa2116c6a783591aae009c7e68d530546351414e8d470552352c06080bb0172043c01a801f005a4eac1908d3d0a6248843b787750fa20fbc1f585ff1a9a49f46a081ff0e3e01041ed8cb09f9b0aac6ac80cf08aa3f3290fc70d0c261ada8adc57708821ebc3f1880b08d21034279852f22a615b28abccb10aee11043d783c31a9a420c8a987310e7620143f1856d10d214bc20684f2a2a7075c0e68d3b294634fa6c7c06508821ebca0744e1a2ae2ebc6ab8215042e13846aa85771ab2084c6a282a70116110c3d783c307a2353465880651b1e454c2548f1f09d234ec0eb940e9b1f110c22f8d51091e363c3008357257d455e01b83bd289e544421d8d511ab2355c8ab8d430426351430083cd07a20f0c6aa8cb11a9a45c42bb8357257e21a28abcd570876455a76ac1cd1da9455e1e683d1078635546588d4d22e215dc1ab804310d248cc3ee825f0f9a35041f6820d0c0235128a5c1fd0b8a452c17982511a860f44155824d19623d1439883c91aa61ebc3a6514b8066033c1db815ea0fb0aac26c85cd243d416e221844d0892354c6a78d51012a1e1280fc2b521760b727dbcd3f1a8e352417e8f9f869a352a7b9c1d50e6a019c3d7940b1a8a1cc400688190552350c2ef91a0980b075403387af1ec63da439887350f821d7c0a681490996003400a8f5d1ab211b46a7843f107a502c2e28c049ed31ebc03c4f6383aa019c3d780030012001402081491a821da47aa919d0f96171441e8d4f0bca35647aec443055a3daa74cc0691a8a022c39888191a922f7e6a581d51a76072c5ef4c0da0d2352c1548c0d1a8a08146068fbd1a8930361578f9e90bf09840a247298af607346a7843f0e520f8c6aa9529181a18f443347298af607346a78355087e1ebc1d38f650fbe219c1f18d552a521914381885f0e52352c0458c609b570c846a24d8f8f5e117c6a8848f087a11a2648c355089a17141d387cb0e76010ca588d3f1922350c3bc8c171a8d32460218355089a17141d387cb0e761e1c8ad8d4693a3502c6a2478785623ea23bcc5c5183a32c46a182ab0f0e097c6a48d4120d246041418d4b1a8a08140b583d51a76353417a84d5049a3d8c3bc47878c6e1a546a185c51db6460415794911a8a1e1c7b986011a9a107c6a8486b889a21ac0ec81d7039a352c69d8d3f056632442e289d099230acc2268c9113a3041c3d782dd02da19f46aa84cf0aee27441d54c918b9a350c186929690d71ebc226806b054e022c06188190ea63b9439887cb10d632442e68d43233a4a5c6a082f3008201dca848d3b09b253944914c9181160a9c226806b0f5e1d4c3e588190e623242435c06b0f5e1d4c3e588190e621714648485f8f5e01ac60e83db1a7e35340e68f68866f0a9c8ab41e3a8a2350a0e2d1a11a85056e74c83a4819f3edc6a992531f6e354c3d7885f1a7e033c6a581e503c634ec8a58d5702b63e0c6aa415b90d6544a067cfb71aa61ebc0ad886b19620cdc42f8d3f019e350c03481c50552355c76a867d0192036c1a682dd1a8d0cde7db8d530f5e0cdc6a780cf1a86022405c8d3d03c2078c69d8d4b1aae004c26883cf1aa921ae7db8d530f5e033c6a1886b0112000c0068d3d03c2078c69d8d4b20b641f2435c85f1a7e3edc6a987af066e353c0678d4310d635642ee83c31a9a363c151829d1a8a))) (q (q (ReplayFast.packedGroup 6 0x8dc90b40139aae00cc0098d43005a0af4a8d80131a8600b415e81251a76075c03d8d4f09b2009c69e80b9021e02c47b7808b1b5502c60198126805b004c6a180331a9600b40588c091a8e0ac4093c5710b8a0952058cd4b016201ec6a7810f024a34ec01689230ed21f2c7aa80131a86075c26c80271a7a049c03380b900663dbca0580111a8a0eb415b85c5034e096c6ac831321da1b843818932816301ec6a7810f024a34ec01689230ed21f2c7aa80131a86075c26c8067017202c47b7940b2a4502c60138d3d02522ebc6048d47056251a42e28570805b004c6a1830f1a8e302417981251a76075c03d8d4f09b200cc12b901504a5004e03d8d4f081635642e681251a7613640138d3d017200b404580b11a8a004c1908d4a805b00b46a3807b1a9e102c6ac85cd02a601ec6a781251a76043c15782b31a8a352c17a85e51245054e0928d3b02a61ebc2b88d5305ea41a46a5440b805a351c0928d3b03ae01ec6a784d90172043c15a8fa71ea6069e0138d3d006a069a016c1251a76075c03d8d4f09b202e40878c09005a32c460e8d3f1ea6022c6a280271a7a0c847cf402d9812049469d81d700f6353c26c80271a7a02e401a8261005a17346ac8153034f022c0468d451aa2116430a81a70815054e0928d3b0172075c03d8d4f09b2043c7a9402da136512c1d6402780f6353c0928d3b017202240138d471812355c2258dc0804f054c6ac81251a76022403d8d4f0172009c01680cf056a3e9c2d880e10216354c21f8dc11aad16c60a98d59024a34ec0e7808900f6353c03380b9087611643a98d511aae1f2c1ac84d90749054e0a98d43024a34ec0e7807b1a9e02e42e6844d0b6219346a38c091822175465882f50bc2352a326c5b100f6353c0a98d43024a34ec15782b31a8a352c10282f520fa355a2d8c07b1a9e054c6a185cd024a34ec0878027005a033c2d880e30f5e03846a984511aae21546a845b180f6353c22681531a86049469d81cf0112019c05c87511e6616c46a38c17182248dc83b8cb08b63049469d81531a86175417a8d4b00f6353c22681cf0172022403387530f961d443fc874b0eda16c42e6810f006a033c1a387010ca2194c0cc867d0bfe14bc93f8cb105ba4c440668d5308163eec6a845d580f617546a745b180f6353c22681531a8617340928d3b039e022405c810f05e61c942b8c07b1a9e049469d810f004e00b406780e30f5e03846a984511aae422c6a84153806615c40a98c09124a351a0a9c5710c9a00cc0a985b08c9b01ec9d045d99e5a094a2b8c5710f5e30246a987871a8d15c62ec85df0ae201ec6a78d590bab11342d8c1251a7602240e7810f01721c922b8c07b1a9e356422681251a76073c04480670172043c01a803305e60c3c6a38c0904a651543a580df0eda0664297916708161dd20a7c4531aa501ee0928d3b0c22049469d814f0baa350c17a8d4b07a232c42d885710b8a0bcc03380b9006a007c013802d019e2ebc2f0864d1a8e1e146a983470f5e1c0436e93ab00f6097c6a085d70bba1adc6ac81291a7a02243a887f90ca617fc93e407b805a049469d814f05ea352c05c85710b8a16c41e88cb10bc2033c3268d470f0a354c3d78c891a8a0c8469e808900f519361e88cb10b6215c42e280b9181209845fb807a8bc30acc15c8d471a8a30241308c888bab178c2b845b18ae20f246a984430bba35622b8d4f91aae1ebc0928d3b03ae11042b880350b620ef426581251a7602e4087814b0baa3d4a2d8c1251a7602e4087843b08ae114c6ab8d511aa6075c04687af1ea6114c6a987af024a34ec033843b1aae075c05c84571aa2023440c873109a235541e083cf1a9a420c658414f829e355c0928d3b0876075c2298d530f5e043c05c84571aa20234392414f8bc23b9439b83d1196219346a1814f1a8e30243a6414f8066033c0a782b10b6119361e88cb10bc23b9439b87671e6602e4326874d1a8e02dc0a74007800e01da326c26110be001e00382448bc3049469d85e10c23075c6ab45e1824a34ec0878148829f049469d80670172043c01a85e105620acc1578d431a9635140ea808b029e3dac3d794f88bcb1e2c90b45e1824a34ec05c810f004e00b406780e129a6038c0838cb11a7e07240a487250bab3b9400190588b63416c6ac85e504a90c3e15880332a35053e7aa8789029e400c90b415385e6095a092c153024a356415a8d470582352c6a4816b257504962d88153024a351c1588d4300d2048469e830f011202e4705874b179e35245f08cb08b63048469e8153024a351c1578d450562350c102830f01be02e408780351eda1db413781990bfe1804297840b1aa104962d88d430066048c0928baf1a920c0c12b85e128c516c62d88261182e16fc65845b19812355c22785b1196230442dfc3d11a9d16c61878069024234f404480b91f490c3e0908281850234f20a9c1211a7a054c140c1d31aad054e0a98d4f024234f404480b907860f241e88d571a9a354c6c78cb082a70c3c6ac8281005a009c067815301c2038c3b78d43024234f405c85cd089a16c469f81c7289916c60718c1d0e3632c2187c121024a048c5d785bf061e537435b430f8b62033c3e88d4b061e0d1a2dfc5b102a61f446a5812502462ebc2ea93088b6300b401380cf02a6038407187d11a961dbc6a180690242) (ReplayFast.packedGroup 6 0x2546ac867d1aa218047a8433787da351410282a302b632c46a482371aa61ebc6a381e300ca10ec22b845b1aae35446ac833717de075c69d433781161d443ce833687db056c65883ed04be35043298d4687db08dc6a987af1a8e078c039814f019e35242eb874907da10ec22b845b1a82355c6a88d5903fe023491c82ab1e6619347af45d79a9208dc6a987af1a8e078c039814f02b632c403280cf1a8a022c1518f4f0f123ccc2f285d701c210ec3a88d570c9b2fbc90e8d3a8baf351404a888f0bae35422f2cd4501161ebc0ad8cb100ca0ad41598d591a962f7c7ae45d78bae177430f8d590c0222421f6c2371aa6351c0f1807302b632c406787490ce649cc22b867d1a9a35440f8c04303e108de6a383c903c70fb434a81e31a9e0fb434a83d51a9a0d5403d8d59089a053c0ad8cb100ca0e9c7b290690bca0b746a58d3f055e03b411b45e59a9e0fb403d8d59089a053c8348d491a960f741ea816b1aaa353469d84d506aa0bd40ea925a87db0fb46a7814f02b632c40678d530f5e10fc2f28d511f763d943ef87391a8a024c7e48d430e5219f4346846b1ab245c4155864d24e6097c6a047398bca35446a78d5307da033c39c8d430562482c2f882dc8e73053c0ad8cb11f761f0c7b682050ec60cdc6ac45e59a9e354c21f815b19621ebc1f6814f00ca004c06780951f92350c2f287291a8a0b743b18d49056635646a58bdf28163d943c483ab10ae132c17982f5208d1ca60678fd50e911a3ea058789242d19ce157951c8bcb0fb406780951f92350c6a7868d1ab2354c0ad8cb10556193412f8d410bca194e157924887db353c06f83ed0dfa425c3b18fa905ba35646a9865317a2350a329c15b19620aac326825f1a820a0c2f2c5e51a8919360ad8cb10f5e1c6a247d4551e520a521f6c0df24da2fc20a7c14f1a861d8c6ac85cd1a9e053c6a187631ab20aac1e483c31aa6353432680cf00e61d246a2815b1962010c6a987af029e350c22183ed012a03841598e9900f10fb66a984430f5e056c6588d51091e0d5c30083ed17aa1f3a326c4571aae354404685bf878635340ad8cb122a6363a113c25f03fe01047d882270f061ce20a7c2b1029e3ea46a9414f8b8a46846a280cf0b7e3564158920b029e353c0ad8cb10bcb21ac6ab45bf8562482c06980710d1a3f9c80f94e90c4e19c20a7c2b102b632c42ec814e8493092423dc0412a05069e78f825482b716fc0d38d4723322f3c69d83e11aa6307469f87af1816004621f81c909aa056c00894e6834f307469f94f1034e11ec6ac41a787c2354c60e8d3f019e0f440d38d4f22be354223dc3db1a9a0f846a98c1d1a7e0f443948d56834f116415a94d282b7072426a815a805b10fc7fd40079a9e350c14e806b0f5e10ec00980cf08f6356422c8d511aae02341ac802d0ea220647b58f330e623d941d294fb099e0bcc6aa80072a2500b60e681d71a7e34ec60e81a7196200b44ae45e1858a355c0fe806b0f5e10ec10582131a823514846925c8bb3176422d84e189c2409a2ecc5b1019e482a2eac7af057a0adc15f8d4b1a8a35640ea808b1eb916c694b810b1aa6096e6a482f306060bf469d8c051a95054e398879704b6352c2d88d3b060605ac0a981cb1a7d16c6398879704b6352c3af80cd175e07540a982f3060a0be40a684cb09aa3d020a9c0e30196054c92991632575096e06582fd04b63acc0fe94fd1a8915c602080e3296201dc69f8263020e351a205c26118123f021d6c73b289e132c8ad8d56838b11341508c09038a351404583ad1a86305c38d43ad9aaa3e3c9488d4b060634ec26a81d529cd07161508c09038a468460b8d42861f168c2e142379a8a072ca0541c58e36071203dc40b0bba353c2e2807b020a32c411b8d471a920c3c1d68d4304c24034a708d56881701ec11b8d4708aa1a2c6a4830f019634fc33c870107ba35541e483d51a9e35346ab94e1039a15e4a9443ad8196177c7db825880f71154067840b24ea352411b8d47075a0f84658829d00d20c3c69f8c0908aa033c27b83d51a9a010c2b8834d1a964934070807b0122071c69e407b88aa033c0708c2700f63d2a2b8c2c11f3d0eb622a80cf075a350c1309254861f11540678c1d021232c418782610817350c1d6c2bf0bbe482a187c10918121a2c22a83ad0ae2351439887970816350c15f830e8ae3307420fc07f1961102e7a28f4f1e5e17140b58d3b05ea352c16086750bfe3ff21d6cc1d196204243458455019e024c15d87991fbe01cc69d8d4f030a355426a807f1fae25746a88cd70c2a171420f952c861f033c03885df19ca465c33a8d451a8217fc89e4237846e177c6a183e1196217141ea8d4d00863e648348d3f1a9652c41548731181a3d14a2c8d40846f0ad4085868b08aa033c347920b1a863e648348d3f1a960b6c0e582a90c4e0f841ea8cb11a9a03b40218079181a350414a825f0e9201bc3c641a7899e45720a9c0651d6619cc6a28d4101160a940208f4a82530ac42ec41258f2e18dc06782bd0252351430081251a9e178c9168d41227a351c12a802f09c21e146a941298ebe5154179830d1cbe34ea093c627052d049622483590f8204942e283a6824b180415e879704aa07f413740b983b2355a058c1cd231d01ee04a8d51088a4af2009c07b1a9e3f74009402d8f961cec03f40278116)) (q (ReplayFast.packedGroup 6 0x56405c8075000e056c658814f1a8616c43718152829f001c05c81071a7e01d40aa8d4f1aae07340858d53088213946aa857d02b632c4940814f01c601940e583b7137a2b34467823b1031072e00380b9020e34fc0858d5300ea05546a784e51aaa15f49408d57029e132c071815b196201948ab8d51016208f4121898682ab053c3e080070172041c69f810b1aa601d426580e302b632c421f919312ba0eac6ac8d510b8a51cc6a282a317d21f120a9c14f0f82001c05c80750996032c0ad8cb1175e16c42e2922509ce353ca8283aa829f01d4003815b196202e40a78d430b621b8c39880e3018e03140098baf0ae2420c6a08d4d1e52082c185913e829f1cc400380b90216354c03a84cb01c6056c658812504be35046a490831a9a49cc6a283c30546353c21f8bef0f89049600380e302b6107a05cc0750172353c6ab84e51aaa056c6588d4702a6350c130800701c6102c3ef81251aa611042bb846908de0f0c8b8867f1a9a35446ac82810bba0eb2092d2bd0173351c0a98d43053a056c658826100ea132c09287310f823d140a780b9048e005c1d4414f82b6053c003412582b632c46a3812502a701d400380cb175e05640a98d4f09ce13a4912415380ea05646a3800701c6032c0ad8cb102a61cc4a308f7482a701d40ac8d470996001c07180cb02b632c43e08d4902e623146aa8d4104c651840a985c5075611342ef8d5880eb004c067815f236a05546a380751a9e004c067815f000e038c0ad8cb104c201fca5f873082ab004c067815f02aa10946a54155800e041c69f80751a9e004c067815f02aa0bcc07180cd0196056c6588065039608dc6a182a920ae350415b85c50b9a3564346942305f63534a5b90831aa21cd466b89d085f717042fe83d906323b7215bc00701c6056c65882a920ae35040838d3f039601944948d4d24e61a3c6a242378026033c7d0815e80eb519400980cf02be0554179800701c603340ad8cb1175e01d46a99163021634fc0c98d4706060bfc18382fb1a86352c9fa8261053a072c2e28c2080eb004c067815f000e03340ad8baf00ea356411b8d47020e064c18382fb258d01d603a82371a8d01d60ad8cb11aaa004c067815f000e038c06680c7018a2ebc0838d3f032615f418382fb00ea4fd41b48731229600e401d8078846f056c22f8007058a053ea51810c800f001c8a98d56824b350c1308c0900fd001e11b8d5303c6001c6a78073029e04946a1829d02b632c41308c09019e0adc6a283371a9a010c1408e6317ee1cc4046800f0b8a3d144028d51289e091422b91551a960bd46a48d3b02d60ccca7f4337800e0b461e18d4e856f078c0a781251a860a740ad8cb1181201940458f6b02b632c40a781250816350a140c0431f6108de00392bc83c7355c220844f00f6354a05cc5cd00f5001e0038d53017201ee03d8d588173056c658814f024a350c14e826118121c6a003c39f029e04946a1829d02b632c41308c09019e301c003843f1ab202e46a28093057603840378d3b0c2221e40e240b9824a350c0ad8cb1029e09846038d59073e001c05c8d4b0582078c3088d3b20a6024414041e3824a350c045843f02b632c40a7829d04c230240e2c0651f4902e60928d43011610fc0ad8cb1029e0a741308c0900ca02e47d24125824a0afc6ac814f038a354c15b8d4501160af46a5829901a230240ad8cb107da350411b81e30b7e353a0f1c4431812056c65882d10b8a4a440f1820b00e2056c65880130076010c01c8d4d070e08d2168c67f066e0b4211bc14f024a0a6415b8d45038a354c04585bf1a9e08dc27045bf8b7e355a270cd4d02b632c40a78d491812049414c82bf1ab20adc6a283ed1a8207146a9844300ca0e7c1aa83e509c24a441818d3b0baa3d9495983a489c3056c65880650b8a20f40b98f650baa34ea0e2c125056e351415f8d590532053c604815b19620fb46a084e11a920f241ee83d51a9e35546a68c910389138615b8d4501160af46a582bf1ab20a64604815b19620f241ea8d4f1a9a113402180b91cc50fb6020826304023ef403b423782b632c41318d41041645020f1d1af1cc50496038814f1812056c6588065019e078c6a98f5b1aa2023411b8d4f024a11141ac826300f635046a48d59232e3e3c4628303054217146a58d3b03aa3d9a11bc1e329f104966ab8445011a078c6a9814f1812056c658807b1ab20a8409287211cc6171402091971a8104960ad8cb103b2352c0928fb883c7053c0ad8cb103c6353c21f82370b8a177c6ac82a10cfe0cdc16882631a82352441d8f8f0ca2352c3818d5685a330240ad8cb11f62002441e87c90f460b4219bc67f087e056c6588c090e621cec3e087e30c9d08de0f18d4f029e033c12a85e12415078e2f184e10bc6033c22d920a829f056c6588d4703c608dc6a9814f1a860ac42f185d8829f08dc6a98d4703c601cc0678337029e110c21e8d591aa20ad404a80e0829f351c0a787631ab1053e6a3814f07da351415182371aa61ebc0ad8cb100ca175c0458f6b0f12485c179875310160cdc6a481e300e6004c06785e51aa2025407082b31a960bd469d815f02e6132c6aa8fb51aad17961f68d45054608dc6a987af02b632c403285d701161d443ce91588baf0cdc1f68d45040a35246a381e300e6053c06780bf17be0acc070876305ba) (q (ReplayFast.packedGroup 6 0x1341aa812f087e1d543e0875f0e322064016884b04820b8c19847c58a2650aa1c5c38b0f7f376c05147b185d20c948d0924e8f5f4d0c87b47a38bf22a323ccc6c90c7a4c5c98d478da806057a08dd45d0236130a3c5c38509811e1e31989e88f0b4fc44be45138aa614a428943718b2e0dc23bcc45500f51dd61bd935f267616da0f9c1f320fd1dbe2cf86470ba51db6190861e890b18ec24292028ecf187430b82bb0cf11d8e8f086808ea318f40e5474f8aaa1302136c08b04d91d3631e92d92526174a39cd45504b20af4192431384fe08720d3c313062a0af40d34729a5ca206a392c59704a5051e1b981468deb1a5437a89dd0e4a17e44f247258be61ae42ba89e70b2e028c39089db084f119421382528e43189476546f593da1b8e27f89dc861f188c1874695859a257a347c4a921b11a26423867390560dc2336c43f08d50dfe024837f0f7e026a32dc5950d32475c30c465389fa4522328c231046a18b47cd464f9d564082326c43f108118460e481ec8bcb1a2437f45e18bbe51022ecc6dd0cda1c3a2ebcd250822348a05fc63b212902de28087f50fee1f043bd83a5017e02dc0f645d5889615e426783a5296614022dfc7c30e660e9405b80788b6313cc1f28451080515c64988f712961159e80c8f37201113b6089875689d3111c8b044e780b6015c0e044e580ca098414e8f4a897f0dec25f44e18b22114c27644258e9e4c24192441f96aa2dda205c4fd25590fb62d780c087770eec1f68ced04be37ea1f6c26304ba33aa1ddcdf919d209846fb43ad8c4e09e414a436f88ca1a0219bc36f08110c2e32b871084cb1bb41668264860f195441f42b78cb640a2129c37b0b6d091e15b82470d8a1b1c35f8fa304a61c42182c4ab077613c217dc05b00a6063a123c247056f1b0453e4247848e0adc53842d18c660a5a15bc66d0cde1b1c90788f311e24eb482883b70a2213b40f290531d76096e0fd907e84a70cf455d42478d861b1c9b08ac6848b11f477042438ab62d2a11dcb290abe2d4211bcb5316562d920f1d2df0c31072e2cb9414838b0fa49e791be82b71284a4241558c721a020a9c38b28d5053e31885c28293126c2b34129822e3e72092c37307ce2bda086c62729220a4431b91ec819f189c13c861c81830fe482040bd8c66439a03dc2c1230501d607e80572445004e07a9054801f01644dc40098ce219e422c861c800f18948434005801e0bcc0098d4300ea34ec002800700123ca46a095012a1500260ad8009000a01ec003400f82b600240028007001e01ee6a3810d054201ea007c0131a86001403a8d3b000e02f46a5800f1a8a54046a0820b0251003e05e8d4b0026350c00780751a76056c658800701c6084c1908d3d1f5600ec0208d41050608ba05ec0070216354c0098d43001e01d469d815b1962001406080bd01c60ab47b18d5900ee1cc47b98e128027352403a8d3b02b632c4004800701c6004c6a08041000a0aa46a582a31a8a003c05c82f31f56317205cc31b0dea062a009c005053a351c1518d450556004c6ac400f800a056c658800f1a860a7415582a304be351c6ac8d451a82004e346828305b1003e00280c1000e03140ad8cb1019e003c6a5829f2a1a351c6a9825b029d003e00280c1002500260028007020e46646a3400583c6003c0048d43000a004e79680751a76001c07180cb02b632c412c8f2b1a82098c6a3810b020e178c6a98d3f1a9e54544204005800a0494398879700ea34ec0e78d3d001e00246a180b902a6351c1908d4529ea0804a7e4005801e00246a180b900ea34ec00380e302b632c40328f4b000a01043928d4105e60522004c00f00ea34ec05c86110012004c003415380ea34ec00381071a7e0724009c0e302b607146584009801e01d469d800701c6056c658806504c2351c08581071aa634fc0e480b910323dac3988f652106004c6a68009000a1c9411f883d05a102e6045808918c1004e00380e302b601e4658400f80ea34ec00380e302b632c40328d4b03aa003c6a380131a860bd482b80b91a81004e0078d470026352c0a7c15b19623ca46a08041000e01d469d810b1aa60754071806528aa3514a0587351ed1003e009815b1962003c131826102a635041058d42801f001c071815b196201d469d8d4b03aa003c71e8d42801f004c0ad8cb1001e01046a081498416001c0658252801f01d469d8d4b03aa056c6588065000e038c7a580131a9601d469d80070196022c001800f1a8a05246a0820d02a6053c3988f4502aa23146a1415585ea09120a9c0070196056c658826104a6350a0a7c00701c6056c03b8cb08293004c03a8d3b1a96056c65882630292350c17a88828293547c009cd4b0292350c009800d00060bcc03a8d3b03aa001c071815b1962467c03c401380ea34ec0ea800701c6032c0ad8cb100ca20647b587311eca054c0a780131a8e353414082631a8248b48cb8d4f0b8a00b20a9c0071aa6458c08592771a7d004e03a8d3b03aa056c6588065000e038c40c8731018e03140098baf08be053c6a3810d1a920be4182815320d635020a9c20b227d053e0ad825b1961052617980751a76352c0ea800701c6056c65880651c7a415c1308d411a8e02e605c88190e4a1cc482140b9800e01d469d80e302b632c4045800d1a8a05249398ee51a9a1cdc841407580ea) (ReplayFast.packedGroup 6 0x144ca0e8f0e81ab035406cc52d1db9035606b85fb018e0b742f980d500e201bc1a38893112a17cc2fd80d701aa0d1c44980d90cf2031c16e82cf11ee220431e88891cad0b3e2f985fb01ae03541a3889301b219e406382dd06660b3a449c07111f225644a98893066644aa44ac8fd112a0b348f342cf80e601c40368e491cda399468a8e2d059a0b2c167871a9a47198c99c4cfb84c633ea676c27f065533ae31390db21c123be36286c711dd33a6036925899cb0f9c75845a787ea169c3414ac78aae1322506c639140b2b1c340430b867a0c2a500ca01141a13ec5024cb1882220e2594d3b9165229c2648cc911b0603dc6bc4c9181d203ac7284c8989aa2fa2469c1d709b254bc4694c5d81ee3172630c087011a35a262ec0f51c052cc62bd8b30984f11341d54c219d4619fc72d4c1d887a10442348f810135305e2a784c8981b0d546064c11a78e4b8a607c4d509a239724e9c63913a53036035844d1ecd302e25b85d498134c747f44c079b9236d42be8dca980b1adc5fbc4b1095e00e25f8ce930cfe394a122c63304892fbe27d84ff134d2fa622691b902992f86221867f08dd261e2d189870ecd1de6389858d0ef2162a5efc6c322dd2f56067845921692f4602b8234979f4dfc16294da975f0814151826e96ef189c2d782770c312dce03b8841007e00125b3c2791fe112f625e8b7296cb1164a164b5381123eb25a8c4d10e952cc621e80f501623f6a594ca890aca298a56dcb3116d92b1e2078602957712a42774a9f88864bda54ec44d12512a56045829b1ed512ce37e84b2951b09e443d4a83868650120a9c52302a51c26364855d0e1129a69d7931094b31194342438d871a0c3a523c31b0319274622c8402937b023c14749878cce421a4bec4a12225249616e828e92472c4c8c341a78d66069a154c2a9054a389248cc3e10d2d048e091950e8da72b0c3698ada827f2d545b34137826e04fc01c4773838e1dca3bcc1090ef11dbe364876e8ec71c843b148f3853a450a478c1c71c4515c6021857091a7112c7ab401181ea0042468c6cb2709231635e91789123022ca3f488f8a8e4daa441c62126b1007e019801e90f318bc84040198b660062435c40f2a0d096e245825a90af10fc81548558aea091a426c0e52089210601e946e9077143c8fd47f98a5252623fac45120951f4622c89188f9f133c6ca42078c42081a00ec03100391b3e37486ce8f8b1b7c83147bf8c4251c228bc08728b500961b38516803f007c973401d803a00923d7c621276d1b3e36086ce8f4717fc8394787846208d410691cc8f0b016c788477381ce07b23a5c1cf28cd01d614580748c7f15442c9457f8576185485745138d5a4a2224cc1d90e06471a1f7c3e107b6376a1c5c2bd04b107a61bd84ff2911051e289849914b20fbc546838b03d22a740a38a9f03d60dcc1bd8a4708fe1efa2b9c651052d12660f48a9d0d7a155c3e24463827a148c87544278afe14cc22f83e708610fbe0f485f715390e2e2898a83028e2a7c27e84ff0ee509061a78ef083d309040f493d88483051c54f851315060e2c52c84ff0482117c2328a470de2216c0518a8d028e2a7c2898a830716296427f87ae8483051c54f851315060e2c52c84ff0f0907ae97f86f083d3144c54183ef084e07a423181eb0481118e2898a83028e2a7c1c58a5909fe3c64430872b0fa1109e2898a83028e2a7c1c58a5909fe0fbc24c8a471e32218c40b8861104e1b0c231863f0f0e15fc4f4844b015a174434e934a87df051c54f851315060e2c52c84ff1e32218c40b885b29ae291c3fa8373071a43dc546424191a2234c06187bb0e961f347b58f6504820fbc1b98147153e144c541838b14b213fc78c88610e561fd424c8a4701460d3c2138dda89333c64430872b08ca1e8a1f7c147153e144c541838b14b213fc78c8861104e216c3f387d5103a3bbc7c284b90d3a12642db83ef151a20d452383a5071a490c2b98e9a8483051c54f851315060e2c52c84ff1e32216c3f3851914d20904a6a8eef0ab604b41b98a770f9e1fd62898a83028e2a7c1c58a5909fe3c64431881729ae291c2c1845f1bb627a23e8c2cb0c821a0a3e7c1e724950e2e1c58f0714d10e2e0a38a9f0a262a0c27e86c50dd62184431872b102e0e2c52387ad88ca160c3d1c34f0d090e2e0a38a9f0d8a144c54184fd028e2a7c3758863102e144c541838b0b0627a40f394c88717144c22f838a884f117c3424147828e17ec54e4147828e29a428986b90ec6291c2f98a951506109c52c87a30b2e1c2c99d8252884f144c54186b90ec6291c232814714d217cc54a80a3084e0dac2908631151a165c4be82cd0d0a2114426881d102e16dc2bf83730ab6442453b41478a261ae43b18a470be62a542138a830bf617e454e8a8d08ca25f42cb82cd0d0a211440e91910b6e051c52c47a98c5a0daa3b1d4cd0145137e3d682f6884f17ec2fc85f3152a2a744be82cd0a262a0c26f8a690d722a342cb80a31e0e2964a668427148d137e26f8a470a262a0c27c8a590bf217cc2fd8a8d152a2a744be859708ca0b3434288452732207486444df8a262a0c27c842114b113762ab92a8893b18f43b1433185560932120ca5914d212543628513150613fc46888d30dde3ddc42d885910c607ac0f487e70f521fbc40b94d51dde137c26e849d0afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec46b04af780322792238c90d08e22bda0edc1db1a853d9e316907080c302a40304d4786820cfc6a34a478a5207dc2a98a4692a70dcc4a94f638a9a43bc05388889ebf10845c48f5b948647745394f579a7e424a7a9cf0521f63fe48d84f518c76234255ac51115693d2e31d911a948f291c89d81bc92ab191c88d494f92aa42ac4a742dfa596051a145c28b05bd3d0e28887789e8309d410e4ab589524dda559c6dd11311ffe55987ff15692ace27f84fd15653cfe51684ff144d3cf627f84fb14c53cee28c93769e6f1ab43bc4f33950a13fc52d4b7d8c762df2597cfd728bd1e2e29184c30a461e2c09b4b279e0a53545974adb964e2b6a797c33312d93cb602d81ba9e57079438947ff89f62af2287c50f09fe1ffa794cd450506538a78fd0730a81055e1db815725312c1e95a8b069e330d048284eb38d8e4df2599c6b11d6635a211dc23b0aba2cca58fcb1f09fe2dc2566d37b14ad2ade56684ff156d2ae656784ff1571126622784989583016c01c48979582225a788cf8514f13bcea88870e9de321ec8128669080509568d082549dc3015c02d81c29dbf2d8c0e14ecb85d244e275dd07926b64de275ac00910f50b6e06d80c905b52c5e06f83bc84ab2c5c12a4bef8196037c248455597de1552759c139098d3ab635d85a322e92bbe27f84fb15dd078e8d081e2962f0ac4148492d826a4342287cb1709fa2c3a0adc50f02b51fc6243847501c1147e2a786bd027a07dc28f8ac70b2641d47d981c28e172914533870b14ad1f6624a855f0fe244643ec812d028624b256dcadb169d3aae35e84a30d6d3a9e23c848d01c12c4629e86fb0d6d0c560c2816d06292c1e5838b108aab265c27e899886870d0c070439986720e62260c33b064d0e6619d80e0871315541cc84c309820e2409b43998aaa129469f813707321322751c29117a20a4a74dc1191e7d017602e84c29d331b042ae8ef29d0b414c0c84d2f87ce1faa541c5d9150634ba736cac11d59397e0fd807a9a5f14a4a6f8d411a5d22662a388989cbb154c29490a929be350241dc3b710753926197865a9c7b2fc47454e238aae41924bec637274907062ac81c08a1314244be4e13890618fa705c0ad0ab206fa6fdc6372681254e2ac89528ccb199433380e09bf30a4c6d88bd081af1ea435e855701ad37dea3687109afb206c40790949a5f525c07047798ef21c3a65ecdf7197a10442078d7c997b39c420a8d808baf175c697840f082a32f26fbcd831d0a104c7394dc9827a155c0fb851f0386164c7d98ac69b831b543bc93749b7b09dc30e44f583ca13d26dac291052a301607e82dc8037006c6024bf780362fda3bcc01b0ef1304600d8c108f0b006c3c24137803604da327c01b0c9d36ae00d9210856f006c15b4d9580363d6a007c01b001d363e00d910480f7006c03d44e38036138a6bcc01b276535a600d90c69ac3006c9e24d59803642ea6abc01b27c5355600d930096c7006c5b14d53803645924dcc01b13710bb600d82ec9aa3006c9684d4f80364eaa6a6c01b23dd352e00d92008e93006c3a44d49803645526a3c01b22e5351600d8fca9a87006c84c41f9803607e2070c01b01c1350600d8eba8073006c01c4d3f80363ad269ec6570e1d34ee32b90b50d561c3a692c831105134561668a5899f3068c9ae4ce9915242d265ccedf0e421f920e0c01b015a44c46ed8af71d4e070234dc269058a47c20f4c37b03d21a6434d91df0b6d25668c890ce92a702b457b81c107ce4dca486c633015a0a5247ec72b29161a0a47cc2d701fa06fa47bc3e9220123be1bd83e927e64402472c03326e1237e8c8932a91af09e495580ce919b243456548c38d6a2b2a060d0d90d62152c1fc80c10642150245cc5470cae188485e870e91671adc454c01b1d55226600d91c30ef21c3a44ac663107d224e19f866b0e21223602180ed19f1222600d92a3219a09d45fb48818cc6481a43ec2fd28a91cb608392d28baf175c65c44bb9cfe38dc2e68e92874313f4a3c42d184ba2e5a167c23f0e59035e88380a281ab189c30c40718a9243ca037c43f0749018e2978402803701bc031801a80df536406a801b00e201bc18c85fc818f1b0c06340738c72051a038c01b00e2035418c88de80e301bc00d88cd26da216c42c8831162622640158f4305d2051c89c88e480df17c443e888d01aa006c18c88df0be2235c037801b0dca01cc038941311721b143768ec910b218dc58985e70b52051c8888f4311c901be43e85f1111a01c400d86e500e601bc19794930d66179c31b86b5059e17c406a831911be235c45c86c51d91031e31c8ec880db0f7434b401b803612ec46b82cd10f900a605682d0803712ec43e94351152035406b80c700e601c403782dd063614b42f9801b119a08fc6de84d51c51006e038806d003600a46878e2b04be0e82059c0b300f1160e79d874a89773f9406a42cf80e601bc28c92da81ab0b3c06a88b2859f148c09e8ce881ab035446f84bb118614a416744bb897615d4031d4131e86018a25dd43509fe01bc0369149092a216c3f384bb025a24b424a84ff2292216c3f384bb1dde01340968863102e132c037806d1112160c440949b0e663cd40c4904f025e04440898d61035636ca444c8ef1eed2206039806f00da337426c8d18859f01bc03681f703210356038806f01aa) (ReplayFast.packedGroup 6 0x1bb442d8831103a0df231ac5590c6918262ac94c2894312843a7437d8b322a84172cf7323890b7e05182298a2a1e0a0aac1551df201b20aac0a30d8e05540368f070dda216c41887fd05be08a415385ed159a167c17284ff14e2125c1f493c910a64e2c30442e594a20fa48f985f71e650b7e51d84ff148108a636386ed10b6207411484ff296a29fa114c6c70dda216c41888b114aa16645508ec7009e0ddc8bb822914a105560aa80a284530fa44fa82268403125c7828f8527920fa4299804d0226074c9b3415582aa3adc430882705ca080452485ed0eb50806172820102aa1aec75b885916262184413885b0fce01b436386e90a3217b4153831b06f2125c7c283e904523a1c54b833708123a9416f82e127d90de653a897507ea29e2172c5f702a908060aa806d1e0e1b1c7af8a3b27be29441f482010bd2295a100cf07116e3adc42d88310b3e25543048a5f04d21f148788f19141a35140dc91cc82ab01b47838eb710b2132c36386e90cc23e747af81550b8a0c6c1008a43115a22bc4b78599253e3b148bb8519076e0df41bc8221147e39fc1d484970f861a84172871c840325645b48a7e82ab3adc431881710c21cac41386c70402290c5228aff253e0554762420192b2080453f834f29ad198603686e906362bdc2f88ae112de29144aa823f0a3229343308e3695c31b1c4ac8ae1151625e494b823f0a3238da57bc6e906363c1c75b8861104e14642f88f5b14ae1dbc71b8a5f0cc3096436f866095c3476475b885b0ffa1f9c36389591516255454986df0f8a45dc78c866114e62d8c2718f05279202849e84add8c6236ea506c6310f8a3c6436f866111aa08b411586bb1a8a2d8c0708d55014216949f681bb06460a4a46ad0331a8a523407042a78c62432a113d0ab0432427c15393d480db089c03688d51f4a2bda46ad39d0c91223657084fd15b91e0e0fb8e12844f089c79e87830d8e1ba4523812d0dda216c3f389df29aa27723c1c06d044e1d763189212844f089c7a58f3d00da028c1bac62f06ea1a6c2f692f31cba25ea1baca8514d6296c24a90c2844f028c7a58f3d00da1ba418d85ed0d8e3d7c376885b0fce3dd4a6a812d1dde218c40b88611efa089c10f8375150a236c54b897f1ec63abc53c834f28710dd636386ed10c2209c3ad822986ea167c114475b948a0fd44b743758dda2184395885b10622834114cb691501089e3638f5f0dda216c3f38f751dde53540268373092a18c435d85b30b861ac42ca86ab10a60dd472182e30eba089c3c182291c410dd63f386c7092a535442982e5025d089e31885c30b2a16cc1ee83e306ea345c70e8e2f044e39ca1bac6c71ebe16cc376885b06ea1d6c5318b6914791d6e3f386c7092a5354429804d05ca0b8c097875d0eb61e0c39b822919e2453c70f43758fce1b1c46a8a8511b629ac46c8a49152e25fc24a912706ea08fc429812d19ee38d417282e31ec6103c446919b14f13dd65318a3d16d229aa7afca5314762da452d4f5b92e208fc52b4f4b8bee01b279ed39d00d9397622f93f096d311947d6406d9ebe01b457bc6490f3f13dc0fb91168c933cf452784fd14a501b67af864900da1b1c376885b0fce2954532870b8dd253540968a468c9301b47af86c70dda216c3748649148e04b457b94d90d8e4a7c2cc86ed10b620c47ba8f81235a3d2c37688610e56216c41887e729aa28ec52f8a0d1cba3e9c52b406d9ebe1b1c376885b0fce01b43858a8f14fe299452a8fad1dde2bdc22f846506e6376c521470b80da3d7c5328a5514fe1b1c376885b0fce5354096849511961ff4051862d1ec6430c7ad406d9ebe1b1c376885b10621f9c42c8599253e3b148558373009e087c324806d15ee3e042388b691f5a119451d88ad092a0de4a6a93db0d4101b67af86c70dda216c3248ec5043e4a7c0278373106242ac2cc88590ffa1f9c4308af708e22da4036849512b20de4a6a86a1115a4f6a036c62d0b32209c36386e9147617c418d879f0e1608fc2e9863700da491c8ee8a5080db18b463f811900d93d7e7d58fb309ee1b1c376885b0ffa04f42ab84c906e62a845328f5f14fd3eae7d58fb38dd23ec609e8a469f573eac53f8a650d8e1bb442d87fd1ebd3eb6120916a9f571b1c9c4929e9f4f0cfca024fa58aa6118a7d1ca2f28ea28e27d0c37b11ed341e1f183cd07b2341c72694091c953e7e014872d12193e06375885b106227ac7c08a5a9f3b1b1c375885b1062296c5478f8192b23dd45244f71a52e510434b4139828204e46b449b99bb626e405e4b6994a62564520479f92e225644b746499ee2293a16fc2df218a2a92100d16b018e11945b441558c92292431c8bdf02aa1744100826b0f3e215a7bbc5531e851e7e3e5879e9eeb3b142cc929f1ee7087c1b984709ee320c47628599253e464410f8373147a11c400c46498b3e1924a1b4f6f9a7e09d491e469b97be1a6c063493d81ca24f27a1c6df1e853db636f87789113478c44441e989fe07a265cc55919712f8607b8be08da71b143694f6981ea3da2326c0ed0c9931862a690ee803f00d400f430981123182091c3090245139607784e4953f0a8454f493d809224f2403c1d3100d03ce07994ae802707340094d79889654a2124c25f04911c6e9d88d7885570aac38d4f69887e40b236cc2612019009636c80249ac3)) (q (ReplayFast.packedGroup 6 0x100a086c27902190bb635e82ec870f4e2490143758d7a155c87f430b8c762812176c62722290bae522837b14ad0a9e0bd84c8829f0ffc83941398dd217f2095c5ed05d604ac1c891cb027104ae1758aff029e0bac57f903500560a9c27b812b0bee2d04019819f137e4d7419783750dda2164589815d1616143c888814682bb1b9c0ae84ad09dd0a9e1758aff206a0a9c19e93270b4a0e5467942a785d62bfc153814f829e1ac481a82e919e63e5c6b442a795fe0bac81a85f71682067c1b9802b02560a9c17486f110b61f9c4db849309724c62175c2eb07220c3c18542eb82560bac18780a285d704ac0518aff09c204ac17682eb141a531419e8b3285d70bac50042ed95fe138437086bb072a0e1ca6282ed0b461adc24985f705b20f6431185c306e604ac378885b0fce1ec450691a109720e8c41a47b189c233e457f44e18256028c2fb839509c204ac57f88b714011386311812b0bee0dcc57f86bb0de22c0c9238b68861704ac051425b8dc20c2a095c12b15fe2d8496b8bf68257096c8d68aff25ae04aa12dcb6119e22bfc27b825b0d9e1bb41748b1f13dd096e0fb801d02b213843d8825b073133ce053813b262933c65b0855315fe1aec8818cf08257154c0fb812b1682053c6b4813b19e52d0631882e9072a35346b48b411e8104ae174819f026a054475e812a983b03ac60e4cf185d233c2679c1bd0386067c0538d6899e327bc3788b1f90b22c4c42d883113d244e44f348b785d2168c35d8ead116e168c18794c50c460ba458f82131341335631b943097ef1b845bec33d1bed0bae75685a3298a1aec17584a896e30cf43d842eb85d635322d2c2751aae26fc2d2814e834f1ac40d345c387b6170a0c6c15903192cce13f89be9343093c3854835906a268257fc06d00561ba418d875b15fe257a4dfc395070e355a4d8c5a31666348a4ccc9bf08ca264a4c4c27f1aa520d642d87e7131220d44cc8f8513612da642d87e71312216c3f393c3106a25fa09cc557029e04e466a4b618c46484a5adcf1114b52d566a79486906b2184395885b0faa20d2595d073299d262e2f6897a931326247c2898a906b20d41b783e716552d068d0824f1b692cce2ee84f321b92cae31b90dc963f0c4c6a64b15a342429a581c5a30c4617dc1ec83db05b20e8c8d081e3049e3ad257fc30f0bee0f6c16c894a924b03249f7421d843a1ada068c093011e03140688924843b087469f4345a98a19a21a1c34506852bde5f7931095e70fcc0704ae19afa4712334c66b0cd20382145c0570515235631688d4959b167c55dc63907d2447255bc62123490fd61f491f31a4a0fd2555c49509f245fa52acd410b2528ce5198afc9383095ca2a8217040d15562aa89c1135a13e44d14a3389f22bca514cb1506f62bf2254c4a9268d10de90d84368ef314a43bc4a0d9de20d84812447386f611ca4fac373239d01c61c9807092d7186430d85ad080525a61fe86690c2d25968ca931f2249255636186c7156d254e3128ec0929349a4323941710e122c619294e3068d182e2d788a90c16024c3504543a3c62fdc29f44af8346153425784010a851c1e06f932c8c2712ac9c6460d8196033433c460b8ce222a4309860d01a222c226fc6cd0e0e137c439423b8476182a497c367075e1d9a48dcaf506662aaa487cf8716b5232e487891b129213e449744f58d5e1ad427a44bf892e12fa24ec6c9093922de7e98c10916316b43508ee30cf122be1fb9040915718e45be423b84762d842ad8b408c1708ec5b8441f8c161bba09fcb55083e04fc2ad8b4c85eb374473382f51c6921ee20885cd16050aae12f82aa8eb751542f0887a8e9f25a44b28961271e25aa385c0090c311a8630c861b012a22a21d1c6a1074633cc1308e1a8d4338ac67d8e148d3747d48e24689807e00f400242439a0234dc3008d30846f090c59a8b750aca08da121cb2b048608da330c109092118d66eb8dd10cfe370a315c68906dd1456373851502b22aea1cbd3fd072e2cca1bcd3810dd90dd636186c1163d080636286c11e1101b6036820114650b9631d864715a50806172820100da1d744ec42e580da08041728375145e276433086c1277614543508a3886eb46b451783751eee3e8c513837b14490dd61ba885b27761bb21bac7e7144e1c2c51442e584021ba47838fb084030b941bc82010c5e01b40518a2d06ea289c8bb92fd14550dd679f93e906e90b961bc806d1e7e0b921bcc42104010b96100806d0de2216c418881d145e028c2cc82e5240508061bc806d1e7e01b4378885b0ffa1f9c05183790c5618d44558a25144e3d8c1008a2a8c6b028c0968a271e0a0a9c515462b80da0de45178a27145a07a4512437980da3c1c4ec87a9145228b45128a35171211941d08a2a8453151c2c6415b8a9a068ca13406d80da051a0aac4fb12b101b6036815b0c6a05520adc0a302aa01b4315815b045245dc930874f0eb61a6c1bc93d6915b3c147c28783825a254a1bcc6c70dda18cc430882725fa17b41bc475b8c662a1497e8a788e9f296c34d85ed14ad1a862a886331d8252747b6462b82aa01b411491770d8e1bb43308f070ab218cc42c8b13151e1a84465910b0a2a3db4549422982aa4fa411442df8126023c14a422980da055416f806d02aa1b1c33082291e0e18ac8bb86a194aa29fc97e8a728cc3) (ReplayFast.packedGroup 6 0x38d40718469081a12a2001c0650fbe1f6c39a8013000601e2254c4f31a6238d40718c4508de2f8433e8e3b0bba4854a2784a90c1936161e08e368107020c6fe810119ee00f46988e3501c62134399873f013610546bec3c31c5d307667b803d1a62307471a4083810e34c471a8e39088235f404180129afb34c471a80e30e621f6c23484151c5e0f148228cf6810701940418cf682e305c46df4d3181c603fc0828d7119ee00f469880789aa30f0c7184d318e661cfc0828cf701fe35c401e80e30131271e2678e38938b0c846f249c3839a38e24dcc3dd1c6d266e4268cf6931f0f2471841258b3202b4a65845f024920a635c8762902b068c6754813a902028a408c5b90b6e087c41446799bb60dcc93d43458cf20d1433a45e5a52a179434980a919d1197613a827f0fc90fe6138829284e718cc6a882731371001e38089bb1352001c27e84f91392266c4918d30800f271c4dd89a9000e204c40a88110ffa21745898f5111a24adc4e286371386189c84383e71d6226cc2a690c122922722003c9c7137626a42af86cb1afa4a6c4e4898f1b0a3d4446892b7138a18dc4e1800707ce0fe432e89b29b0b27244d489bb10e621743294d7d938e26ec4d4855f0e02248c4c7929b09f2266c698cb89048a34c26b4c0ed20091e0e24b914910b61f9c3fe94d50f063bba3f8c55f1f1a234224dc49b0fe1355e770822e87370e6c1879332831b146c0c64d53805637da5efc06d267a2f7a6a3cacf0729350659a82cd134d34c64e5898f138a271c4dd939f136528ce5198aea9a4b03b403f4d2380d602342228f6a9a2f0a7412e92449a0310544a3c7470fc61d043de8f6506aa00b433683810b8a19f44a34adb855e49fa28fc6bd0aae2b6c28f942a95b71af42ab9106921f243c56d8b3e8d231a4498d4cfba1c21acc0674899a17e226267cc1a3248e1aa4195448586f6121247ec63911f933ce09e947685070a0c1184cf1882a3b640164a0d90b621643fe8b13141926860748a9483c746844d081e2887b10f4207886899c31d7c3e084d90896539492b4c0f808601e4a4d80ed1bfd23964728db0921f2b6c4874bc7981e37342678dc69703077c9674b7d81b62df21b4c3691de52df606482dc95e71354670496195e62582593c0df1f892c96a2a9297051d2c7e90d8402898b34fc2624b0b85663c0a579c2cd141d2bbe1c594411e052ae636d86f694d301940358d18937b113c2268e8092cf115433c467b8c2a19ea4aacf0d12cd24be81f81888e9b1b243a649238d7253323f8c55b27f110d63f88434884f0dcc21348f98416078a446c63d170121c62a681a306562c2c7f94125890a049488e4829921a00a41b982af2622376a3ffc2cd13d51ca63238923226e2b82373d21b081105060a08393098d01c60a080708dc71ca437946a189562df2348cf610de5199654392c514b9198e582837b164912ae174833d2165121e901814689072bbc4464481a61a051a23ac6a10c3a116403d4431895600e21fbc27524c909169cc8b8921260e143588394815702ac1c7824487e720a443886e68627024c4de415780da15640ab8313015a2d9c08c9074862701b40ab831308ea121c1f9801d07ed0fce1f9903087ef121c24185590d161a44352848103de2bca1f9cfef0d52351a189c15729b20c4a1c1c62507ee0e0c218431380da055c331801d07e61894139831287e716a49da86550f7e12047ac83f316c50c4e2d98231003a01b43328cf11aaa2b146a7838b0625199603694810dd20c6c5948c811971198e3128559156e40c485e8fef0d4a41841038893064223e2240c55919e502a62ac80a925b909ce2ac80a92599055e0ab847d02ae09cc0fb863e84e714a40ab41bd833e0caa08ec0ad0c4a15647cf890d005244c40df827304ee4c4408e82dd23b6486421c4157884201b40de87ff0dda216c40e8157015a18941d68b67043e16f42dc83730b2a29a46ed41bd82ae1ba418d80ad081a2f1c1f78d851efe34720abc15708421b8a0abc42100da5204a06806d0b52189481786f110b61f9c2ac89e313ba43dc1b984810cca07bc0ab819b125e2c7c0de8b41025a18dc3318b271fda2d723ffc6250d821b1c4aa87ff16062ae2371c6e313c533ce58f892f168133c61fb83830b5a4faa240c4811e3533561e685e697ef16a4332492f833e04d40de43b3876624ba3c2cacf0f092f1e1ec83dd1bb52da65d48851178d2d06937915104fe00e2332c66515e52c7e09d8f1c95e718948a886171eb22bca567c03725e92b1658f8d5695732b3c55c84fd1e422b122d2c62504f20eb405580a50b4a023c6a78d6129c6351c33483f30c352cce13c88b0963f09fc6b04b0b87ce4e1a581c5a90cc6523c1db945526712bfe055838f23fd2836a3d8cd523ed03061fc80c111ad281613c883f0cce22c2491d1291246206a500c1e914ad26fe31b883e936f0e4c2644987847e2a2a39ec5650e7925a63628154916f18f41b848afa21229c241ac85b10c220c43958a048fb32a2452f81e914991ec627d89a48dcf4c6c26792428c271ae430943138b5e0c4a2a1c54d0a8512b613084ac87ff188c1ff46d38b5a25a22e1c4cb0da516962d688ae8a1f1b2c3ec44e1a0de3b7a24cc2ad093112e607a8ed4895b10fc80643ff81be261a03ad4c100e90e8e5d48c6f04c630ea1cac0cf17aa))) (q (q (ReplayFast.packedGroup 6 0x27e02383d902ce36fc0bc8dfd1c6a05f467b843f01ea38bc021949b06aa24a439887330e6a1d7c8278d71013e193426b84db0392019407a8089022e3d1c38e82e30b42214c7e787ab1eba0bda1f5c0f50af633843bb86108703058c67b437f8352379218ec1611bf903f6a4d840f06ae1e0439940f9879633da066d4ad1099032e0ba8dfc819346cc3c2408382da36fa02cc41506fd000e0418d7101f233dc07e8e271c7201646fe8d311c6a038c06480031c49032603281cd0882022c14d8a9509721cd41668d248007020c6b880fd1c4e01646fe8003063a0f02041ce3900b237f40e68d311c6a15ec22080e3010611a480887e0810734c471a84151c5e020c6988e35019a103420892291c65016602c87410192032c0668d431ae2040467b803d010634c471a80e3203632c404d8e2f1c66103491440598192032c0668d4300b235c207dc8411f16406a041c52f01f635c40418dfd02020b2e4288cf6810703ec6b88d311c6a38e4220800301c615ec0e680831c5a0e046df82a91c5e0b2c71c84d909a2361471842a9882a282c80d40839c7207346988e350af603ec6b880e303da38e40e68d311c6a15ec043844101c61ddc3bf88050fc615bc43384690e021c0c33e84111c764ffc71986150552020c40c82c980d638c207dcd311c6a38e4220800301c603f407d8e271bfa15ec164838107830d347164381839a048c26582cb8ada202c3bf81ec859334c471a8e3901f637f42bd80f919ee038c6df86110ef61ddc39a8ce1181e35f47184233879e38c208fc8f11bc902960d48dfc813f06bc6f2409d988a1bfa00bc1631b7d000e6988e351c72000c2bb8e37002e011e1e68e30802f032406580cd1a6238d471c857b1bfa350c6b885771c6e011c20a8016808f032406580cd1a6238d42bd8dfd1a8635c40808cf7007a01940838e270aee38dc22080e310721d043a38f650e6a1f8c420846b059202742b08857002f0f6471740039c72011c71880031ae2027c6fe8101002e30747194017820233dc0528d311c6a1104071811f020e389c0808cf71a6238d422080cd081a10541198e2f1c4a0d8491484050bfe005c05d879a802f0a6c1b0806b04de44f40fe80171c22363c25882cb1342074c0eb8de5024236fa165cf65074a136483d80c582c236fa04fc08700d634c471a844101c6073404f80131ed61f6c05d846919ee1054058c3db1c5d027e0528d311c6a11040588cf70206389c14f829b1c5a389406287dd0f9a1cfc04f8e3306b2104427489c4813f34c471a80e3013e08ce206841516ca0d8471740c59a6238d40718c4508d211bc20684110cfa031471940b181c600f405d8741013102966988e350882038c71d80a51c4e040c67b80b11c66104408fc23308d102c671d80a51c4e040c67b81071bfa01ac6988e350162047c433823381761f7a08fc0a51c4e041c6fe81cd020633dc6988e350882038c06686410c8a33c471780bb0fbe2024234856f081a14bc91440bb8e6a2132058ccf71bfa021c6988e3500261cc442640a5810e01ac6988e35054219fc5f084b90fbe37f402cc7350202266a001c0471c6201ac71c8d311c6a03f407d8e271bfa000c719808d00b238ec150867f09710166719835901f637f407e8e2701f233dc0358d311c6a38e431b80a500b238ba052c441008610f420792330fbe1f7459882630f7a1f3414d838115c221aa02cce3306b203ec6fe81cd01fa389c0358d311c6a110407180591c4a2a547b283a5099e0f6471b405980b238cc07d8dfd01fa389c07c8d311c6a02940588287046502c667b894b209a3842052c06b1a6238d422080e30e621cec05887e3059611ba001c0fb1bfa073407e8e2700d634c471a844101c6000c398873b0e6a1f043f18a95014a11a45f08e2506a610345b28e3a800703ec6fe81cd01fa389c0358d311c6a11040718c45000611a42378be1081a19f471d80c51c4a2a5405d8f65014903165b28cd70bb6486a05dc0fb1bfa03e405d8cf6814b34c471a80fd1c4e2f8471d844101c611a4206921508de19f407d8dfd039a03e467b80cd019231141d2883d099613642e28dbf19ae1834712870111221eec2b7852f2662100c35b80350dc2057a001c0fb1bfa03e467b8d311c6a038c3ef8f65000603f471380f919ee34c471a80cd188a0a7c150829b1c5a38ec7128615014a10141a9921b107a1c342e28424814b03f4713829b1c4a0a8471d80f919ee34c40528e34808f34c471a8e39088236ec1f58e3306ce011c6b880f901fa33dc71382a1053612a471d8e250fbe2d9439a80a5814a10a42bf8e2f12960a02023ce391b760fac7198d311c6a110402387410e8e1cd43f184a91c4e040c4cd40479c7236ec1f58e3306ce03141e08cf7020604047138dfd05420a6c71d8e2516ca18542068ee9008e49442a58e111b36047c1068ac087830fac7198dc31c4e041c1e04dc386ce0a8414d8e3b1c4a2d942068838878334c471a844101c637f442687370e761df43f18469082a38bc1e089311c6d0fae6988e350882370c3ef87dd0e6a1f341f58e2701fa040c4cd8d7087d734c471a829f053638b47128d7d07d614c44e24dc39a6238d40718469081e35f26ddcd311c6a38e422080831ae203e407e80fb19ee389c6dd84a91c660f0c21e8e2e9b7733dc6fe8d311c6a038c00144a99a62) (ReplayFast.packedGroup 6 0xf6471b84cf00de1f1c3be9018808f000c71983591c72002c71a857b01ea111c20780bb08d233dc3ef80511eca01ba005ce39039a000c71980011b36011c717804d0092002c1ef83c719ee38c407680790e6a348a005ce37000638cc04680471c5e38e422381cd0092002c67b80011b3612dc1ab83cb0baa38c2028c0c51c7101260248e39079238c426789b8809302d40248cf70002366c0238e2f009a000c7198e39088e01e439887370f821e9c8158e31078e38dc2bc914c8093000c71980471c5e0d5c71c80011b360f2c1ef8e31181638da023c0551c7207340008d9b0af2012401f809c801701940768f49002d000e0238dfd00a238d407a8e39039a15ec0f6800b1c5e000c3bd8735293633dc119800b1c5e1dec39a949b19ee3d9471c80c510ad01461ee8002808f000c1ee80031c6a011c0018083000601640058e2f00a233dca4d87310ebe025692b8e3880b300046cd8111010501460c18002802b10fc92b84d90ed21f2c815400b87b2000e001805100160f14717400b80a20d9c22b80030016379471c81d30002366c08980151ae238dc80487550ebe1dac6ef81991b7e14bc20184231c6a159c02c40519c7238dc71880030002366c0058de50226032c05840039c72002c6f280151ae238dc1f38003188a33dc05280f901de03b471a8e271bfa114421183c91c6206dc0738693294d004e6a7832a801738e40578e35002a35c471b83e70002366c2bb80f9035637f40e680b701ea07b43bd87770efe3d543fb87e31bbe36fc0f08121001638bc21488670026115c16481708027025400180e100a21012005c0f50aee07340f6877f0fc61dec3fb87590eee02541f380011b36000c8048867001600340b88179002503e667b80f1014902be08f853b033a000c6ca811f002a35c471c842308a238dc04a83e7035606846fe80b7080a014467b80ed0149014602880af007203e45bb40b78af200046cd835306c20d9c7178e31096e133c05b411f802a35c471c842308a238dc0008d9b245613cc20181ab1c5e38c41a98c0b1bf900561f38015023e38e200ac3e10029047e67b80e5014b38dc71980950002366c67b803f00ca000c0948e350aee110403c90490e621cdc39d87c10ebe1ee43d387e31bbe11a46df840d02e2059c71784b70f9e140471884cb26b613cca2785ff0a5e43e42e285dd023e38ec0708299288a15a40528913103105c640287c1088215dc719845708b238c471d84cf184e172c31e806f0a0a1904376856b06b62d4c78041679c6e04a471a857719ee11040008d9b007e01e439d87e308d21034914852f19ee38dc71a80011b3600fc03c8731100a1f042bb844120920f0c71884cf00de0eac2b6856b06ba07643a6411f8002366c0ee81e1023e37f2094ccf707aa38dc0008d9b007e38bc03c87310f821f3c4c74015802a0b2a02cc1691bf900561ed8e351c5e406c3a08759209e33dc0008d9b008a005471b812f0002366c0888170802b406c3a0875901d612dc804801500b103e615a82c10782389a073c0011b36044c22584cf100e14bc7678e2f01971f3c9ee9008818b133c26c81711c6d02961e18529014902eea4d8faf087902960008d9b014a36fc0888e2f1c6a38dc1e88cf701e21d5a052c0a502d238bc71a8575000633dca4d873b0fc610f4719809506ce115ca278fdf0bba17c471d844317c221a4713840d055e0b64a488404814b00041e88192813f0f2471a4017808652c2000c0010aea005c6b881b5035e37f46f281c7018a38bc04f8e3501ea07b43bd8735293633dc052817d1c6d029600080171ae2027c0da855309ee164a04fc0c51c5e005c6b881b51bfa06bc6f281c7000215d41f08cf700860276076901d03d901261eb8cf6802f00042ba801719ee01246fe80e5109a029439b405587a638da024c1f70001005e065809d1c6a00040248e2f00aa05f471b8575078a38c421f80170392184426a809f0eed027602483d71c5d015607380548093012407280e7019633da024c001009238dc04e8dbf02fa15d467b904f1c6a16246fe861101761dea04ec09d009301246df80f9070237940008575109a1cdc3be8773063903e60248dbf035237f40b182a919ed02963be89c303d9012602484d11c7101560fb8dfc8093012405287c70e86015480d809b1c6238d420684131c6613cc29780f91bca073c09440f9835238e46fe857101f1029600085751dca1df43a58611014a379202ac7cf1c71000600080551ae20f8416541178c92199202ac001022e114402a4117822e0b8c04ec1671c6d015602a842f03720272171c11702c633dc7198001079238c41718d71138e0332171c0c51c5e045c0b18cf7036a37f4154c5711c7105e614c80e0822f38cc0008dbf07ba0f241f08e371c6233dc26a80c51c5e010c49e8d71036a06bc6fe8de50b0652c2062c3d50001027e3e0875f074a00540a540019c72045c717809f1c6e38d40008dbf02c633dc0628dfd02f2133c6a840c5800203120bcc9310efa3b5c6a840019c6a027c71b81171c5e05e40008cf682f338d408b8e2f078a38c41f580ca8003354407881d7000233847e34117813e38dc71a8e3902f237f408b8dbf02c615c467b411781ea11042bb82a91bca045c7c142a9835e0aa46b8417986fe38e404f8e371c6a05846df8b511dca1cdca4d817519ed)) (q (ReplayFast.packedGroup 6 0x5e6672861682e3439409541678cb63b1a0aec37b0b2e1bcc3ba881d07e504be9d78c0482530dc489186f2824b12ac99389fd028d04860908447089e3a82090ce9f08923aa208fcf251f264a3a08ac587215103f684b888281f33c9420140ed808a1d12073c62d26ad03360d1863b017e086413483e70197230c19540c58cba09c413940bb8c7615643198124816b20fc0a340b1946a08fc4bf401993d6006405a80ab8056051a052c0190b46188c0558a79014a296c5428f3301623c5205bc38d025502d64f580a5016a3ccc2ff86f110b61ff403682e9150a02ac53c801914b650843048aa514924f849ae40b5803227ac3189213003102ae05a8a850a8e02ac00c812b03463bb42738542816b02d400c86bb0aea028c3189246816b27ac46d8019015604ac059c5a3019e08ac11694c7080200e2055c54b1fea00660528a5b151e02ac53584fb0d8a452442d881d0fce20c49af8a490166051c1be8018816702cc54780ab14d6029452d84fb2292216c3f3935f29022922059ca8f015629ac0528a5b09f6452442d87e726be292453c878313d502ae05a8a9726da2a3c0598a85016a2a5c2cb86c30a22029452d88db10b6218440e882704a629240ab85511e862a944f580ab23560e7c1d885d10c6e12045bb815d007102d63748a8f076e002c0528a5b235628d444b815700da22543768a490c4e2a9442d885906f60ccc40e8b130b6e09e432d40b3814a296c27f8a8f03d21bc4524885b0fce02cc05a83730d1e2d6a05ac0b3014a296c27f8a8f0de2216c3fe87e70dd207a4524800b012a02b48ff8a788167029452d84ff151e1bc442d8831103a07a452481470b324714901821f06e611c44f540b1892e2832057c6371519029605280af151e155c1b594c30c46028a057c0af1e0e29aa057d3890d8a108404f824513d50296210854f273a2a3c7838e6d19e637241b98245013f2a840a3409d847e000204ac4971159020e36183790ba501be56c8ad50c722b5a001c003139d0186053829280b334841308e5680ab506c690404ba61e44a2024c54d1029011e31c82cd0b4d002e02389eb13ca27b411882d912be01241668e170bfa0c6c179804b1992386c94686990b3a061c8bd8ec9001633ba025c9e309fa1bd441d89de80933724294823113da154c4f589e5008e257c9bf82d913ce22744ee87ff1c2e386c18d8a8309f627bc4ef8793272a0edc0ac82390c6e3a5c9a0404793d61a5402389df0a3227ac4f6804922d61b1c36089d926c227ba024c04913c627ac02a89ec8093117c4f2804705b227b44f589df08ca276c0ab8f2113ba13fc3788e5303d6218443188650bfa0dcc39588170f6e0edc341804907c9011e4f686c505b2016402389eb22d63b2431b823100c2394c2fe831b02f6012c02a89e280c327b427e84fb13c637244ee405993da1b14376885b0fce14a4023852313c604b489389dc80ab154c4af889d059a01449f8916b09ee1b1436089df1eda27ba028c45f2505012e2ba84650096028c4ed889d03ea07bc5fb404b8aea0bcc22f804b07ca0e7c1db85e300aa13f42be83bb12e5012e05189db113a24b42d4838f1681012617985c508be0f8c1e8818102de01244f18c07009639842c08c2103922fa2025c57d06a2380c0ea8c888093154c2c9404793da27ac4f282d90bfa132c8b58ec9088618dc11885c5008e012418d8d07148e2fc427e89e280930bcc2e286ed10b620748b58ec90886012402c806b00a201bc0308da31a1e372c025811101e224a481d85b70e62226c2ce859b0e3101868b58ec9088601641cf86e50b8a1bb4430872b08be18dc11885291a0e0f644f18a59014616a491785e705fa276c0308383158901be221806f02e6341a037c63717e2343c18180f1055638aa028c39f0dca1bb442d881d22d6117c764863709ee13f402883e513c60dcc2db85950bce0c0c0fb819280b30bcc2e286ed10b21fbc02c84f709fa13ec02889e300de0f0c60b89dc80df0bcc6848e4d01e20c0c1248e2880b3171402a85290a46341c1e689e3030a380c4ee857b285101562e28d0f1cb603c42f182491c55014627b84fd031607dc4f1404988be18dc1ed83e307a201246cf8e4d1842012c0c0816f09fa13ec7018c5d2746371a024c0491c9639640b784d51b8901262da802d0f861f1c79a8ee5009201540b78e5300a2367202acdcb1b2201462668853022a4022024c4d51b462fc442581811c09011e376885b103a385c2de8ec706361674179800b19de061c1e8816f1c36386426a8db88017171422180f11252526c70c87310bc63d141988e0e800718f431d89cc8003002c6be80491c6e00046cd804719ee00fc00580031c6612dc07e809e80930f34005404787a2002e0058dfd008e05a467b80011b3600fc02480031c6638c41ac800b1bfa03342df8d711e6a06ac6f28113025d01260058dfd008e05b471889c71c6d011e718800b1bfa36fc023804909aa060c71b40499b7e000c7198e3112ba00046cd81110f8e3b9404a40479b7e38c40018e330002366c67b803f0092011c4ae40499b7e38c426c8e38808f1f1c3e58ee50e7602cc99b400b9c72002c71a857b01ea000c71984470002366c0238e31009238bc0268357081e02ec2348cf70fbe0f3c3de891f1c6d01266a88047801638e471a81cd000638cc1ac80471c5e) (q (ReplayFast.packedGroup 6 0xe3636381dd014a0e341d98a0f08ca25848b543b38aae1af4883806c871b1b1c0ee91cb0aae1af4052815700da189c13c8049071a0ecc83a8a6a876711948b582c500c23d5a1d8c51f00150776052815700da02ac1d881dd147a012451f90a308160aae0ca83e719f507769dd86ed10b22c4c03681e9149e289c9528a5f112a0f02052c06d05560ecc78383c5077617c41e58f2310b22c4c1e780a513ba077451343cf83d202aa1e5c0ab03d2297a1e2c91106f6297c529936d10b22c4c0368a2706663c2c4ee804914a10eee78383b3140202aa1d9cf0701560aac0ab83b3149a055c1dd806d078a2aa419990850aba012456f43c582ae01b427f8f1510b6216443187fd1626205c1e28ab111d223ac0248aad0aba51ec8d88e9921f61c2499a864b03a250ea1e2c4ff1e2a2164589815700da0ccc7858049147d0eee4ff89f113ee0ccc27f82e70aba45dc4fc43b382ae276c03682ab02ae29347918859162628944df90c4855702ac03683b31e0e1ba42d982ab077601b41e0cd3b00da1ba475982c908ca07a48b58bcf14ad0eee036815707760ecc69d86e90b660aac75982c9148a1bb49bf8861043e1cac8bb827924ce0b143418637164e25aa1d9c15713b61ba42d9806d05560ecc0ab89fb143224441b9837b09ba294a1ddc06d0c4e278c0ab86e90b6601b4155862713b60ece4f3891103d20dcc26e89dc85572c0c2f880718c4e002a009c071095e068c15580128763278c4ee81e913b50eae1c68234874b37e4148438f9f360a5a1c6c0370c4e16bc13b838087072d5401c43818c32274430e437f87ee028a1bcc3b5251610c4278436997b21bfa1b3cac30b862d321aecd0120350d6e1058bd086af1ae436a836886a709d4192428d851a0d92058c0b1152d08b614b80530f0d001e00389ca84571abc859420199c634d426c8d2882a71e7c324806d027a028c27b820102a60d4c0958631072217dc115822d124e1312100c0a309ee0d5c45e8ac721720dcc1c98d3f013e09d4993820086af13f4055435394fe13f453242b5856a2c2a104c2091a350cc61668a1a8097087c025431d8dfa3f42065c1a301950be68e2814681d3423c07b80e9197d04562c2811485ef0b349f242e38abe13e4286418d86320632165d2911649069e35581a68593006455142ab812626220d3c6a5034d0aa617c8b1484e716b41d942338b52182a114c3e91e163de498541258b3e4702055c125015617cc540412581562a041148147015e2a140628a8700da04942f68a7e84530314520822914a608cc53f837b01562a042d489e3015e2a1485a80cf0c6e0f9c4bb82cd0d0649ec422821f0faa4ca41d642338056278a114c37513c5077688590c5137e051a063c7e70ffa0252062c1dd018e278c993935d05d2231c503819f0189031e0638a7f0452055c54342299246278a0fdc8492189077654480af150a278c0ee81470c1202ec53f41dd81562a040ee86370cce02bc54289e30c1202b408e827914fe25dc7f8821f059a4c4433c41dd81562a0441f89e2815f02ac2f88a80815717140558a8903ba2a1c2d58859162602bc51690c50c6e278c036862704f22a34a0890b514fe1c1c3588157219a25aa057c9e303f62a1431685c503ba02ac54385ab10b620c45448229028e02bc75c863713c6231c1748279151a42d48708a7f0d621a94355937f043e0a540cf80a7116508a62cf86470c0a3ae4134913283f717140ee80ab150e16ac42c8b1310b620c454492d9015e0ba489c814683bb02ac54485fb150a0774516923f10e620ac2fc8a7f116e25da0eec22901562a242fd8a850c7a1b244bb82cd28924c5c34180af108a0ba40a38831227102be4f1832f283102ae0578a850bf602bc5428a870d8608cc52986ed10b620740fd8a410e4a29fc0ee90f10a9a02ac24b8a7083bb2a1c2e2806d13820772055c9e3298615345388a4101561ff49b18ebe83f72a1c36186ed10b620740578a8513c618b430494cd015a29fc08c829702ae087c0fd4233815e2a143d489e283f71b848e28d3d028d031e30489e2815f07ec543823314fe1b0c4f18977059a031c0578ec88467278c0fd8a8712224db49bf837310b6218410f881d04662904392939914a508ce31985a511fa051a0fdc1fb045317e453f41fb8d72278c2968edd063225dc51694cd148207ec5299399048a0dcc0a38639025107ee1bd93f3025107ae36a86a083bb28b44bb831b013902be0578146824b290409286370c762a240ee833d1e0507762ff8a41150e077453186c512d2027c9c48a5283bb18e44368a80824b04940ee8a8703d61b147838a6283d716642ff86ed106a027a0eec5990a4225dc1668683108a207441885b70c060dcc1f488ae824b294ca5a837b13c6206c47b880f14e204940668a88839f0b4c1fc41b9939e000c4e941b78c7a4e520d0c80d0d05064e0c985291565064e0c985290451064e9b08192833303948a38b728327064c0cc81a10326470c32f8e5e833322e42a381990e1d06860c988b90a8e1c4c0ccc6ad20e614f20c9c19303324b3c2fe419983f6470c2a381990e1a1de20ccc1df067e1c3c35691c30331064e2a381930a5222620c9d1c303261c3c38a86ad03be07ec19f819981c214a444741938bee1aec2a38459216e151ca6194010cd601b44f6407380e62a8a0bec66919d1) (ReplayFast.packedGroup 6 0xf2e3768f230d8a0f0453743c58dd2002a1e0c86d16e221b42d543bb81ea0eea006c00d1ad10eee00690048773003460643b3801a12621cdc00d09c903ce00680f2872f003497d438d801a54621b6c00d153d0d3e0068e62866f00348114323801a4632184c00d0ea5030e00680c285db003440c42af801a1c7a133c00d0f41070e0e18c7e848f1b4454c41eb8aba159455e41dd8e0201460288a79018b29f402880c50bf629ea062c9e126c201b469d8a7880a329f40ee8a7b12ea0b340628a3f03d602ac123805122d507ae23293f109fe13f45288f0714c1031653d80c503d61bc432984ff14c23c8452841eb94f6108452889e110b6207433e8633015a18249a58a730d3a2042062d32f018907760ee8a5112ea17e453981eb145617cc53a89e1008e051ca2b80ab124628fc39291e91a2907ae33e85f303d627820eec5f312ea278453a86b90cfa07ac2ab90ff1456011c0a3417182560e6c1cb8170838704cc5ec40c185e60922059c2b90126352c742408d8bfa17041f2408b855e0c92044c6d525d5021e1bd90fd279102162ac86250c1247c448681190bc900d66978218804b48348de401f80d20194133400d801a009442d86ed0d86233c791801f006a22044534035810a007c255800d004a216c01a4085810a0034012885b23923c8c47f4085801a009442d936d119e007c44a91c9113d00d679188e6804b226c01287fd003e003401a80ab1e0e012445d81dd117d00d6176801e804b22d401a80850ffa021c01280c1003d021e04680890ffa427400f80491201021645188a1011a02243fe909d114a520400f4035806a226c04680890ffa22d484e840d010a007c006812b009224da042c40d0ffa007c04288c90166009201ac7d5006a1ff4012801f0092228a00fc01f069e070c483808b10b61f540438035122d022e0e1808b0019021e1a781c3120e023404387d5221e1ff419191cf06110c8e0e18089011a124c251853912710c2600f834f0386241c006894303d20c8c48b86f11e0e216c3fe8b891255070e00f800d215620cc42e881f0de2480c27b815306e6070c71183368387003400f90ab1066207c901837300da2174378815309ee3c8c41b8803069e022404683090a123aec0e1434f803e00340368089011a051c8558833106e217440f88031e461bb4378920309ee054c1b984a1066e0c24490909d0a2a215219bc00d116a13fc0554323801a054c27f8f07122d022e791830912ad007e0a38309001a007c419885d1e461bb44a886c32691007e184808b003e239a045c08b119e23642f488c88117023404592b08613003411bd36100d9070e49f909d124100d6046808721e90096044808d116a427445f401f801a02340458ed0801b23841dd889b10520d3c0468087001a007c18c8d80803f00340468087069e362c0458d7704ea09e41848321259e3624191801f010a00d480783b3004a146c11b8d550276239c0e187031b1a116c9fb8d80846f184c1dc9324806b00340468087069e022c6bb8309064236240d6834b1add009600f823707ae0e3419988f4801b007c1a7800d0112021c27983c104f24f9c19b93050812101c839803506da0374787802502be0f146b38d6d1aca35ac00a8d5a878b007c9e083c48783007c1a7851703360fdc1f583c1278210248398025078b0f2c1e783c487d70c7c1f593bf0e0d0fde043808b063235d21f5c6b9080e2c7c5b386db0daa080a1e0c3ad0056504490a8d468767021c046808b1aee4b246c68d8b0e060f5c4ad401f869e02140448087011615340d18c6100920c240df8d6304ea09c4414801f16c604ec1fd8ee2869f0f041d983eb010a029c05083f3015a1ae4044808d01164f046f3828906ca0d3a1f9d0e104f20bc4194834102f90d3e044808d01164f046f38de3050a0d3c6f643b3878202b4044808d076618b43d4942511ce17d41f9890512062404869855d1002200c416887721564ae448388eb05d243821f9c8c90112023404383f3126a294c84e837b21f90fce45f8089011a021c869855d1002200c3eb882d10ee106c855837b122e4ae487082e911d90ece1e080ad07d60ecc1f983d7811202344a6893f12160f5c8568f070fa64bbc49043f387820fac1d980a1014e02b405580850112022c1c690e10c4e33ec13c86b305e21fd46f4832908ea37842bd8dea871b02341c68901226a241a1d9c089011a25144ad893b21a615744008803105a21dc95c88fb05d248ec870832f129e1c241d943eb814e22221c6c089011a021c852838d0fa64da449c43df8466033a1e7c3d7079e23621ebc089011a021c4ad893f126642948588f88879f023404390a5071a1f4c3fd892a87971ae4046808b128625144a68607105a21d488588f503461b6c17486e6878b0234484890b120e44d40d18900878306cc35c84190dfd0eee20c910c876717ac467438d811a021c04590d72149071e0e381cd1be90aae35884a3048b12941ca41dda1460aac7584013802607744ec80a580da055c12240138156077403683b3071a02940ab8a3d032a0e3403681dd0026055c8518a3e871b01b40ee8157048a0e3403681dd0026155c35e83b3220e0eea1d9d1cb076609fc7ab839327310ece19583b30d6a05021ddc65310c21cac27e8195214628542328241848229621d9c32b05de3d5a009d1cb0025))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1a060ccad110e2f9a01fc6bb0462003437d86a50d461be401f40178d721aec08c85fd0462003437d86a50d461be400b803fa8fa42440bb85e7071e08348f8845501fe44bc24840178d721aec08c85fd0b8a005c5ee8bcd00860c6c0068bd705e60c0c0608bd2802f1ae435d81190bfa17141ee801718022feca798132802f00fc00691fd05e60c0c00b8c490182319a00bc30305e605ac01f800d04a2306462180170e621ccc7a2873f242e3fac62b8f95177509460b582f306060bfc0608c47069a3052126c1190d761ae45d18ba106aa0f742fe8ba90b8a092c5c78165171a04cc2678baa84971aec118800d0df2135409983a9171a1f1c8488ee5071e1d2c0d78b908233046463b817f80be003435d86bd0df208c45679089073a10b41c74119801a1aec35286a30d721af45678c63173a010c2fe83c907ba171463c8c7f023200042f3826110be1b6439884450f823d1463d92871e9e132c62c855508fa2d9208cc00d18c603bc7f18a9d19050306130829d0496217a045c043008230ca006d49d0019009e5cf89291909003620d86fb080a003415880270a522952013c00d0836009c35c86bb0df2002c1588c05091e2c9c15886fb02fe1382013c00d0df204642f8868d2412028a006c6bd004e022400681190815003620d808b004e1a8c37d8779001a1ae412886bb24fe17f416e8c050b8a038c126840729d60302126c02701161a8c20d800d24fe0934354833d2641093635e80890d720c6ca778001185e097c4c0400d9f521ae435d94c104620a0c08c927f0bfa1714006932729dd009e0458fa908361aec35c82d7023249fc2fe82dd180a17140718311050600345c994ef172e2eac5d38b99039a0bcc03484410546009a006c6b9083200346408c5318be09345e444198d7231f46278c5b178a093618d820505462134179824c801b0034961857b07b22ecc8278c1e801b110400688511765003603281cd001a21445db82a317710c4604582d70232301493f8311080f2ed45ca431181160b5c08c82dd0ff2038c35c86bb0bfa17146028b2724fe094435286a329d6030466a83ad0ced03069608ba90182314216bc08b0d72094420382d7212e3e443fc8311065e53ac4f689ef08320b9a188c6fb0d461aa4188831702ca1382045c6a90566022a20dc41b05660ac43548423080e0464396832488471a8c3548fbe82eb05a41e883e302ea2fd463c8c7f09aa070a20dceff02323b6a20cc6bd01121a9c8668b2888231aec35c813f0026243a184c7cb0611102e35c89ec84a309443538f3a880f101435c831b0d7a27b44ec8089040627bc1998c74880b3a6c5be42518d761ae412885fc85071aec1414305860a191c31c8b8488072de44558b7a860b22345bf425184a2132c35186a707c60f44278816302de070a154c73b0fc6219a128c2a904a2046435d86b904620c6ca778001185e097c4af42a98d461a9c0ac91d484a30464154851904a10aa6158810305ad0946158811904b20aa4354943f20c2438a0bfc13b026a0ac408c94530df61a8c37c892726223014a7482510072100c0bf81650b260c14a758b6888072e744288bbc804b00948d844018aba125c8d343fb85d24f2c0a343f9a8320fdc19783ad0cb647aa1fbc0a1014e5064174839921c22f540cf88a887d718ec1f543f384fe0c92042c27901090fc624b855d084e3e121f5c83310e610ca1ebc33d1aa5096e37484ab04b6002a11ec2ef19d902269b08089047a0f5c374800b0d761d8c9b0806d047a0f5c374800b298a04ac7928b2d07d615340d18eed09ce00e21f5d361047a0f5c374800b063601b43ad8001136227644f3823f12bd0f5e03682418dd200ac44a85fc82fb023c05080a707e6067c0cd817c847b4d840368d3b0112004c2fb89e4840f08f406141f39a8a18b456484e2811301cc8d685530ef101ce0bc80730112188c351858e811301cc0bc86a312a601cc04486210d56195c30b817903e60d8412041f3811201cc0bc84890c42195c36f86dd0d56185ca2781f30a520f920f9c489156e040c2448ab70c421aac10382410da607cc3a442418d56188432b86170326100c1f880fc80e71b84036824102f2064c36a86dd15321a8c1eb867d152229ec0a3807313da5334a4f88f714950f5e36a817929b20b22120c2410daa0fe2120c24124c205e2120c1790daa09043ae8a2284831b540bc81930dba2a643708a3714f6292c1fa898082f30f5c1f5817907ee1afc37780ab04821b8403683f113b5090623288610e5609020bcc6e107d6004c1eb8179003217dca1e8a7282f31b540bc83f98bee0b220bcc6e100da1b5435f86ef10b61ff453f81790c420b220bcc6df0d560064532865702f10fde1f586e100da1a8c39043f18d561abc1fb43eb87ae1b5452e83eb05920fc41fc862d0daa1b8436e8a9906461b7c53685970eea292c23f8f71063600021fcc5f715210fae36a89ed0d561abc1f5814707ef42cc38690b487d71b544c086dd15321b840238a3687af1b7c36a81168797120c51943bb8b9a39f2063cb4f018e294a1b1c363086d0c8e51b823f13010aee15d92ed0cf506de2bd83ba810718f4380859705e60f2c0419335036e4dfc75c88611a2e209c395878924864e4c21f80f706450f3e4188b131d95093679c824c87831bb436283c10de2054c1e584ab13bd) (ReplayFast.packedGroup 6 0x18645d4867f02a62a8a016c373174e03dc1cf843f005a0f947b28173030a2a545c781c9172503fe35d8acf0d7a2e84a5083d924822f0c5d18ba9174a10341ac945f04963d945c787df02d63da45c940fb8df2003435d82311d4607f41498acf04c2313c060cc410536171435d86b90d7a0304624949b0e621cec3cb87c10fc609bc01685ff189617741db83cd18aa314433f8f4d17c2054c5918b8315562d22060c6bb0d7a030203dc03b0df2003435d8027011608c475181fd05262b3c00b86bd1736315c6218fc300f6319c060c0ad178501ee02182a3207900ee00b800d00f608347ca908900be00ec6368b9b1776413c633403b818201ec106908900be3e540138017007609846278bb7209e312201dc00d002e01ec7ca80e9041a422402f803b297a1ae45d38b8b1742406c20a8747128e1f8c5d18f4d0bba2eb2060c07b1f2a005c106908900be016c01d94bd004e003435c897f018203a407d8ba717162e8433f901b082a2eb44a385dd174503ee07d8199178903ee2e2867f01f6312464c84ad0bba323a07dc5c505021cc439987c10e7e00b480d8bcb0bba2f02060c00d18da2e6c5dd80fb18cd01ee0068041185a009c6218b9b002e3f0c0458ff70e661c8c1124041804e022c4bf94bd0b8a005c00686f9018201045d38b970cfe52ac5d6878f00f617743e5829701e32e8ca2f802d155d0106a5e8027011625fc06085c5002e003437c8fc30082313c33f8c5500f6177414b8c4b1fee1cc43e08fbb005a31349208c48808352f4013808b12fe030402085c529563d14398885e818317140138017172a30a461c84ad0cfe30d42ee8c3e8117022c0608b9504c230a2060c26305a1022e0068b9b185a097c621407ba97a171435c807b004e005c006897f01162e6c6168c431f8609247fb89ed0d8e1cc47648f452471022e2e2867f01162e546148c3f095a177461a408b81ee1ae435e89ed011227bc75c8b5d053e11040ec8337172e01041c6407b804e005c0068ba7189e31b461c8fc304c211eca5540278d761ae401385fc807f003435d86f9041600fa013c6b90d76178c005808b002e1ae40138ba70bbe2eb403bc67f0591009e04580170d7601940138c9b0bbe328433f897f04c631e461a807706b63e3c03d8c8f1782321c5fd841503aa0db2013c5df0116171400b86bb018203c40138c99008600b43e187cb0e7e1cec80d814517960d6c61f4027887e003400b8fc301161714013892918ed009e35c831b087e0bf4181802712522fe2013c43f004e19fc150806503aa0ecc1dc8c9681e300347e18cab153a324a060c00d0df201dc14b82912482030461c8ca300822cbc0a240c1818230fc6528041028a3f5c7dd40c1a8aa0a8433f897f04c630dc617886f10fa0c0c61881d517d9022e2e28017001a1be46368b9b0bc6177c0788c6918e6030407f8bbb04a20a44a2a8c6310fa0c0c6328bf3055a07541dc886f0116319a07fc00d18da03c406086bb0d721be404b82970015030600686bb0d7201dc5df835b18ce00ec1ae8bba81174904635407780be2efa00bc3dd0d461a9c00b845308ee13aca7580170d461aa435386a508a22c4423b845309d611543878b291959005e00b86bb0d7201dc61d83c902fe17f203bc0c100ee005c00681ff07920f54045821302320ac407f8731049a30b442f8c28849b00340a29067188503fe00687c11e8a03fc0068c2d185230ac1308f4e82330b5c39887c11e8a093400680ff81fe31a46218c6706aa097c08c40ff84c652ac07f8c490f9e314a109c01700ee03041e483d501160a0c109877105620b5c39887c118f231dc3e78c8085af0034a588c19028a304a158c1091a950a0e00686f90522094635d86b9001505161318144849b30d461987cf187907fe2e294bc81831ae435d80c10b8a17f2060c3c917460f545d08017172a2ea40068b9b03fe2e5c060825d24bd07fe03b86b9173a0bf418d40ff801a31a4a558c4a80ef0f7400b800d079201dc6168b95186a30c461d80ef00ca0f5414f8c33187a01f60ec844b06121f3a03bc3c9297a003435186a702fe01dc5cd8b9f17460f545d0807d04ba2e5c2ef8bad175613ac0ec870329d615d46bc407d80ee0f545d094bd07922e8c0068b9b02fe171403e8b9729561e3c3e580c18f9e2eaa03ecba3173e1a8c35385df0e222eb45d584eb0e06133c4d74077879252f42e2800d008201f46348c8704c603bc14f80770e623d14a558c4b0bbe32840608c9e80fb0f5402094bd079205fc006807d190a319c14f826301de325c0ec80fe80fb01042e2800d06aa07fc03e825f18c6310c2ef8c73089a0e9c3e5873b296230640bb8bd70266133c638407d80821714006807d0e621f047a283a70232113462185df18e507fe1aa80410b8a117c35186b90d7a098c077897f00ee1cc43e08f450f9e0e9c1d4844d09a63bd408c8c530bbe1c443d889d682ff17140068ba918de32741ea804104c603bc64a807706aa1cc43e08f45074e113465785df18a204660ff923481ff112c1a740c183b2113c1a7408b81162e840278b94802f05fc1e48017049901ee00686bb0df2082c1819455007f3a8c11840178d761ae41ee85fd002e050c2e286bb046246cc08c800d0df200fc03d820b1d465154179949511a6030203dc1430316042435286a30d521ae42f3845500f6)) (q (ReplayFast.packedGroup 6 0x278201dc5b3001600ec53d8a7906ea022453e8a7b0106087c1e088610e56043453a403b8b66002c3138a7b07822164589885b103a16e412d82792832392453e4029801a163a013c2391bf5008e2d18623204a0e041b083fd0046047c18740178c6e18f4123401592c62852008c0bb0fc90036008800d09ee005c37d86a30d4e00ec0c080290b260f445ed4011801a13dc00b86fb07c205bc0b485930021003600a8017001a1be448c8015007e32bc0068c6f002e1ae41f08077194d005600b803b02de061c0bd83e107a20f6ca4a8027008230046538c95195a044400a40278076005c0c3817b02de0f44a4a83e10d4e1a8c8ea81810df6163401386b9294a53cc59b4041802e061c03240278076005c0c08026807f010401d40278076005c01f8027030e1af400b86a30d4e05bc0bd91d50c922f92032c17b17c9009e01d8017030e04b401f86bd011218dc00686bb0052009c0328c6f184632b465380f7039a11049618a5303da1ddc3bf87e308d20dec4a08b6d01e63c9a032c6bd096e529452940278d7a0194a528a5300ce009c5ee406787b6005a032c01707b63252020c187002d00fe01d80170df6061c2c6403b8076004600b83db18ee0f8c63f83d118f20f8463e800d18c61bec35186b90d7a1be43538175183615f452984b706d2058c2788bf50aaa0b1c008403b8052005c37d83e302ea164a014c3e1002f00a41ee8029002e122435186a700fe13aca758029002e1a2c656807f193a112c0208c8b03b20034637829f007603bc0328029002e19f465785f10766022c2e6804318a20d3c8d0803f00f5010635386a300fe13ac014801708f2122424680410076019400680670d161c3c04a8cad18de3274657844f01de0a840578c0109b2075c184902a815f1bec35382ff227614fc20840958d7a1ae446583990635019e35386a300fe13ac00b802900ce022e1ea8c9480ff0f2401440418052005c6408041183612241ee8c7f0af20f2463f8c810d461a9c63c84eb099e298a020c029008205b463f8c8102c2070c26794ba808332045fa803b0052010427b8191031e06d45de884d0e623384a5d404180520f7463f403b80521a8c353803b00822ea4277801700cf1ae435e8489022d01065d5803b171e075c01483c707a62e8c5d084d9089640ac3e38ee5266e53b45c6403b973a2eac01486fb0d7a05cc0b5816517522e4c2c68b8d0af204cc52984cf096e2e8c1df8ba0805300a401d8017001a1be434b867d0df61a9c02080651f86019c5ff8c03180211041e683d917f62fe4a4d87310e761f043f1885710ce11bca17866d17d6156c2af856117fa105406282ed08b22ec429f829903b5019e02080170cfa019c1ec817302da31dc6408c7d18360aa4a4d4067801a01047e18017007619f46538c7f195a11040b5816525862f942378faf22890106014803b171e27545d4402982861a8c35391d50076005c00686f90d2e18dc35d8029043e46cc1188acf1fc601fc02080670116025432b800d0df21a5c32c86550d4a1ebc35186a90d721a9c6d5813f033a2c4415b82bb1591025635c86bb167a003437d86f90d4e2d1434d8ae107ce09a429e8293015a0692045c1430c6e1aec35186a90d7a02240458b3f1e4e0cbc859831700d9022e0a186370d7a022c04a86c11d8a4dfc4ac8a670caa2c2204ac6bd0112237c587408b8d7a02240458f2715ea055c1e08b0f001a1be4353885b10c21f9c3fe8821168e436404a8a7c81171af404486a30d520cbc18b81571235019e35c803b001a005c33e86bb0d7a32a45d58c71193e314c14e843f04c212b43d289a9135a265c2e789588083003400b86f90d2e1aec0148acf00fe3f8c01d86370cfa1ae435e804119522eac6388c9f18a60a7421f8261095a1e9403385c9015e1dd44d140678d761af404486c50dd6216c40e8b5d134a1c944e5404180ce075c26c804080ff116c80b4041802e19f40068c9b18d22e8c625804108820a741308266805300ec00b800d0df21a5c31b86b90d7a01fc014808b0bbe46842368291018227b404489ef0e5e136463482631745030661e84d9186900a635c8981001a1be434b86370be202bc35e80890d9e1bac4308827005226744d285970e5e13642e84029801a1af404485f10d9e1be434b8637015e055435e8089001a1be434b86370d724a0c3a78029131a4e3c4ca40af8d761ae435e89c90112272c9c79283137501fe00b85f112e6003437c808b23420a444ef407b801a0e8a01dc6fb0d461a9c27b858b0076050c27794ea8083003403d403b8076010203dcfc301ee2e6a020c6fb09ee162c5ff804129ee2f8a020c16518f900ee00686b9007631c46018c81063605ac17f8c25069a323201dc6fb09ee162c00b8577015d00b60eb84d12315009e27d8132802f009c00b800d297a171401d802d00822e6c62b8c431f863ffc7a74041805a00eca5e85c5004e005c00686bb0df201041188ea303fa01ec7e1807f189e3ffca54407f801a3f0c37c800d0d7608c475181fd05262b3c2e2807f0e623d14a5480c080f700ec37c800d0d7601041188ea303fa0a4c016897f297a17140138017174e2e5c33f94a9175a1e3c2ee87cb01e100b601d94bd0b8a009c00b800d0d761a9435c86f9011608c4149807b01f62e9c5cb8b9d173201a407f802d174617741db83cd175a) (q (ReplayFast.packedGroup 6 0xfc2052c083014a13fc78a885b10b2218c3f387fd1626205c09580150aba3e147a991b125e23a64a3d90fb05ce1d940e88449081e0ab407a8885018504ae013809f02550296013812b010625c404f9391002a25fc2ae93351315027e2a681a3009d020e009897912ee154ca61895e809f139c803402792f2004e009804f004e06740ed82ab028d004e00983c110b620741c38026809f009c0ce804f014901ee3138291025e0a52027c027027a013c01383c110b620742638373090d013e0ce862706d6009e013801380da06740b28012804f009c03d81e8804f076c03d83c10112009c027885d05d2051c00c8a4d0d820faa027c3c110b62074129869906f6027a013c02703b601ec574808915da020c57286c1078221740ce82e907d62b9ca0c897d107d009e03d8a5b00f607a40138015028e02241e0885b1062033452f402780f607a417480890782216c41887fd103a009c0b9891d1642166490183e9237a013c1bb8269044e0cac24f939682e70f04430872b10b605cc0a3402780f607a417483c110c21cac42d881d011247142dc9129163a2c842ca869902922c244cf8f13004e09920f4c2e9033a40d404483c110b61ff440e862721c2007c0248195030e087c00a83e7255e16e203dc19d00ca07a410f81db0782216c40e8859162606742d981f723a601ec17c41e9a9b206740ed903307822174174801f03ee02ac0a381ff03d2084c9b7801484270ba41e0885b10623dec438832f23ca293a0ffc863102e2164589885b106228eca1082e3002a21c451e41f781121f620f6caff003503468d980d083bb09dc1f641db823206720e1c53d002906de1e0841e833b16cc37481b70aa606740c6806c833b06744ee83c110b620740e189e90fca52d44ed41c3836e154c2d986e9031906de0ce808913de277400989e301460f0417481e928420054a4089da833b16cc37483b082b305640ce41b185260c840dd419d876a4a62090ce9d088a04820c6c133001502be0578234830f067c13c83df019e186c03085a91da505f60be83ac82ff437c6da417b9cee39c42988dee82eb14ac0ba83d50a4d05d60ba83c90a4d05d6a0185f302ea17ec2fc817f27e6257c1f2845f13d61a04423882b13b227941b889e682eb05d40bd8553018105ee9ba819d0a5606343458455030e05d476e86d50e2650042c690690dfa0e3c49385f92122122c829817a833b14ac0c6868b08aa05d45c08587021250046e091b30bd60d120c6c1750bf246cc0c6852b26ea116c2c886d51cbe1c4a0c6c52b030e0f940ba805f0b822b3c0fb818c83331c9c667418d8c7e164c2a7839c830f14ac0bfcedd03023b9a0bac52b02ea4a040ba82b5111505d62a9817482f70d0c05c41758a560c4c6e04173906220742cc830b24050036006836282e300341d2416f801a0a320b6c00d0d0d059e00688e4819300340644165801a42820b0c00d0439055e0068cb882ab0034760401b801a006a0a2c00d1821050e006872082670034883411f801a4d4a08cc00d29990436006836481ff00349e340fb801a4812078c00d2061031600690748183003480040af801a36c204ac00d0d6d022e29a93650b0101fe00686fe80ef012400a406783460052032c00d24d501061f9871a80770fdc5b34015807629cc2fc80148077010400a8a2b28062784006806514f2019c0a38041145600540ee8a7d05d241d481880d7147e294401d837b0c8e1ca4989821f04d20c741954067801a010451580ab002a019453c81dd14fa17bc53a89e121fe53343d48a3f14a21c9440d88231626205c17490e105c606b40d8818d14c101964ba8041145623040ee8a7d00ee3c4c4228843103a2c4c03380ab11a2298403289e100f7189c13c83f880cb077453e8147014602ec9018f0700ca28fa033c041145625d400a81dd14fa01dc78988431626211441889e128ae051c765806680ef00540ee8a7d0c7a019e2f98a74808301044f040518c76051a020c04114f225d40ee8a7d0666512402886370c7602d453a406586f62942028d447218901062fd8014807717bc53a401f87ee0eb200ac015003e29f453d851f0111007e020803b14f6007c036802b14e5010601d80150bee284201dc00d14f6007c03680150026154c883401f802a00ec2fb801e807f18b405681cf0ab20ba481a84350336130200fca73003e29ec1e0885b1062207436080150a3e0df452894b5147d00ee006801f0bfe29ec1e0885b103a0054a0380a3207218a44fc8a11296a147c501401f93c2007c5398147002a474c3168a7b0782216458986c104f20fdca0c8295065e087c0b3401f8bee005600f8a7700a229e400a8a7b003e01b41e088591626216c41882f705d244e42f689b4802b007c53d81dd14fa00545ac8b5705ee26ca00aca7b03ba29f4360801f00da0f04430872b10b620c400a803b14f24f4c51f403b803e051a00aca7b03ba29f43608015003e01b41e0885b106220741be8146802b014400f8a1514f6284c00a93e4803f25d40208a7b007e00ec00f8a7d011205c410f8a2b0d8e09944f08239047e18244d88a74803f00fc01d801f005627ca00fc041059a29ec79188650f6e21847be801f10b22c4c3608333218a4ae41a886430c8a07340db916a808300fc0158a14807f00ec539800b001a29ec313858f002500ee01d8a730056) (ReplayFast.packedGroup 6 0x2c01380ab028e035c1a887a3009e1ecc01f911f0ffa20c403a808910e24f3400a404d85d240d43168279056e4ed45bb90e117aa007c30d8c09033e1aac454805308a2363c22b831507c900ee01d862d00e20a5c0c0804d067247642fb81df030a2d8c328805f1d4e1a5c22d83e480e3013419c8113067a00ec17f830123b217dc00581df1a860fdc0d580a7028e40dc0c2827506f204342a180c6809b0c6c01dc62d00760ae40e7944300c217dc08f403ba3b2044c0ef81f516c60454383803b022604748ec81df03ea04545b18707017a0404197814701ae1e8c953801502b2031c74483e90186020c038804d0796143a086c62d0be203f44a48026817b021483980bc8203077c0898101022a47645b1870705d217dc0c1816901ae02041e885f101fa069c086812b035640dc13a91a1028a045c25d412b8c5a15ca086c5f70c5a05b4086822c823b17dc316811d0572073ca218061023f06ac82e411d83be47647534115a3b20cfc3d4817909c5044e08a80c48017002c54840178016005a085c00b064503fe005836681fb002c54c40fb8016198a07cc00b293d03260058a28818f002c09f40c38016069205bc00b161902b600590e88153002c4f640a58016238a04fc00b11b9026e0058502811b002c2834089801629b2041c00b15d501d60058a4a80e3002c57e4051801628da027c00b14b901360058b04804f002c55340238016260200cc00b154e01441644013860a100a006c4a30029002e00c800d0112155c099824100320034044855702661ba49ce800a801b00640388b610032050c0138015002613dc00c8071016e1ba401594c50bee168c311800d004609fc13e8f25165a3e4c6a680530b6243743b3896708b60232013c01900e202dc015809e802700340db885b0fce004c782801900e200ac311836b13b9004e027800d003201c401585f7036e216c3f380750c4602dc2d188f90bfe009c009809b1f0a0f9c1b9804d204a43741ff87671f2a3e4c4b3843b00a648c42eb8413081e020a027c0a503ce02a400c8071005602dc027855714a637642ae8a088153029400c80710c4606b403f40a58032050c297801900e202dc015802304fe355c2ab89dc813704b4297801900e200ac2fb8075016e00340138f8506e601342d5885b0ffa427482f819503a6044c0cb87650286008c04d8f950375026e015823d02860294011827d0e86188c2d188f9298a04347928b630152437471f8967030a32f4648809b1b0102a621d845108ae16c40c2851900023244534820704750296029822e80eb006403880b7005653142fb82db274e168c31193af01c2042c03a8879013e003407c8766812b515412b838b24c901c60528071003209e404a80a905a622c4359868d216902a613c862723e2499c030804907550256006813880e3003400c82e9206a02a42a9813300e202b40248279003e0fdc87090df16ce067c04a40ad8dd200640548553031901c637480190152154c09980708153006405486270c420f12054c019002600341e0885b0ffa029481a82e9009209e400f83f721c2005486f934d16ce06540cf80951a8a19645ea8ce90c361ac40a083e7213a14dc58d855d14a502563858ed3164e4c4411980a912d5022e1668a20801b17c404580190b52003404a883f0cce02b406783070bda047450292950d6a1abc1778d8f01920702056c0190b520c1c13c80ad0bda2b3c0248394815b01ec00c4095912a0062006c2e90be20034045c5ed0789003600c800d01fa00642d486e5012a2f5406780c72661003600c8627018616a4372809509260f042f68013001a022c0448b07015a031e0678279023d02b6431881710b22c4c42d87fd00260054487853307ce1efc84386371bba2db4580929b1709022e2d486e5012a3aac122400d8032030c2f684210c4e16a4372809509260f04431881710b61ff40098089160e1564056800d01f6005448780c71b52022a07dd4d10b5207740f640c38186046407d40fd8b521b94761809481f7006406186250b5217b446280fb0dca025424980fd0052004c50b40fd803218942d4801501120f042f68013141a287a061c0190b5203ec07f8395003216a407d86e5012a17b400c85a90dd2002c3df80fd2661020e6b982611af501b61b7939b0855006600c85f70105006611b8083004e006403683c110c21cac0a385ed059a0682041c23700262a4c013808300320bdc0a340838106154c06280a580262792041c06d046e020c07883c105d2030c05280150a9a068c78f40c380262a4a052c85d002615740a48f170e2e02947838af107d22cea052cb1907d22b8a041c0f1046e004c5b68f2310b620c45b580a30c5a2be403f854d002a0fa477e9226804f257c013802b0106029404489828107009c2fb897f010615d42108f07018626644d583a101eb2b7400a40c3804e17dc4bf80830bda108478381530de22184431872b102e1eb4052899517be2642052c0270106029407a802b0bee3c8c4bf88610e5604ac75c836f0186267c210899282570294013802b0bee1c042f6800281eb009c052802b028e1b0404184ff1e2a216458980270bee25fc88880c386924f92052c0830aea029406188130029030e05280270106157406184210bda26742fb933512fd030e0418027014a18bc27f8f1510b6218c3f387fd102e)))) (q (q (ReplayFast.packedGroup 6 0x17bc00540858bd6002a041c25904ae036c019815e80fb375c74a84d11d2501d65338abd166a2ce416789a680e70b3456c40718e06395202accdd1a320154036c4d514cd01962f9800a80bb19c4139951080a317e4005404f8a46129469f8137136d012622c80628017002c054404184f2024c313868114b218dc162806119d100d603380250069008e0068023098500fe6d985311ba900ee2978408802b14fc00a40358a820052013c545002900962a680148047152400a401f8a8e005200dc06b00f9006616280e8802f05d441440118b8a06e2001c7010005002e08c8017028e004401d82c900ea0064005801f0156119400d801507d2008c783808921aa156c27b81c506e64c0a011c075028e0054164846501f2105a00dd1770036022400f80ab0032002c03a801100760b245c4804f01f2404a00dc01100461b7403a8017028e02941f383e9002a056c565854d01961ad403f828904ea006c09d8c608047004401d82c900ea007c0558465002e051c00c800b0b3203f431c81cb1576447407c8d2f0029007e00c800b00ea005c0a3801100760b240528193002a0fa400f80fd0c723e84880804f06e6153c2918f37239d007e03a8017028e00440c9801507d2006400580a50bb200a437e801f0c6e19bc10c883303f21fa47a19117011213dc291935f009d007e90380108033009403a802300220064039803b0592005c0a386390b3e18c400f805107ea18ac00a8efb0155007e2e2803b07ad0066008803b0592005c0a386390b3e18c47839071011202ac24d80f4802300441648017003d004600880750082005433e803f001600d400b804f028e00647d04011808200540138633002e051c0088155015501060208ecd00e90106297840d0092009c07e863d007e002c03a809f006a005c02780f9028e05743a886910dc64c4c232846108ce07641528396806b01d4013867d007e002c00b81470032166478380890e7a00540248549006a03f4020884300da02aa024c07500ca19f40248f070112128c013805d06e6473c88480ab09ee01c202ec027007e002c00b805d028d019601f800b004e013c00b814701060224365849500c9020e03a804f007e002c00b8147004e2ad40558465090901c623287f080cb16640668833105a20bc43a82e10fe64442024c637107e006201fc5f7059217b407e860900ea18c4013863d0056051c011804901563bec8388015007e013a024c0fd0b3e009c31e862b00da014442283cf108500fe2cf86c9024a0fa424b883327f64c8c7984011a73e01d4304800b273e01d42ff8010804b17b407e401f8076009c316801f005202ac06b804f20e6233400a802506520c940ca82e922da0142012c01f20e6233400a803b0c5a00a406b804f0156051c2fb800b0b32009c134802500a21b34199840104f645f2012c01f20e6233400a803b0c5a00a406b804f0156051c2fb800b0b32009c91d803f032a009403a4017814a09e400b82c9003e235ca088329010a116490a819b1a8a019405091b6802f19f43138017103a012404183e7030e33ea00bc67d0f22005c0138895095605f407e8051043e02b47578022802f21143138279002e3c4c01140498092005440e87fd0106009c99f80710111020e015800b112a05f4a0f80fc80e33c1c027909d26160654055855319d500d6407803480bb34bc8fc4041894601c419791bb0a3a473c02e8373070a353c379881b101e1fac1f391f30082051a038c9f50dc5019648a82b6809b26bc1998984807717eca6c80d700e602a4389801f8f52020c69d80830092013404193b501fa00ec015800b0b2e18b414882d3052a0b7c08c8065065e024c00f80a70c9e22c410184f309ea01c2041c62d009a00ec1488295012e0b4c16a82df0232051c2fb800b010602dc05e801520e6029c061833b206e0654027807507d2021a061c8b104061acc27a8d4f06be4faa05ec0bd11620c7c59540b7810618b4026803b05220b4c16a82df016e02f445886b5063e41cc2a240bd8732053c06540b780ca020c026832f0bee051c005859900e20cac01d831d018901c617082e900e2009a041c62d009a00ec14882d505be01941a081791ab21c3a01dc04d00ca00ec0418341067e0cf40bc85f7016e18b40498cf902be059c11a831b00b6014c0c440b7a3a605e43e281f2810704640268065065e020c2fb8027276a03f4005821f0b2e03e405585bb1036012458987090029020e026862d19f2046410f81470bee002c00a8083032a013c03a849708e5020e026803b0656020c0538f2c81270bc40de40838bee0bbc11a4071802a031c05b80ff234d0136038804d050a09e40a38321007617dc00581bf0376155c2a6812d002a01d425f804e80e30c8401d8e0a809b0c8401d8e0b0bee09d401d862d009a0a1c11a805b036101362f891a101fa09e413a83210572024c1348065065e18b414b80a1009a01c419d831b02160002038c0d70c5a0a5c05385f101fa17dc00581471d4e2354038816d021a150c839845d076a031a038c62d0a9a1a5c00a863710424c4c43a80c90e1203ea026c341022900ee19781df0076013410182d305aa0b140f380a501c20d443e287b50112205c03880ab01ae045c0739439002901c68318f6700e50136316802903be00ec16982d5206a0384174833d058a079c19785f7009a) (ReplayFast.packedGroup 6 0xbc05e8a9b017a260c007801b057a031c12b82151fd1006e02180bd1306003e000823f018e28e2004c03700d6019404f80bd003639540078bef124a3a240048d950fea26f415080e3020a04246c38d1f1c1200f403c87310f2e0bb407981c9038e39ac6ea8321068e0c3472388f30001003e01b801b1caa001c07b843f001e01ca004ce951d1219c430792150fa20022039c0bd013e019472a807300020a740358e951d1219c43e8900b0bfe391c735820520da37d4041913b1baa0754136407380e60afc74a407380ca010a007c007013e019401b801b1caa003c02e800100860af4735405d8cfe173454b400f80ca001c02e8e09013e19fc4bf8015017a0cbc03984d500fe022c5c3800f06662b4c041c09b0a1501fe003805d1c1219fc04f85cd000227ac007c0652342010c7448dd502d2020c0a883e5049e363c007828e80e70cbc31b8a6712c22d2c32394111685017604f867f12fe18dc03280bd002a15f45ba8b3516de12f404484cd069a0cc42e385cd16ee469c00082e1263a42ca00dc03700ca027c00a80bd099e299c00d8e4f00ba001c5f7845112ce198472b8e010af22cd431e8b3880bb15dc055401b80ca00dc00a84cf14ce027c00d80070aee350200dc065013e02f422f8bef12ce010c000829d0b9a0f841ea8d2100b239e4077897f1306006c24e4043818e096201bc065013e02f4726805d000e2fbc4928e8112ce3a0c4de82a1006e39ec3fa8d951afe038c082810914d23464703803d039a01ca01bc0bd013e3a04032803717de259c74182a1137a0f841ea807f14d2346473780ef0086158c2b08af4806f027c01b8bef017a259c74182a100ff111c1f083d514d2346473780ef082635fc02181cd03a6381c0d58df08087010c039c2ed1f8d017600a80ab0aee3a0201bcafb059a263200ac015005f02340404015813e3a4400a8a67017a02ac2af8a9a802b02f40178ed30ce2394c04e801500ba39fa00ac02f006e000405e8ed31ca6020404d8015130608fc03940158102026c01780bd0ce23b4c729809d002a01d4012807e80eb07ac2ae833300e9005604d86ad09b215946e9913b004a005204ec0bd0dfa189c307808113de25843568565038500de06385e0805f00bc25d80810d5e026c39c402f818e3a4c05e802f006e2c9c38384531c7a4be44bf809d15b100de1e18e75289e3a1c05e83bd00a20f241e88acf000e347496a81f10c7a260a017c25704b200dc58b4013806e00bc010801281ab0084050400b82ea002a066c5f50015032e1ab800a802f005c00540c995de002a063cab90015030e477800a817b3b7400540b7a77e002a057cef7001502b69ba800a81534b3c00540a7a352002a052cf030015026e36d800a811b1b5c00540818dee002a037c987145d01a6296800a80bf0c640054057801614842ab84c91b5a0f0c6d38057099e36ba02bc00b084214842ab84c30d5a1ac435a84c9072617cc02b8005000e0c6402f8da107b633442fd8dad1e0e12d404d87a70e6e258419680c11b31017e0479189252e0a2c0b040578016015c6cb85210aae13241ed8cd101ca00f41e18da71b5a12d4003816b00f2364c39b84d50f4e026a02bc00b0a42155c26483db19a2039401e8dad096a01e439b87a7011a15e46d7401f8a4a002a009cac506fd004600f858a800f002c02b8e8f000e14b476e801313de00442f9809f15362a9431c82cd028e39443139209000208242e683d11cf9015e0058013002214b476e85f3013e3b4c5af8e508027002c008852d1dba17cc04f80071c3e015c0098e8f0ce23b4c3138e5104ba01bc0004057813e0b643ff8e508027002c04f85f3000e387c0088013261a120431b82230442015c048862716ee0294000806900be0824722861901020f6c1e88baf115239cc73e879b021e0d5415740a5801617cc00382548027002c008852d1dba17e42f9809f000e02947478013014e2874933800b0bf2027c0538007143a189c2f98b7b2412000404e805f02fe2b42053c00b1d1e17e42f9863d1515029600580110a5a3b742fc85f3013e001c70f86711da6394412e89550002189c037cfe12882085c0f14011801614b455c800b2346002c2968e8b00ae44ec6e880111cfa13544b94011801614b402b913b07a206440d4818e800f002c2fd80650016036400391a30015001e746800b0a5a3a2c2fc8acf000e133c73e83c307a20ef47398d1b01be10ec5938043232e394400092e9073615a44c140078016015c008913b03c217e494a878d0462087c533806f1ca229ac00586db059a260c00382e912c901be00585f9159e3b4c8ce8b271d1e00041de83ba8023002c2fc80a5252208c42968e8b05f608d410682111d1a39140008dd103ae134400886710bfe189c5d780090f360b047aa82f5029900465338e8f01aa01bc11f801080df01bc1728abe814b002c36d852d05f602bc11a820b0a25015e00585fb00ae0b64728805b8d2a27aa02bc00b00ae14b476e85f30bf6016c72291a10002017c0528e8f04f219c2052c00b1c8a14b476e89830bf617cc13c800280bf387c12e820915b6394202dc00b04d214b49aa86f680af002c2fc91b3159e4a541188383001614b47458df30102017c02b805b1a3639cc6c18da501ca13b2050c0371a9e0d4a027c04f0f15027e2fd800a81131b243658a66810f)) (q (ReplayFast.packedGroup 6 0x3e1200ac09f0006002400c8065146a2a5c00a81288007006404f806516be2a9454d86f3103a211478986850c72051c31381190052000a00cc0010032297c1bd811914990066004809f00ca046400b837b1492289452282cd008e051c025817c802f000408c800b0156002404f8065144e295c52d8a3b008e0b3452c8147108a2074a0f817c802b18dc05640138026087c4bf895f002e260c00a800112e200641bd811912dd006600580ab00ca25ec379881b103a05f44078845028e4ef431c826906de24344b7401780a225e44bf895f00ca25ec00b80091e5d005e00089710dc612741b9837b08be376c4b740138026005602889788027004c00a8983066625fc8ca806512f50056005897712be0464000895f12fe25c44b78465002a051c00b8979010a530c4bd8acd0049005e1bd841d0186025c0128067015d0056232887f112a0104015897b108a44844bc4013801225b2007c6370c7602d2003c97928922a2a001c01b0155000600380690aae118c0048f07013e000c068804f004200cc050950f027a4e64000818a800b021c00a800f001a18dc009870123a603c4062800500520dac0128333028e2914055822914ad005600689e6802718b44f3400f801e00340438a30801f18dc51a863b001e0034518400f828e20fc4ec400d801a18f4004809f14690036323863d0c6e0bcc3808147001a003c31388db282209e485a80930d6622a459982b300c1003e06691d30009003604f89ea800b1884a0890b504f2001438386b10d661aac7948170800b499ca0890b504f2080c35994e280030e441c283930aae003426184a7013e000c068803904ea0e14210800d0046155c261809f00060e4c253839101a200e400b8b77007607f4000801100121ad478384b500ca001405280cb01920f5419f8f6f1db60304009801d0032003c0cc80150222007c0138cb50b9a32ea013c0451b6e026200fcd0501da3312007ca67001e2a5c33f8d371a5a1354673401d99fe344c6858d0919ea32dc686860110f500161c2800d07260e4400b83d5003a0f0c2ab84c30842008c04f8003094e034401c8b77007607f400080110012124c78384b500ca02549a78d611ede0e0c197820302de0654259812100260014044801f00ea45a200fc065001e08045e385651a7233f402e8d2a803b00342ab92e10985005e1c98557001a130c2538385013e0e4400180d100721ac4011842100ca012400b86710c4e36f200bc00900ca51041c28f072a220034011842100920e4c2ab84c3094e027c1c8800301a200e40fe800100221ac425a870101520f547cc833f1ede033c13a816f0cea10ec0098005800a334c6618d1101da340a002ccdf096a005c0028057199a331c66580eb03ae497200bc0150222005c3b087691e6a202c0988045197e00b4660401783ae04446ef82010295005666c8cdb01da32ca009d08f0d1201e439887330f2e1cfc79a8099000a04c40888d5d1abe0a8c135400182d60002008c1810001003e6998af31a4d00360bb80008013017c00040039b92000a003c001003e155c1ed82a68007278c2ba801f0aae4e6409e8003000e028c00e92a1047a0e22003c001012215d400f90b9001a000c25286b10aae017c051819b000e004c02740078e0e0d1c19082c122a2018c30f40038002007c85c86b50d621ab409e93990aae3c1c02f80030236005c051935111264a849d480e10cd202a405b876c8007000402f81ef1e560f6c05c400180d20004028823100060f840638007005e257c04a894a800f000c0009180800700bc000800f013e000c0288011002a001c00440158002029c4ef40118002257a003c5650021000e00380510002027c001895f000200264f5800113ca0004007879913cd000e00080a7002a15dc4f14001818e000c0538001227600dc1934003814e000489d8009017a1c1c10d812301660caa000c009013e02f400087070436000c8e8803d032235240c781a9036a04d409d8293051e0e0c3188ace80072df410140018002027c05e802f0ce208ac0404001814e002404f800116fa4a140c7872d03520ca2000c00903220004053802f00060ef4018804316c609c416140038002002406980dd075e000c0c781a9026a04ec1c14003814e4a12000c009013e010c000802f014e003c0139411007e4be402a800f000601641308070807f002404f8b7d164e014c01f4003814e003c05e800300fa0132029c09f16fa029c0839284807f1d2419280378d5e0202013c0a71b9e50cc732806d1cd100260408009013e02f45be8203164e040c3a49270801300241f0928280130f8400383db07a2029c03983ef001200dc029806b00fe0f9c0538015004e05ec01f840f0105014e01780430002027c1f780b1014e0f441f083db00a6022c0b1913b02d206ea045c0a700120f9c65e8037013e00bc05e808b024e19c2045c0a7002a18d4041c4d5147901fe04080a70d5e44ec03f81e5064d01fe05e86af1dd501ce356808080d744ec0d581af125d014e02983db07c20f449418051046a083494a8acf00d6473404f80d103660e0a035c0810d5a014411a820d041e2b3c05380c100d600241f38cbd038601ac053800f065635840ca832f24c628f2035c6330871010e0178043018e023c12b838b01a9010e063802f059500f60ef81e50321006e2328a4c801f) (q (ReplayFast.packedGroup 4 0xc5178333000e2a3c0438005151601bc007d0c509be21cc34f8672800f0ccc00182cd000e003c0fd4015800601444f2401180a2027c5474003800600444f78001002e0054001800b0dea02aa00bc09f00ca004400182d900b601a44f7800901922764715823f13cd005604f800313d5004604f800313d6004404f800300b6055c4ed801500ca279a00ad12d23d21c92008c00113ba000e0008003013e004452d815714920dec00a814700ee0594055855d002e00640328a9680331b2438286f2802f18dc006883f152d005600a8065261900560008a5b02ae29241bd910111ee0f9c01a40118006005c05d80150006005c31d85991e262114418860307ce02fc134809f108e20ac93c82210bfe1c0403480650ce20064a24879924861dbc19a834b04be09ac3ce87c90f9e090c0088e0c80330004175401780020054001814700ee059408c80ab0aba01943cc82ea802b000c00b814700ee0594055855d0f32005200bc63b240647a47894015813e005440e88451a2a019408c8a44802b16dc90185bd0b2a051c10f827900f5000e03280190006002c0558015059a005c08c8a4508ca2964a418845043e20740be8486802f00541668003001602ac00c86f31046209440e87ed0f6e211478986850c6e18e40528147065e01dc1a880170afa) (ReplayFast.packedGroup 3 0x809f00250006001800100a201945454001800202ac0058003000e03345498005001228ba003c007000202ac0058aa5000a002451a400780a2003416680010156002c0018a93000a28bc00389e4801b0004055800b000600340288a92800b003411f8333001d00060288069013e00240018a8f059a15d42e28001145e01bc0238147028602545218e2b08ca2bdc72040018002000c002800b001202ac00882cd00ca005437a8051145e011c0a3817d043e3abc3ca884f1a2a0464521401580a22a2a002c0150006014454980090009001e0b283fa800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33623 : (runProg 6 (evenMask 217) (s33623,get4 s33623 0) p33623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h76 h78 h84 h90 h93 h96 h100 h111 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z5268 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z6218,Z1914,Z1914⟩,⟨Z2735,(R Z7434 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4130 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1072,(R (R Z5398 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u100 Z2069 100),(R (R Z6558 u28 28) u111 111),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7751 u28 28) u111 111),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4523,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1374,Z5742,Z1374,Z1374⟩,⟨(R (R Z2264 u12 12) u36 36),Z6825,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3211⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1735 u36 36),Z5859,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6995 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,(R Z5304 u22 22),Z868,Z868⟩,⟨Z1953,Z6330,Z1953,Z1953⟩,⟨(R u126 Z2800 126),(R Z7527 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4211 u22 22),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1139 7),(R (R Z5414 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z6650,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7822,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4587,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1487 93),Z5785,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u100 Z2282 100),(R Z6847 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3322⟩,⟨⟨(R u78 Z632 78),(R Z5154 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1779,Z5998,Z1779,Z1779⟩,⟨(R u57 Z2522 57),Z7123,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R Z5366 u26 26) u90 90),Z932,Z932⟩,⟨(R u7 Z1986 7),Z6402,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2832,Z7623,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4284 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z5478,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,Z6727,Z2183,Z2183⟩,(R u57 Z3019 57)⟩,⟨⟨(R u78 Z484 78),Z4649,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u93 Z1595 93),Z5810,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6887,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3375⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5176 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u100 Z1846 100),Z6074,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2602 116),(R Z7224 u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3642⟩⟩,⟨⟨⟨Z87,Z3862,Z87,Z87⟩,⟨Z976,(R (R Z5382 u26 26) u90 90),Z976,Z976⟩,⟨Z2033,Z6490,Z2033,Z2033⟩,⟨Z2860,Z7723,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4307 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,Z5710,Z1235,Z1235⟩,⟨Z2217,Z6759,Z2217,Z2217⟩,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z573 76),(R (R Z5064 u22 22) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1692 65),Z5831,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2408,(R Z6907 u28 28),Z2408,Z2408⟩,Z3424⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6146,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2648 116),Z7295,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z5276 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1922,Z6238,Z1922,Z1922⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7450 u28 28) u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z5402 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u100 Z2073 100),Z6582,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2908,(R (R Z7756 u28 28) u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z369 71),Z4543,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,Z5757,Z1379,Z1379⟩,⟨Z2269,Z6832,Z2269,Z2269⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z593 76),(R Z5138 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1743,Z5868,Z1743,Z1743⟩,⟨Z2498,Z7003,Z2498,Z2498⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5318 u26 26) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨(R u126 Z2809 126),Z7581,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4254 u26 26) u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1146 7),Z5454,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z6678 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2953 121),(R Z7831 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4602,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5791,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6865,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3328⟩,⟨⟨(R u78 Z679 78),(R Z5159 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1789 u36 36),Z6014,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2544 121),(R Z7155 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R (R Z5370 u26 26) u90 90),Z941,Z941⟩,⟨(R u7 Z1993 7),Z6418,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2838,(R Z7688 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4291 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1189,Z5485,Z1189,Z1189⟩,⟨Z2188,Z6735,Z2188,Z2188⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z514 u12 12),Z4668,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5814,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u126 Z2380 126),(R Z6891 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3382⟩,⟨⟨(R u7 Z710 7),(R Z5181 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6090 u111 111),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2629,Z7243,Z2629,Z2629⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5386 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2052 u36 36),Z6506,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2865,(R Z7737 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z337 7),Z4325,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5714,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2235,Z6779,Z2235,Z2235⟩,Z3071⟩,⟨⟨(R u76 Z577 76),(R (R Z5071 u22 22) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1700 65),Z5838,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2420,Z6926,Z2420,Z2420⟩,Z3430⟩,⟨⟨(R u32 Z768 32),(R (R (R Z5204 u22 22) u26 26) u90 90),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1879,Z6166,Z1879,Z1879⟩,⟨(R u116 Z2693 116),Z7338,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5286 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z6278,Z1928,Z1928⟩,⟨Z2757,(R Z7491 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5406 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2080,Z6606,Z2080,Z2080⟩,⟨(R u116 Z2916 116),(R (R Z7763 u28 28) u111 111),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4562,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z5768,Z1389,Z1389⟩,⟨(R u100 Z2273 100),(R Z6836 u111 111),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u76 Z597 76),(R Z5143 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u100 Z1752 100),Z5966,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7042,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5322 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1971,Z6366,Z1971,Z1971⟩,⟨(R u126 Z2816 126),(R Z7590 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4273 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),Z5459,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6713,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4618,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u32 Z1558 32),Z5796,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2310,Z6870,Z2310,Z2310⟩,Z3351⟩,⟨⟨(R u78 Z685 78),(R Z5165 u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u100 Z1793 100),Z6034,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2556,(R Z7167 u111 111),Z2556,Z2556⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R Z5374 u26 26) u90 90),Z958,Z958⟩,⟨(R u71 Z2007 71),Z6434,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,(R Z7692 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4297 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u22 22),Z5496,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2196,Z6743,Z2196,Z2196⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z522 76),Z4691,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5818,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u126 Z2388 126),Z6895,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3388⟩,⟨⟨(R u7 Z719 7),(R Z5187 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6114,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2634 u52 52),(R Z7252 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5390 u26 26) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u100 Z2057 100),(R Z6522 u111 111),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2872,(R Z7742 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z341 7),Z4338,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5719,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2239,(R Z6796 u28 28),Z2239,Z2239⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1706,Z5846,Z1706,Z1706⟩,⟨Z2426,(R Z6961 u28 28),Z2426,Z2426⟩,Z3446⟩,⟨⟨(R u78 Z788 78),(R Z5211 u22 22),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1899,Z6186,Z1899,Z1899⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z7355 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5293 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6306,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z7515,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4190 u22 22) u26 26) u90 90),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1129,(R (R Z5410 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z6626,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2939 57),(R Z7791 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4582,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u76 Z1430 76),Z5775,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6841 u28 28),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3317⟩,⟨⟨(R Z625 u29 29),(R Z5150 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1756,Z5982,Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z7090,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5326 u26 26) u90 90),Z917,Z917⟩,⟨Z1976,Z6382,Z1976,Z1976⟩,⟨Z2826,(R (R Z7594 u28 28) u111 111),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4278 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z5472,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6723,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u78 Z473 78),Z4635,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u93 Z1590 93),Z5801,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6882 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3357⟩,⟨⟨(R u78 Z696 78),(R Z5170 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1802,Z6054,Z1802,Z1802⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7204,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R Z5378 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6454 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2854,Z7708,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4303 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5507,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2207,Z6752,Z2207,Z2207⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z529 76),Z4726,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u1 Z1672 1),Z5825,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6900,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3415⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6130 u28 28),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2643 116),(R Z7269 u111 111),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z3903 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u93 Z1058 93),(R (R Z5394 u26 26) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u100 Z2062 100),(R Z6542 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2876,(R Z7747 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z361 71),Z4358,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5732,Z1369,Z1369⟩,⟨Z2243,Z6811,Z2243,Z2243⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1720,Z5853,Z1720,Z1720⟩,⟨Z2461,(R Z6982 u28 28),Z2461,Z2461⟩,Z3470⟩,⟨⟨(R u78 Z799 78),(R Z5260 u22 22),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1905,Z6202,Z1905,Z1905⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7400,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z819 1),(R Z5269 u22 22),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1919,(R Z6222 u111 111),Z1919,Z1919⟩,⟨(R (R Z2740 u54 54) u61 61),Z7437,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4131 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1103,(R (R Z5399 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2070,(R Z6566 u28 28),Z2070,Z2070⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7753 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4527,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,Z5743,Z1375,Z1375⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6826 u111 111),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3231⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u100 Z1739 100),Z5860,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6996 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,(R Z5308 u22 22),Z880,Z880⟩,⟨Z1954,Z6334,Z1954,Z1954⟩,⟨(R u126 Z2803 126),(R Z7561 u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4215 u22 22),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1141 7),(R (R Z5415 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6654,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),Z7823,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4590,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1490 93),Z5786,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6857,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3323⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5155 u84 84),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1782,Z6002,Z1782,Z1782⟩,⟨(R u121 Z2538 121),Z7124,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z5367 u26 26) u90 90),Z935,Z935⟩,⟨(R u7 Z1987 7),Z6406,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2833,(R Z7627 u111 111),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4286 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,Z5479,Z1177,Z1177⟩,⟨Z2185,(R Z6728 u111 111),Z2185,Z2185⟩,(R u57 Z3020 57)⟩,⟨⟨Z493,Z4659,Z493,Z493⟩,⟨Z1597,Z5811,Z1597,Z1597⟩,⟨(R Z2346 u125 125),Z6888,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3376⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5178 u84 84),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6078,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2611,(R Z7238 u28 28),Z2611,Z2611⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z982,(R (R Z5383 u26 26) u90 90),Z982,Z982⟩,⟨Z2038,(R Z6494 u28 28),Z2038,Z2038⟩,⟨Z2862,(R Z7727 u111 111),Z2862,Z2862⟩⟩,⟨⟨Z334,(R (R Z4308 u26 26) u90 90),Z334,Z334⟩,⟨(R u57 Z1250 57),Z5711,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2223,Z6760,Z2223,Z2223⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z574 76),(R (R Z5065 u22 22) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1694 65),Z5835,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2411,Z6920,Z2411,Z2411⟩,Z3425⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6150,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2649 116),Z7301,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z5277 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1923,Z6242,Z1923,Z1923⟩,⟨(R Z2745 u61 61),(R Z7483 u111 111),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5403 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u100 Z2074 100),Z6586,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z2910 116),(R Z7759 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4551,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,Z5758,Z1381,Z1381⟩,⟨(R u100 Z2270 100),Z6833,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u76 Z594 76),(R Z5140 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u100 Z1749 100),Z5954,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7024 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R (R Z5319 u26 26) u90 90),Z897,Z897⟩,⟨Z1960,Z6354,Z1960,Z1960⟩,⟨(R u126 Z2812 126),Z7584,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z292,(R (R Z4256 u26 26) u90 90),Z292,Z292⟩,⟨(R u7 Z1148 7),Z5455,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z6686,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),(R Z7834 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,Z4607,Z436,Z436⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5793,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u76 Z2287 76),(R Z6866 u111 111),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3335⟩,⟨⟨(R u78 Z680 78),(R Z5161 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1790 u36 36),(R Z6018 u111 111),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),Z7158,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R (R Z5371 u26 26) u90 90),Z942,Z942⟩,⟨(R u7 Z1995 7),Z6422,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2843,(R Z7689 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4292 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1191 32),Z5486,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2189,Z6736,Z2189,Z2189⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z515 u12 12),Z4670,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5815,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u126 Z2382 126),Z6892,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3384⟩,⟨⟨(R u7 Z713 7),(R Z5182 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1851 100),Z6098,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2630,Z7244,Z2630,Z2630⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5387 u26 26) u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z2053 u36 36),Z6510,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2866,(R (R Z7738 u28 28) u111 111),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z338 7),Z4327,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5715,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2236 u111 111),Z6780,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z578 76),(R (R Z5072 u22 22) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1701 65),Z5839,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2422,Z6927,Z2422,Z2422⟩,Z3441⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5205 u22 22) u26 26) u90 90),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1893,Z6174,Z1893,Z1893⟩,⟨(R u116 Z2694 116),(R Z7340 u111 111),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5288 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6294,Z1931,Z1931⟩,⟨Z2758,Z7494,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4178 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5407 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,⟨Z2920,(R Z7765 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u1 Z392 1),Z4563,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z5771,Z1390,Z1390⟩,⟨Z2274,Z6838,Z2274,Z2274⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u76 Z598 76),(R Z5144 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u100 Z1753 100),Z5970,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2506 u128 128),Z7048,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z5323 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1972,Z6370,Z1972,Z1972⟩,⟨(R u126 Z2818 126),(R Z7591 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4274 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5464,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,Z6714,Z2131,Z2131⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),Z4619,(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨(R u32 Z1560 32),Z5797,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6874,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3352⟩,⟨⟨(R u78 Z687 78),(R Z5166 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u100 Z1794 100),Z6042,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2560,(R Z7178 u28 28),Z2560,Z2560⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z5375 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6438 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2851,(R Z7693 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4299 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,Z5500,Z1212,Z1212⟩,⟨Z2197,(R Z6745 u111 111),Z2197,Z2197⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z523 76),Z4698,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1659,Z5820,Z1659,Z1659⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6896,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3390⟩,⟨⟨(R u7 Z720 7),(R Z5189 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1855 100),Z6118,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2635 u52 52),(R Z7253 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R (R Z5391 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2058,Z6530,Z2058,Z2058⟩,⟨Z2873,(R Z7743 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z342 7),Z4340,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z5723,Z1341,Z1341⟩,⟨(R Z2240 u111 111),Z6802,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1712,Z5847,Z1712,Z1712⟩,⟨Z2427,Z6966,Z2427,Z2427⟩,Z3447⟩,⟨⟨(R u76 Z791 76),(R Z5214 u22 22),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1900,Z6190,Z1900,Z1900⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z7357 u28 28),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5295 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6310 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z7518,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4191 u22 22) u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1132 7),(R (R Z5411 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6634,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z7812 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4584,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5778,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u76 Z2278 76),(R Z6843 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3318⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z5151 u84 84),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1757,Z5986,Z1757,Z1757⟩,⟨(R u57 Z2515 57),(R Z7097 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨Z922,(R (R Z5363 u26 26) u90 90),Z922,Z922⟩,⟨Z1977,Z6386,Z1977,Z1977⟩,⟨Z2827,(R Z7596 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4279 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),Z5473,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6724,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z4639,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u93 Z1591 93),Z5803,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,Z3359⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5172 u84 84),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1805,Z6058,Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7212 u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z5379 u26 26) u90 90),Z969,Z969⟩,⟨(R u71 Z2022 71),Z6474,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,Z7714,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4304 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),Z5508,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2209,Z6753,Z2209,Z2209⟩,(R u121 Z3048 121)⟩,⟨⟨Z531,Z4727,Z531,Z531⟩,⟨(R u1 Z1674 1),Z5827,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2402,Z6901,Z2402,Z2402⟩,Z3417⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6134,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2644 116),(R Z7275 u111 111),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3689⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3911 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1060 93),(R (R Z5395 u26 26) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2064,(R Z6546 u28 28),Z2064,Z2064⟩,⟨Z2877,(R Z7748 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z362 71),Z4359,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,Z5735,Z1370,Z1370⟩,⟨Z2245,Z6814,Z2245,Z2245⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1729,Z5854,Z1729,Z1729⟩,⟨Z2463,Z6987,Z2463,Z2463⟩,Z3471⟩,⟨⟨(R u76 Z802 76),(R Z5261 u22 22),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1908,Z6206,Z1908,Z1908⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7412,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5270 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,Z6230,Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),Z7440,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z194,(R Z4145 u84 84),Z194,Z194⟩,⟨Z1105,(R (R Z5400 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2071,Z6570,Z2071,Z2071⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7754 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4531,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1376,Z5752,Z1376,Z1376⟩,⟨(R (R Z2267 u12 12) u36 36),Z6828,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z591 76),(R Z5093 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u100 Z1740 100),Z5861,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2493,(R Z6997 u28 28),Z2493,Z2493⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3783,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5316 u26 26) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1955,(R Z6338 u111 111),Z1955,Z1955⟩,⟨(R u126 Z2806 126),(R Z7568 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z289,(R Z4223 u22 22),Z289,Z289⟩,⟨(R u7 Z1143 7),(R (R Z5416 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),(R Z7824 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4594,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5788,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u76 Z2284 76),Z6858,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3324⟩,⟨⟨(R u93 Z641 93),(R Z5156 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1787 u36 36),Z6006,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2541 121),(R Z7132 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R (R Z5368 u26 26) u90 90),Z938,Z938⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2834,(R Z7647 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4287 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5480,Z1182,Z1182⟩,⟨Z2186,Z6730,Z2186,Z2186⟩,(R u57 Z3021 57)⟩,⟨⟨Z509,Z4663,Z509,Z509⟩,⟨Z1598,Z5812,Z1598,Z1598⟩,⟨(R (R Z2347 u111 111) u125 125),Z6889,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3378⟩,⟨⟨Z705,(R Z5179 u84 84),Z705,Z705⟩,⟨(R u100 Z1848 100),Z6082,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2613,Z7240,Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5384 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2044,Z6498,Z2044,Z2044⟩,⟨Z2863,(R Z7734 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4310 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),Z5712,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,(R Z6761 u111 111),Z2224,Z2224⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z575 76),(R (R Z5066 u22 22) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1695 65),Z5836,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2413,Z6924,Z2413,Z2413⟩,Z3427⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1866 100),Z6154,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2658,(R Z7322 u28 28),Z2658,Z2658⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5278 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z6246,Z1924,Z1924⟩,⟨Z2746,Z7485,Z2746,Z2746⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z5404 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u100 Z2075 100),(R Z6590 u111 111),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u116 Z2911 116),(R (R Z7760 u28 28) u111 111),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z386,Z4554,Z386,Z386⟩,⟨Z1384,Z5759,Z1384,Z1384⟩,⟨Z2271,Z6834,Z2271,Z2271⟩,Z3255⟩,⟨⟨(R u76 Z595 76),(R Z5141 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u100 Z1750 100),Z5958,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7026,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R (R Z5320 u26 26) u90 90),Z909,Z909⟩,⟨Z1963,Z6358,Z1963,Z1963⟩,⟨(R u126 Z2813 126),(R Z7588 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4269 u26 26) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1149 7),Z5456,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z6690 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),(R Z7843 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4610,Z440,Z440⟩,⟨(R (R u93 Z1499 93) u125 125),Z5794,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6868,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3337⟩,⟨⟨(R u78 Z682 78),(R Z5163 u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1791,Z6026,Z1791,Z1791⟩,⟨(R u121 Z2550 121),Z7163,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5372 u26 26) u90 90),Z943,Z943⟩,⟨(R u7 Z1996 7),Z6426,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,(R Z7690 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4294 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u32 Z1200 32),Z5489,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2191,Z6737,Z2191,Z2191⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z518 u12 12),Z4671,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u32 Z1614 32),Z5816,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6893,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3385⟩,⟨⟨(R u7 Z714 7),(R Z5183 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6102,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2632,(R Z7245 u111 111),Z2632,Z2632⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u22 22),(R (R Z5388 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2054,Z6514,Z2054,Z2054⟩,⟨Z2868,(R Z7740 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z339 7),Z4331,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5716,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2237 u111 111),Z6782,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1703 65),Z5842,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,(R Z6929 u111 111),Z2423,Z2423⟩,Z3443⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R (R Z5206 u22 22) u26 26) u90 90),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1894,Z6178,Z1894,Z1894⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7347,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5289 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,⟨Z2761,Z7497,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4186 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5408 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z6614,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2923 116),(R (R Z7767 u28 28) u111 111),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4564,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1391,Z5772,Z1391,Z1391⟩,⟨(R u76 Z2275 76),(R Z6839 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z599,(R Z5147 u84 84),Z599,Z599⟩,⟨(R u100 Z1754 100),Z5974,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2507,(R Z7050 u111 111),Z2507,Z2507⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5324 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1974,Z6374,Z1974,Z1974⟩,⟨Z2821,(R Z7592 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4275 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5466,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,(R u121 Z2963 121)⟩,⟨⟨(R u78 (R u76 Z467 76) 78),Z4623,(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u32 Z1562 32),Z5799,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6878 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3353⟩,⟨⟨(R u78 Z689 78),(R Z5167 u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u100 Z1796 100),Z6046,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2570,Z7191,Z2570,Z2570⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z5376 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),Z6446,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2852,(R (R Z7694 u28 28) u111 111),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4301 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z5502,Z1224,Z1224⟩,⟨Z2198,Z6747,Z2198,Z2198⟩,(R u121 Z3045 121)⟩,⟨⟨(R u76 Z525 76),Z4711,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1663 1),Z5821,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z6897,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3412⟩,⟨⟨(R u7 Z722 7),(R Z5191 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6122,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2640 116),(R (R Z7254 u28 28) u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3672⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨(R u93 Z1054 93),(R (R Z5392 u26 26) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2059,(R Z6534 u28 28),Z2059,Z2059⟩,⟨Z2874,(R Z7744 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z343 7),Z4343,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z5724,Z1358,Z1358⟩,⟨(R Z2241 u111 111),Z6807,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1717,Z5851,Z1717,Z1717⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,Z3449⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R Z5218 u22 22),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1902,(R Z6194 u28 28),Z1902,Z1902⟩,⟨(R u116 Z2703 116),(R (R Z7359 u28 28) u111 111),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5300 u22 22),Z859,Z859⟩,⟨(R (R Z1950 u46 46) u54 54),Z6314,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),(R Z7523 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4192 u22 22) u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1135 7),(R (R Z5412 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),Z6638,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2945 57),Z7818,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4585,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1484 93),Z5779,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u100 Z2279 100),(R Z6844 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3319⟩,⟨⟨(R u78 Z629 78),(R Z5152 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1763,(R Z5990 u28 28),Z1763,Z1763⟩,⟨(R u57 Z2516 57),(R Z7118 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5364 u26 26) u90 90),Z924,Z924⟩,⟨(R u7 Z1981 7),(R Z6390 u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,(R Z7615 u111 111),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4280 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z5474,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),Z6725,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4646,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u93 Z1592 93),Z5805,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6885,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3372⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5173 u84 84),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1817,(R Z6062 u28 28),Z1817,Z1817⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7216,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R (R Z5380 u26 26) u90 90),Z971,Z971⟩,⟨(R Z2024 u111 111),Z6478,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2856,(R Z7715 u111 111),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4305 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5708,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2210,(R Z6754 u28 28),Z2210,Z2210⟩,(R u121 Z3055 121)⟩,⟨⟨Z535,Z4730,Z535,Z535⟩,⟨(R u1 Z1675 1),Z5829,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2404,Z6904,Z2404,Z2404⟩,Z3418⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5198 u22 22) u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6138,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2645 116),(R Z7284 u111 111),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u93 Z1064 93),(R (R Z5396 u26 26) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u100 Z2067 100),(R Z6550 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2878,(R Z7749 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),Z4366,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z5736,Z1372,Z1372⟩,⟨Z2248,(R Z6815 u111 111),Z2248,Z2248⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1732,Z5856,Z1732,Z1732⟩,⟨Z2472,(R Z6993 u28 28),Z2472,Z2472⟩,Z3472⟩,⟨⟨Z811,(R Z5266 u22 22),Z811,Z811⟩,⟨Z1909,Z6210,Z1909,Z1909⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7413 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5275 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1921,Z6234,Z1921,Z1921⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7446 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5401 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2072,Z6574,Z2072,Z2072⟩,⟨(R u116 Z2905 116),(R Z7755 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4539,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1377,Z5755,Z1377,Z1377⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6829 u28 28),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z592 76),(R Z5095 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u100 Z1741 100),Z5867,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2495,(R (R Z6998 u28 28) u111 111),Z2495,Z2495⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R (R Z5317 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1956,Z6346,Z1956,Z1956⟩,⟨(R u126 Z2807 126),(R Z7578 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4251 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1145 7),(R (R Z5417 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6674,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),(R Z7827 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4596,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5790,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z6864,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3326⟩,⟨⟨(R u93 Z644 93),(R Z5158 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1788 u36 36),Z6010,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2542 121),Z7153,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z5369 u26 26) u90 90),Z940,Z940⟩,⟨(R u7 Z1992 7),Z6414,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,(R (R Z7649 u28 28) u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4288 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u32 Z1187 32),Z5483,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2187,Z6731,Z2187,Z2187⟩,(R u57 Z3022 57)⟩,⟨⟨Z512,Z4666,Z512,Z512⟩,⟨(R Z1604 u96 96),Z5813,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u126 Z2377 126),Z6890,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3380⟩,⟨⟨(R u7 Z707 7),(R Z5180 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1849 100),Z6086,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2625,Z7241,Z2625,Z2625⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5385 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2046,Z6502,Z2046,Z2046⟩,⟨Z2864,(R Z7736 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4311 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5713,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2230,Z6763,Z2230,Z2230⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z576 76),(R (R Z5067 u22 22) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1698 65),Z5837,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,Z6925,Z2417,Z2417⟩,Z3428⟩,⟨⟨Z758,(R (R (R Z5203 u22 22) u26 26) u90 90),Z758,Z758⟩,⟨Z1871,(R Z6158 u111 111),Z1871,Z1871⟩,⟨Z2665,Z7337,Z2665,Z2665⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5282 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,Z6258,Z1925,Z1925⟩,⟨Z2748,Z7490,Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5405 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2076,Z6602,Z2076,Z2076⟩,⟨Z2914,(R Z7762 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z387,Z4556,Z387,Z387⟩,⟨Z1386,Z5760,Z1386,Z1386⟩,⟨(R u76 Z2272 76),Z6835,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u76 Z596 76),(R Z5142 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u100 Z1751 100),Z5962,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7031 u111 111),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,(R Z6362 u28 28),Z1966,Z1966⟩,⟨(R u126 Z2815 126),(R Z7589 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,(R (R Z4271 u26 26) u90 90),Z296,Z296⟩,⟨(R u71 Z1158 71),Z5457,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z6698,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4616,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1553,Z5795,Z1553,Z1553⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u78 Z683 78),(R Z5164 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1792 100),Z6030,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2551 121),(R Z7164 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R Z5373 u26 26) u90 90),Z954,Z954⟩,⟨(R u7 Z1997 7),Z6430,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2849,(R Z7691 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4295 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u32 Z1202 32),Z5493,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2194,Z6741,Z2194,Z2194⟩,(R u57 Z3032 57)⟩,⟨⟨Z519,Z4683,Z519,Z519⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5817,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u126 Z2386 126),Z6894,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨(R u7 Z716 7),(R Z5184 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1853 100),Z6110,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2633,(R Z7248 u28 28),Z2633,Z2633⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5389 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2055 u36 36),Z6518,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2869,(R Z7741 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z340 7),Z4334,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5718,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2238 u111 111),Z6795,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1704 65),Z5844,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2425,Z6940,Z2425,Z2425⟩,Z3445⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R (R (R Z5207 u22 22) u26 26) u90 90),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1897,Z6182,Z1897,Z1897⟩,⟨(R u116 Z2697 116),(R Z7354 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5292 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6302,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),(R Z7512 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z247,(R (R (R Z4189 u22 22) u26 26) u90 90),Z247,Z247⟩,⟨(R Z1128 u94 94),(R (R Z5409 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6618 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2928 u128 128),(R Z7779 u111 111),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4575,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,Z5773,Z1393,Z1393⟩,⟨(R u100 Z2276 100),(R Z6840 u28 28),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5148 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1755,Z5978,Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z7077,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨Z2825,(R Z7593 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4276 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5468,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6720,Z2151,Z2151⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z470 76),Z4627,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1579 u29 29),Z5800,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6880,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3355⟩,⟨⟨(R u78 Z693 78),(R Z5169 u84 84),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1799 100),Z6050,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7202,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z5377 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z6450,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2853,(R Z7696 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4302 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5505,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2204,Z6751,Z2204,Z2204⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z526 76),Z4719,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u1 Z1666 1),Z5824,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6898 u111 111),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3413⟩,⟨⟨(R u7 Z723 7),(R Z5192 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1857 100),Z6126,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2642 116),(R Z7256 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3675⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3885,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1056,(R (R Z5393 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u100 Z2061 100),(R Z6538 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2875,(R (R Z7745 u28 28) u111 111),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z344 7),Z4350,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5730,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,(R Z6808 u28 28),Z2242,Z2242⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1718,Z5852,Z1718,Z1718⟩,⟨Z2459,Z6976,Z2459,Z2459⟩,Z3469⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z5258 u22 22),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1903,Z6198,Z1903,Z1903⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7398,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z5302 u22 22),Z864,Z864⟩,⟨Z1951,Z6318,Z1951,Z1951⟩,⟨(R Z2771 u125 125),(R Z7526 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4195 u22 22),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u7 Z1137 7),(R (R Z5413 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R Z6642 u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2946 57),(R Z7820 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4586,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1485 93),Z5782,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2281 76),(R (R Z6845 u28 28) u111 111),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3321⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5153 u84 84),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u57 Z2518 57),Z7121,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R Z5365 u26 26) u90 90),Z926,Z926⟩,⟨(R u7 Z1984 7),Z6398,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2831,Z7619,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4283 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5477,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6726,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3018⟩,⟨⟨(R u76 Z481 76),Z4647,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1594 93),Z5806,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6886,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3373⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5174 u84 84),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u100 Z1845 100),Z6070,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2590 116),(R Z7217 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R (R Z5381 u26 26) u90 90),Z973,Z973⟩,⟨Z2030,(R Z6482 u111 111),Z2030,Z2030⟩,⟨Z2859,Z7719,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4306 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5709,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2212,Z6757,Z2212,Z2212⟩,(R u121 Z3056 121)⟩,⟨⟨Z545,(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),Z545,Z545⟩,⟨(R u65 Z1689 65),Z5830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2407,Z6905,Z2407,Z2407⟩,Z3422⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5199 u22 22) u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1862 100),Z6142,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2646 116),(R Z7287 u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u93 Z1067 93),(R (R Z5397 u26 26) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u100 Z2068 100),(R Z6554 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2888,(R Z7750 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z364 71),Z4367,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z5738,Z1373,Z1373⟩,⟨Z2254,Z6818,Z2254,Z2254⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1734 u36 36),Z5857,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6994 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3475⟩,⟨⟨(R u1 Z814 1),(R Z5267 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,Z6214,Z1911,Z1911⟩,⟨Z2719,Z7418,Z2719,Z2719⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33623 ok33623)
