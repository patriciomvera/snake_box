import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s20327 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8486421093999130017820) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 8634040106774604464200) (lf 102816082665643) (lf 102816082665643)) (lf 14698586323) (lf 3227973)) (node (node (lf 2214731789) (lf 8633995055385167888428) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856932) (lf 8486511200076538052698) (lf 169328347856932) (lf 169328347856932)) (lf 14832738461) (lf 1116987274916986924)) (node (node (lf 10805780617) (lf 954862084565925940) (lf 10805780617) (lf 10805780617)) (node (lf 34638576148511) (lf 108863999754308) (lf 34638576148511) (lf 34638576148511)) (lf 2040041) (lf 136348770959472)) (node (node (lf 88521223381137) (lf 8043735281518988918842) (lf 88521223381137) (lf 88521223381137)) (lf 114362699792520) (lf 2105565) (lf 8633995044390051610648))) (node (node (node (lf 9463472261) (lf 981870488190664732) (lf 9463472261) (lf 9463472261)) (node (lf 3288703013) (lf 954875278705459276) (lf 3288703013) (lf 3288703013)) (lf 1761367) (lf 3359079)) (node (node (lf 14161191059) (lf 8265123224305089069100) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 828743704423596040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 1008906381418037302)) (node (node (lf 8043618172539877081226) (lf 1116991671688364084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 175926223028256) (lf 876589) (lf 8043555118842196099096)) (node (node (lf 2885984291) (lf 9150639005135377612858) (lf 2885984291) (lf 2885984291)) (lf 8043708269824413548682) (lf 2105593) (lf 8634058094784834912280))) (node (node (node (lf 352267) (lf 8633886968994110799916) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1053954470507790412) (lf 16040468655) (lf 16040468655)) (lf 6510256153) (lf 3383707)) (node (node (lf 117110136283283) (lf 7084387492795500675124) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 855785093665898508) (lf 34638576050203) (lf 34638576050203)) (lf 1859747) (lf 105562445316160)) (node (node (lf 121506840682637) (lf 8486457137089800208438) (lf 121506840682637) (lf 121506840682637)) (lf 13624729795) (lf 974899) (lf 6863008534118911098904)) (node (node (lf 1417381) (lf 8265096213702441074752) (lf 1417381) (lf 1417381)) (lf 5436465227) (lf 3326223) (lf 8633850931400998748188))) (node (node (node (lf 7526974222789667537028) (lf 8043645201829859950636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460881) (lf 1035944470044786772) (lf 12953460881) (lf 12953460881)) (lf 122610245066907) (lf 837755301926486044)) (node (node (lf 7822230220957885309060) (lf 7896107282434980642868) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107381) (lf 828755800259641370) (lf 12685107381) (lf 12685107381)) (lf 9076870068535266394310) (lf 1008923973604081750)) (node (node (lf 1564831) (lf 1053942375879884854) (lf 1564831) (lf 1564831)) (lf 1035941177416278210) (lf 7986798647) (lf 7527136356769936703512)) (node (node (lf 12416589989) (lf 1053947873438023744) (lf 12416589989) (lf 12416589989)) (lf 62128917192777) (lf 3506485) (lf 9150422815860589019164)))) (node (node (node (node (lf 1204363) (lf 8043735265026314502172) (lf 1204363) (lf 1204363)) (node (lf 129205167022243) (lf 9150566955237920948296) (lf 129205167022243) (lf 129205167022243)) (lf 14430134467) (lf 3424597)) (node (node (lf 10805715085) (lf 8043735273822407524396) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 8634112174264247173210) (lf 99517816152213) (lf 99517816152213)) (lf 123710025195735) (lf 981883684142137396)) (node (node (lf 50029859676187) (lf 963869283820683316) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691372703) (lf 936859785516154954) (lf 106115691372703) (lf 106115691372703)) (lf 7181459499) (lf 7822122132363240767512)) (node (node (lf 123705863938193) (lf 9150539925943575281722) (lf 123705863938193) (lf 123705863938193)) (lf 1663051) (lf 17248936159) (lf 8043735262827291246616))) (node (node (node (lf 11074117765) (lf 9150593952646429409308) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 8634040108973627719756) (lf 95119232770189) (lf 95119232770189)) (lf 6510272597) (lf 3359091)) (node (node (lf 12013756563) (lf 8634085127377715462188) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 891813890416492552) (lf 12416639129) (lf 12416639129)) (lf 123710025113761) (lf 864793392365174842)) (node (node (lf 15944730714125) (lf 7822320307239519846454) (lf 15944730714125) (lf 15944730714125)) (lf 141300197744801) (lf 1957999) (lf 9150359763266782461976)) (node (node (lf 11476983971) (lf 7896107289032050409536) (lf 11476983971) (lf 11476983971)) (lf 44535388921925) (lf 17249018049) (lf 8634085116382599184408))) (node (node (node (lf 1400971) (lf 7527091331768779194412) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 8486466160781729382484) (lf 12819226791) (lf 12819226791)) (lf 8120967241) (lf 774702708119928856)) (node (node (lf 99516071190661) (lf 837768494254080052) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414162721943142426) (lf 1044936278015803404) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15772442787) (lf 109960491827272)) (node (node (lf 8117414157133615939724) (lf 8043744286519220420662) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 15235375299) (lf 2023651) (lf 819738702581776408)) (node (node (lf 12148121765) (lf 9150539929242110165056) (lf 12148121765) (lf 12148121765)) (lf 14027448519) (lf 3440925) (lf 8633886960198017777692))) (node (node (node (lf 1187979) (lf 7527172396562072010796) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 8486484176279750525014) (lf 3959857203) (lf 3959857203)) (lf 999920078253801626) (lf 1008892087766876188)) (node (node (lf 14429905049) (lf 9150485879449511854132) (lf 14429905049) (lf 14429905049)) (node (lf 12953559213) (lf 909828290133966874) (lf 12953559213) (lf 12953559213)) (lf 9076870068535266164902) (lf 1117010364661170262)) (node (node (lf 35736342749213) (lf 7822284280641524072506) (lf 35736342749213) (lf 35736342749213)) (lf 1646665) (lf 2023655) (lf 864774698855563288)) (node (node (lf 15637880997) (lf 8633995070778330677320) (lf 15637880997) (lf 15637880997)) (lf 123709085573321) (lf 3424567) (lf 8265006121918684200988)))) (node (node (node (node (lf 1597587) (lf 9150539909450900865052) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 9150593976835685220424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1744981) (lf 3391835)) (node (node (lf 14026940553) (lf 954857686519414828) (lf 14026940553) (lf 14026940553)) (node (lf 846776247694688404) (lf 1117012562409291866) (lf 846776247694688404) (lf 846776247694688404)) (lf 15101321431) (lf 98965375549492)) (node (node (lf 102814874558611) (lf 9150566944242804670516) (lf 102814874558611) (lf 102814874558611)) (lf 12819325111) (lf 131407411765419) (lf 702645112269930520)) (node (node (lf 123708011454617) (lf 9150548933142830039098) (lf 123708011454617) (lf 123708011454617)) (lf 129206509478091) (lf 16577847487) (lf 954846691403137048))) (node (node (node (lf 79791760533807327459983364) (lf 9150638988642703196188) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 8634058123372137234508) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510272585) (lf 3408249)) (node (node (lf 46731190542357) (lf 1035922479812231212) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 936823494653018120) (lf 12416622745) (lf 12416622745)) (lf 9445746397716005126304) (lf 102263910432826)) (node (node (lf 1279038238836817932) (lf 8633977046484216512566) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 7121298999747529801888) (lf 16040943791) (lf 7527082313574408159256)) (node (node (lf 1351717) (lf 7822338327135587500096) (lf 1351717) (lf 1351717)) (lf 42336231399437) (lf 3449251) (lf 1053925883205468184))) (node (node (node (lf 81000834017446539126980612) (lf 8633895976193365557292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 8265123246295321624660) (lf 62126769446957) (lf 62126769446957)) (lf 12691792315561036808216) (lf 864774700667502616)) (node (node (lf 117108525670533) (lf 7822284277342989189172) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 828750302298767380) (lf 105015911211163) (lf 105015911211163)) (lf 15571108004) (lf 112159515082828)) (node (node (lf 4228112411) (lf 8486484158687564480566) (lf 4228112411) (lf 4228112411)) (lf 11953832472922519257092) (lf 1859763) (lf 7822257240352062128152)) (node (node (lf 12282355879) (lf 8265123235300205346880) (lf 12282355879) (lf 12282355879)) (lf 14966972619) (lf 3227941) (lf 8264961085922410414108))) (node (node (node (lf 1302667) (lf 8265042159511796252716) (lf 1302667) (lf 1302667)) (node (lf 12148170899) (lf 8634085150467459645526) (lf 12148170899) (lf 12148170899)) (lf 14832853205) (lf 810742500255236140)) (node (node (lf 117659959230610) (lf 8633995059783214399540) (lf 117659959230610) (lf 117659959230610)) (node (lf 12684992669) (lf 909828290536620064) (lf 12684992669) (lf 12684992669)) (lf 62129454243913) (lf 119856096477274)) (node (node (lf 53330676293661) (lf 8043681238323460374586) (lf 53330676293661) (lf 53330676293661)) (lf 5436416071) (lf 16577781943) (lf 7896107267041817853976)) (node (node (lf 828759099600830600) (lf 8043735289215570313288) (lf 828759099600830600) (lf 828759099600830600)) (lf 123709085524113) (lf 3440955) (lf 7822320292945868685340)))) (node (node (node (node (lf 1409359877) (lf 963856089681149980) (lf 1409359877) (lf 1409359877)) (node (lf 3288703019) (lf 1117002666804641864) (lf 3288703019) (lf 3288703019)) (lf 120960574963860) (lf 3408225)) (node (node (lf 1812111379) (lf 8486466138791496826924) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759832092722) (lf 1053968764158951526) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 14967070879) (lf 900819990360948790)) (node (node (lf 120409073868947) (lf 9150593965840568942644) (lf 120409073868947) (lf 120409073868947)) (lf 12819292319) (lf 130857655943338) (lf 7084324427007554584600)) (node (node (lf 8265006124671624773784) (lf 1008908578629353530) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 120410416439491) (lf 140753999085758) (lf 8634040080386325397528))) (node (node (node (lf 13490135177) (lf 7822230229749414133804) (lf 13490135177) (lf 13490135177)) (node (lf 3288719403) (lf 1008918474234003532) (lf 3288719403) (lf 3288719403)) (lf 5839069209) (lf 3506553)) (node (node (lf 99516071190675) (lf 1116987273641852972) (lf 99516071190675) (lf 99516071190675)) (node (lf 136902151184537) (lf 828747003226963980) (lf 136902151184537) (lf 136902151184537)) (lf 7181492323) (lf 954868683447631936)) (node (node (lf 121506840682651) (lf 8633995060882726027318) (lf 121506840682651) (lf 121506840682651)) (lf 9445602264933327044768) (lf 7584161873) (lf 8264952076524132401176)) (node (node (lf 11611185315) (lf 8633995066380284166208) (lf 11611185315) (lf 11611185315)) (lf 114362968260748) (lf 3227913) (lf 7379472334386467536924))) (node (node (node (lf 112710479093893) (lf 8486340038001930223660) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460911) (lf 8634085149367948017748) (lf 12953460911) (lf 12953460911)) (lf 1558297154224275482) (lf 1116976279800709144)) (node (node (lf 7822122132367603810436) (lf 8633941016587685855284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855787295844155546) (lf 936849887495585812) (lf 855787295844155546) (lf 855787295844155546)) (lf 108203214782563847118798886) (lf 1008922874092453972)) (node (node (lf 14966595743) (lf 8486511180285328752694) (lf 14966595743) (lf 14966595743)) (lf 127007486189767) (lf 8121147495) (lf 8633913979596758794264)) (node (node (lf 11208532105) (lf 8486511185782886891584) (lf 11208532105) (lf 11208532105)) (lf 1712209) (lf 3309873) (lf 8043618171436002656284))) (node (node (node (lf 1695903) (lf 7822338316140471222316) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 1035945569556414550) (lf 12550824099) (lf 12550824099)) (lf 15101305037) (lf 1008900883859898412)) (node (node (lf 2214797333) (lf 8043735278220454035508) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244527) (lf 909828291207708714) (lf 35738356244527) (lf 35738356244527)) (lf 15638257865) (lf 126453166243942)) (node (node (lf 123705863954589) (lf 7822338323837052616762) (lf 123705863954589) (lf 123705863954589)) (lf 44535120437257) (lf 140754200477928) (lf 900803495874592792)) (node (node (lf 1044936280432214152) (lf 954873079682203720) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1008921229187940496) (lf 3440961) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 1204357) (lf 8633995046589074866204) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 963880278936961096) (lf 129204227498147) (lf 129204227498147)) (lf 14295916739) (lf 3342663)) (node (node (lf 3288604689) (lf 918828889500385324) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856916) (lf 8634085152666482901082) (lf 169328347856916) (lf 169328347856916)) (lf 1826911) (lf 819754097556504628)) (node (node (lf 12416458905) (lf 9150539922645040398388) (lf 12416458905) (lf 12416458905)) (node (lf 106115691405495) (lf 111063023042628) (lf 106115691405495) (lf 106115691405495)) (lf 1908937) (lf 6346382606463792283672)) (node (node (lf 106113677893785) (lf 8265096210403906191418) (lf 106113677893785) (lf 106113677893785)) (lf 1044949476249747592) (lf 2105533) (lf 918817894384107544))) (node (node (node (lf 10000343173) (lf 9150566931048665137180) (lf 10000343173) (lf 10000343173)) (node (lf 3288702989) (lf 9150539935839179931724) (lf 3288702989) (lf 3288702989)) (lf 14967038163) (lf 3457383)) (node (node (lf 1269907) (lf 8634058105779951190060) (lf 1269907) (lf 1269907)) (node (lf 12416639157) (lf 828747002958528520) (lf 12416639157) (lf 12416639157)) (lf 6510338081) (lf 1053942377691824182)) (node (node (lf 1286173) (lf 837769593765707830) (lf 1286173) (lf 1286173)) (lf 175926222913568) (lf 925773) (lf 8264916047727113371672)) (node (node (lf 11476967587) (lf 1116994970223247418) (lf 11476967587) (lf 11476967587)) (lf 8634004080183119200394) (lf 2105569) (lf 981868289167409176))) (node (node (node (lf 614411) (lf 810742498443296812) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 9150639015030982262860) (lf 11745452199) (lf 11745452199)) (lf 8120868937) (lf 102263909990407)) (node (node (lf 86321931657349) (lf 7822257255745224917044) (lf 86321931657349) (lf 86321931657349)) (node (lf 1414164371814629418) (lf 101164465553420) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15772475619) (lf 1116998270033264704)) (node (node (lf 6936696433977169445004) (lf 8634031089679745056822) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 14161600707) (lf 811059) (lf 7527091320773662916632)) (node (node (lf 1482917) (lf 8486457142587358347328) (lf 1482917) (lf 1482917)) (lf 5302214727) (lf 3227925) (lf 7822230220953321111580))) (node (node (node (lf 7527046280383705464964) (lf 8633941012189639344172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 1053958868554301524) (lf 864788446912544912) (lf 864788446912544912)) (lf 122610245001371) (lf 864776899690758172)) (node (node (lf 12282175635) (lf 8265042163909842763828) (lf 12282175635) (lf 12282175635)) (node (lf 12685107373) (lf 828759098794573850) (lf 12685107373) (lf 12685107373)) (lf 9076870068535266394278) (lf 1035945571368353878)) (node (node (lf 1826975) (lf 9150639002936354357302) (lf 1826975) (lf 1826975)) (lf 1035945575462789314) (lf 2040055) (lf 7822284261949826400280)) (node (node (lf 11879620745) (lf 9150639008433912496192) (lf 11879620745) (lf 11879620745)) (lf 101553901283135817486237712) (lf 3522869) (lf 7379562406379015110684)))) (node (node (node (node (lf 1335435) (lf 8265096193911231774748) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 8486511190180933402696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14430134419) (lf 3490133)) (node (node (lf 11879456909) (lf 8265096202707324796972) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571364) (lf 1035947768579670106) (lf 846777897163571364) (lf 846777897163571364)) (lf 123710025195727) (lf 1008905281906409524)) (node (node (lf 50031738724379) (lf 8265123228703135580212) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575607) (lf 936857579513495620) (lf 12953575607) (lf 12953575607)) (lf 7181262891) (lf 8043483061248158040088)) (node (node (lf 123708011454621) (lf 8265105217603160948794) (lf 123708011454621) (lf 123708011454621)) (lf 58829979623499) (lf 17248936127) (lf 8265096191712208519192))) (node (node (node (lf 11074183301) (lf 1035913683719208988) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 963882477960216652) (lf 103915460059277) (lf 103915460059277)) (lf 5839167561) (lf 3391859)) (node (node (lf 14161240211) (lf 1008900882047959084) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 909828288926007304) (lf 16711622839) (lf 16711622839)) (lf 1153045214564942032) (lf 954865384912748602)) (node (node (lf 18143888187405) (lf 8043681236124437119030) (lf 18143888187405) (lf 18143888187405)) (lf 106115557171361) (lf 62129856929895) (lf 6862999526919656341528)) (node (node (lf 12013887651) (lf 8043681241621995257920) (lf 12013887651) (lf 12013887651)) (lf 5436448843) (lf 17248821441) (lf 1008889886931681304))) (node (node (node (lf 1663115) (lf 7822239236948668891180) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 8634040113371674230868) (lf 16040452263) (lf 16040452263)) (lf 6510157849) (lf 810731499300257799)) (node (node (lf 117108257235077) (lf 9150422829054728552500) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559979) (lf 5903651739295679725588) (lf 105016045559979) (lf 105016045559979)) (lf 15638225061) (lf 1117002668079775816)) (node (node (lf 8117414155484147122316) (lf 8634040096878999814198) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1017928978064261315) (lf 2023635) (lf 9150404799263056248856)) (node (node (lf 11611185285) (lf 8265105220901695832128) (lf 11611185285) (lf 11611185285)) (lf 14966989007) (lf 3490077) (lf 810733702350274588))) (node (node (node (lf 1302673) (lf 7822320301741961707564) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 8634058128869695373398) (lf 3959873587) (lf 3959873587)) (lf 990912328639266970) (lf 1053928084040663068)) (node (node (lf 14429905043) (lf 7822338320538517733428) (lf 14429905043) (lf 14429905043)) (node (lf 12953559197) (lf 1044936278955327514) (lf 12953559197) (lf 12953559197)) (lf 9076870067985174806694) (lf 1008926172627337306)) (node (node (lf 35736342732825) (lf 8265006138411358617658) (lf 35736342732825) (lf 35736342732825)) (lf 44535120453701) (lf 2023639) (lf 9150449835259330035736)) (node (node (lf 15637717129) (lf 918844282663174216) (lf 15637717129) (lf 15637717129)) (lf 123709085556937) (lf 3522871) (lf 8633941003393546321948)))) (node (node (node (node (lf 1597603) (lf 8265105201110486532124) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1035937872975020104) (lf 1417261) (lf 1417261)) (lf 5704933397) (lf 3440987)) (node (node (lf 11879587985) (lf 9150539918246993887276) (lf 11879587985) (lf 11879587985)) (node (lf 846777897163456660) (lf 1053965465624068192) (lf 846777897163456660) (lf 846777897163456660)) (lf 15101321423) (lf 1116991672963498036)) (node (node (lf 120407060603027) (lf 8486511179185817124916) (lf 120407060603027) (lf 120407060603027)) (lf 12819325103) (lf 129207851638955) (lf 9150287705672744402968)) (node (node (lf 123708011454609) (lf 981886980865081402) (lf 123708011454609) (lf 123708011454609)) (lf 120410282221763) (lf 16577716415) (lf 9150539907251877609496))) (node (node (node (lf 10268778629) (lf 1116978477548830748) (lf 10268778629) (lf 10268778629)) (node (lf 846773498580123788) (lf 981896876469731404) (lf 846773498580123788) (lf 846773498580123788)) (lf 8120967255) (lf 3424633)) (node (node (lf 46732801155093) (lf 9150620983040286703660) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 7674737322161552801800) (lf 16711622837) (lf 16711622837)) (lf 1153045214564843680) (lf 1116994971498381370)) (node (node (lf 1279039888305586188) (lf 900819988549009462) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 9445602264933595545776) (lf 16040911055) (lf 7822230218754297856024)) (node (node (lf 1315075282931302404) (lf 7896125303430559924288) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 5167996941) (lf 3547567) (lf 9150638986443679940632))) (node (node (node (lf 95118293082253) (lf 819749697698054188) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124826914795126800) (lf 981901274516242516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1794139) (lf 900803497686532120)) (node (node (lf 117110136348821) (lf 7896071253637961613364) (lf 117110136348821) (lf 117110136348821)) (node (lf 102816351084699) (lf 7010483405318030360596) (lf 102816351084699) (lf 102816351084699)) (lf 1851556) (lf 1117004867103031372)) (node (node (lf 10805829787) (lf 8634058111277509328950) (lf 10805829787) (lf 10805829787)) (lf 56630687899719) (lf 1728691) (lf 7896044216647034552344)) (node (node (lf 15503646887) (lf 8634058116775067467840) (lf 15503646887) (lf 15503646887)) (lf 16040714443) (lf 3244331) (lf 9150404801462079504412))) (node (node (node (lf 1433739) (lf 8633977040986658373676) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 1008923971792142422) (lf 12550856883) (lf 12550856883)) (lf 14832853197) (lf 819749699509993516)) (node (node (lf 117659959279768) (lf 918833287546896436) (lf 117659959279768) (lf 117659959279768)) (node (lf 7084401006900703232156) (lf 936849888300892192) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66527500755017) (lf 1117012563684425818)) (node (node (lf 53330676293657) (lf 8265042167208377647162) (lf 53330676293657) (lf 53330676293657)) (lf 44535120453641) (lf 16577650871) (lf 8043681219631762702360)) (node (node (lf 1044931881714614408) (lf 8265096218100487585864) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1008921229322191048) (lf 3506491) (lf 7896107269240841109532)))) (node (node (node (node (lf 4630618117) (lf 9150548916650155622428) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 7896161338824648720460) (lf 24741897609229) (lf 24741897609229)) (lf 14295908500) (lf 3490145)) (node (node (lf 1220755) (lf 8634040091381441675308) (lf 1220755) (lf 1220755)) (node (lf 12819292339) (lf 9150639029324633423974) (lf 12819292339) (lf 12819292339)) (lf 14967038159) (lf 918834388870463542)) (node (node (lf 6862900449933387776138) (lf 8634112153373526245428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 7084410014100092207262) (lf 129207784521898) (lf 7379472332187444281368)) (node (node (lf 8265006124671624773776) (lf 9150593969139103825978) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 129206509461699) (lf 140753998954686) (lf 963853890657894424))) (node (node (node (lf 900803498022609028) (lf 8043591158634331406380) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288719399) (lf 9150593979034708475980) (lf 3288719399) (lf 3288719399)) (lf 8120885273) (lf 3539321)) (node (node (lf 117108257235091) (lf 7084369478396991160372) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 7010456379322219577356) (lf 16711622809) (lf 16711622809)) (lf 1892579) (lf 963875882702389312)) (node (node (lf 86322065875085) (lf 918834387058524214) (lf 86322065875085) (lf 86322065875085)) (lf 9445602263833815416992) (lf 7584161841) (lf 8633886957998994522136)) (node (node (lf 12148056227) (lf 918839884616663104) (lf 12148056227) (lf 12148056227)) (lf 990906280989769868) (lf 3178765) (lf 7822194192156302082076))) (node (node (node (lf 112711552835717) (lf 8633913990591875072044) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 1008922872280514644) (lf 12953460909) (lf 12953460909)) (lf 1558297154224209946) (lf 774704907143184412)) (node (node (lf 7822230220957885309074) (lf 864790092018352180) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 846779546229620890) (lf 1044936278552674324) (lf 846779546229620890) (lf 846779546229620890)) (lf 128108608643271) (lf 1053958870366240852)) (node (node (lf 1302683) (lf 8634085132875273601078) (lf 1302683) (lf 1302683)) (lf 127008023060679) (lf 8121147479) (lf 837753101091291160)) (node (node (lf 15637733541) (lf 8634085138372831739968) (lf 15637733541) (lf 15637733541)) (lf 53331750395977) (lf 3375413) (lf 8264979100320919928860))) (node (node (node (lf 1695919) (lf 7896125292435443646508) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 1053959968065929302) (lf 12550824083) (lf 12550824083)) (lf 15101304989) (lf 1035922481624170540)) (node (node (lf 10805780629) (lf 8265096207105371308084) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244511) (lf 1044936280029069354) (lf 35738356244511) (lf 35738356244511)) (lf 1908967) (lf 1117019160754192486)) (node (node (lf 106113677910169) (lf 7896125300132025040954) (lf 106113677910169) (lf 106113677910169)) (lf 4899512329) (lf 1153058410315186360) (lf 9150485864056349065240)) (node (node (lf 1400875) (lf 9150539933640156676168) (lf 1400875) (lf 1400875)) (lf 6107603027) (lf 3506497) (lf 7822338307344378200092))))) (node (node (node (node (node (lf 1335429) (lf 918820093407363100) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 9150548940839411433544) (lf 129205167038635) (lf 129205167038635)) (lf 14295916691) (lf 3244363)) (node (node (lf 5436219409) (lf 9150503889449974857772) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 1008926170815397978) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 53332690034767) (lf 918833289358835764)) (node (node (lf 828750302635262088) (lf 8265105214304626065460) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691405471) (lf 114361557975108) (lf 106115691405471) (lf 106115691405471)) (lf 16712016073) (lf 6862891440528599253016)) (node (node (lf 123705863938201) (lf 8634031091878768312378) (lf 123705863938201) (lf 123705863938201)) (lf 127556839325832) (lf 1810621) (lf 9150503878454858579992))) (node (node (node (lf 11074084997) (lf 8634085118581622439964) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 8265105227498765598796) (lf 3020201997) (lf 3020201997)) (lf 14967038151) (lf 3285391)) (node (node (lf 1466515) (lf 981879284283686956) (lf 1466515) (lf 1466515)) (node (lf 12953526455) (lf 828750301493461000) (lf 12953526455) (lf 12953526455)) (lf 1585320401457250336) (lf 100064887177270)) (node (node (lf 18143888236565) (lf 9150422830154240180278) (lf 18143888236565) (lf 18143888236565)) (lf 106115691421857) (lf 925741) (lf 8633850929201975492632)) (node (node (lf 12013838499) (lf 7527172407557188288576) (lf 12013838499) (lf 12013838499)) (lf 8634058124478226456714) (lf 2105537) (lf 9150566928849641881624))) (node (node (node (lf 1155211) (lf 9150395803058917769260) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1117004865827897420) (lf 12819226795) (lf 12819226795)) (lf 5704851481) (lf 116557561364487)) (node (node (lf 99516339658901) (lf 8264979113515059462196) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414164371814629402) (lf 909828289194442764) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15504007363) (lf 981894679258415176)) (node (node (lf 8117288054694580748428) (lf 954863184077553718) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 15235342531) (lf 679987) (lf 7822239225953552613400)) (node (node (lf 1351813) (lf 8634031095177303195712) (lf 1351813) (lf 1351813)) (lf 6375989323) (lf 3375389) (lf 8043591149838238384156))) (node (node (node (lf 7527046286980775231620) (lf 864785693971841068) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 9150639019429028773972) (lf 1466419) (lf 1466419)) (lf 999920078253867210) (lf 954848892238331932)) (node (node (lf 14429659283) (lf 8633977045384704884788) (lf 14429659283) (lf 14429659283)) (node (lf 12685107357) (lf 855785094605422618) (lf 12685107357) (lf 12685107357)) (lf 8781695141208057757862) (lf 1053959969877868630)) (node (node (lf 14966841503) (lf 1116992771199991862) (lf 14966841503) (lf 14966841503)) (lf 1035945575865450695) (lf 16712130775) (lf 7896071238244798824472)) (node (node (lf 15637815461) (lf 1116998268758130752) (lf 15637815461) (lf 15637815461)) (lf 114912858317001) (lf 3359031) (lf 7822284264148849655836)))) (node (node (node (node (lf 1597579) (lf 8634031075386093895708) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 8634085142770878251080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14698569923) (lf 3293529)) (node (node (lf 14026940557) (lf 8486457131592242069548) (lf 14026940557) (lf 14026940557)) (node (lf 846777897163571348) (lf 1053962167089184858) (lf 846777897163571348) (lf 846777897163571348)) (lf 15101321435) (lf 1053941278180196404)) (node (node (lf 102815008792731) (lf 8634058110177997701172) (lf 102815008792731) (lf 102815008792731)) (lf 12953575599) (lf 131407411962059) (lf 8264843990133075312664)) (node (node (lf 106113677861009) (lf 8634040099078023069754) (lf 106113677861009) (lf 106113677861009)) (lf 99740291179273090748661770) (lf 17248805055) (lf 8486457120597125791768))) (node (node (node (lf 73735) (lf 9150620974244193681436) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 8265123241897275113548) (lf 103915460010125) (lf 103915460010125)) (lf 8120885333) (lf 3252619)) (node (node (lf 1220629) (lf 9150593961442522431532) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 936849886690279432) (lf 136901614297241) (lf 136901614297241)) (lf 1013431976714698912) (lf 981886982677020730)) (node (node (lf 1279039888305635348) (lf 8265042165009354391606) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 106115557105825) (lf 16040943847) (lf 7084360455804573614104)) (node (node (lf 15235113123) (lf 8265042170506912530496) (lf 15235113123) (lf 15235113123)) (lf 44535388921869) (lf 3318163) (lf 9150593950447406153752))) (node (node (node (lf 1155085) (lf 7896026213243641315372) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 963886876006727764) (lf 16040583343) (lf 16040583343)) (lf 8120967193) (lf 810731499300257803)) (node (node (lf 117110136316053) (lf 7379562419573154644020) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559963) (lf 828747003763834900) (lf 105016045559963) (lf 105016045559963)) (lf 1900770) (lf 981896878281670732)) (node (node (lf 8117414157133615890572) (lf 963870383332311094) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 46734412161093) (lf 2023603) (lf 7379535382582227583000)) (node (node (lf 12148056197) (lf 8634040102376557953088) (lf 12148056197) (lf 12148056197)) (lf 16040730831) (lf 3522845) (lf 9150395794262824747036))) (node (node (node (lf 1433745) (lf 7896107278036934131756) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 981902374027870294) (lf 12282405043) (lf 12282405043)) (lf 999919527894007962) (lf 85771236016156)) (node (node (lf 100066162573458) (lf 7896125296833490157620) (lf 100066162573458) (lf 100066162573458)) (node (lf 12685058221) (lf 855785095008075808) (lf 12685058221) (lf 12685058221)) (lf 1908841) (lf 1035947770391609434)) (node (node (lf 53328528777241) (lf 9150449853951027707962) (lf 53328528777241) (lf 53328528777241)) (lf 4899528773) (lf 2023607) (lf 7527172385566955733016)) (node (node (lf 15637881009) (lf 9150503904843137646664) (lf 15637881009) (lf 15637881009)) (lf 114912724066449) (lf 3359035) (lf 864776897878818844)))) (node (node (node (node (lf 873787397950750852) (lf 8486466129995403804700) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055131685) (lf 1053952271484534856) (lf 26941055131685) (lf 26941055131685)) (lf 1531270608053633044) (lf 3490139)) (node (node (lf 14027071633) (lf 8043744281021662281772) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 9150639026026098540640) (lf 1499191) (lf 1499191)) (lf 15101321375) (lf 837769595577647158)) (node (node (lf 120409073885339) (lf 8634085131775761973300) (lf 120409073885339) (lf 120409073885339)) (lf 12819325087) (lf 130857656139978) (lf 6641602569237720039448)) (node (node (lf 7084274890716363292816) (lf 9150566947541339553850) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 129206375243971) (lf 16040845503) (lf 8265105198911463276568))) (node (node (node (lf 13490004101) (lf 7379508371979579588652) (lf 13490004101) (lf 13490004101)) (node (lf 846771849111306380) (lf 9150566957436944203852) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510272537) (lf 3449251)) (node (node (lf 46732801187861) (lf 1053936878321745964) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 828743704692031500) (lf 12953526425) (lf 12953526425)) (lf 1153045214430625952) (lf 900825487919087680)) (node (node (lf 88521223397525) (lf 9150485880549023481910) (lf 88521223397525) (lf 88521223397525)) (lf 9445602264933595545760) (lf 16040911023) (lf 7896017195049270280216)) (node (node (lf 11611185315) (lf 8043699256020504772672) (lf 11611185315) (lf 11611185315)) (lf 44535388872717) (lf 3383707) (lf 1116976278525575192))) (node (node (node (lf 112710479126669) (lf 7527109346167288709164) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 9150566961834990714964) (lf 11879702701) (lf 11879702701)) (lf 52232909840411) (lf 954846693215076376)) (node (node (lf 117110136283269) (lf 8265006135112823734324) (lf 117110136283269) (lf 117110136283269)) (node (lf 855787295844221098) (lf 855785094202769428) (lf 855787295844221098) (lf 855787295844221098)) (lf 1900708) (lf 963886877818667092)) (node (node (lf 1319071) (lf 981884781841825846) (lf 1319071) (lf 1319071)) (lf 98530627489893313900199942) (lf 135255098540210) (lf 8264979098121896673304)) (node (node (lf 1035927981531652258) (lf 981890279399964736) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 16040714439) (lf 3244337) (lf 7084387479601361141788))) (node (node (node (lf 1695883) (lf 900814490990870572) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 9150593984532266614870) (lf 12282388643) (lf 12282388643)) (lf 14832853149) (lf 837764098019508268)) (node (node (lf 117659959279762) (lf 9150503893848021368884) (lf 117659959279762) (lf 117659959279762)) (node (lf 1564735) (lf 999900283084193824) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 123154631360608)) (node (node (lf 87046200935750735069642768) (lf 900822187572265018) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4899528713) (lf 2039929) (lf 8265042148516679974936)) (node (node (lf 1044936279761125512) (lf 8486457146985404858440) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 941365585509941392) (lf 3375425) (lf 8265042150715703230492)))) (node (node (node (node (lf 2483200005) (lf 8265123215508996046876) (lf 2483200005) (lf 2483200005)) (node (lf 3020251173) (lf 8265096220299510841420) (lf 3020251173) (lf 3020251173)) (lf 120960574963860) (lf 3514795)) (node (node (lf 10403094675) (lf 963864885774172204) (lf 10403094675) (lf 10403094675)) (node (lf 12819292327) (lf 1117019159479058534) (lf 12819292327) (lf 12819292327)) (lf 14967038111) (lf 954863185889493046)) (node (node (lf 8043492070650799079562) (lf 1053941276368257076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1581121) (lf 925803) (lf 7822194189957278826520)) (node (node (lf 8265006124671624741008) (lf 1035930176393625658) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 129207314800843) (lf 140753462083774) (lf 9150548914451132366872))) (node (node (node (lf 1138699) (lf 8264952087519248678956) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 8634112166567665778764) (lf 11879702699) (lf 11879702699)) (lf 6510256201) (lf 3187075)) (node (node (lf 99516339626131) (lf 8264961099116549947444) (lf 99516339626131) (lf 99516339626131)) (node (lf 9150449853405433594008) (lf 828750301761896460) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1925347) (lf 981890281211904064)) (node (node (lf 103914654638229) (lf 8043735279319965663286) (lf 103914654638229) (lf 103914654638229)) (lf 5033730115) (lf 7583965233) (lf 810731503327019032)) (node (node (lf 12148121765) (lf 7896161332227578953792) (lf 12148121765) (lf 12148121765)) (lf 120960038027404) (lf 3244301) (lf 8043555121041219354652))) (node (node (node (lf 112711552966797) (lf 837764096207568940) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 9150593983432754987092) (lf 11879686289) (lf 11879686289)) (lf 1558295504352788506) (lf 810733704162213916)) (node (node (lf 7822230218758660702340) (lf 9150449850652492824628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855786745484361882) (lf 828750302701420570) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407277777095) (lf 116557561593940)) (node (node (lf 12819095707) (lf 9150593966940080570422) (lf 12819095707) (lf 12819095707)) (lf 118211393151171) (lf 8121147447) (lf 9150422813661565763608)) (node (node (lf 15637815463) (lf 1008911877164236864) (lf 15637815463) (lf 15637815463)) (lf 62127843418185) (lf 3391797) (lf 8633913981795782049820))) (node (node (node (lf 927837191354318986) (lf 8043699245025388494892) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 6863008549520194945170) (lf 9150639020528540401750) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832804045) (lf 1053936880133685292)) (node (node (lf 10268876937) (lf 8486457135990288580660) (lf 10268876937) (lf 10268876937)) (node (lf 35738356211759) (lf 1044936280431722544) (lf 35738356211759) (lf 35738356211759)) (lf 15638257865) (lf 128652189499498)) (node (node (lf 123705863954585) (lf 8633995063081749282874) (lf 123705863954585) (lf 123705863954585)) (lf 5436416009) (lf 140754200477880) (lf 7822338305145354944536)) (node (node (lf 58827831877675) (lf 8265105225299742343240) (lf 58827831877675) (lf 58827831877675)) (lf 6107619411) (lf 3522881) (lf 7896125283639350624284))))) (node (node (node (node (node (lf 1597573) (lf 7896161312436369653788) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 8265123239698251857992) (lf 129205167055019) (lf 129205167055019)) (lf 14698602707) (lf 3178833)) (node (node (lf 9731940489) (lf 7896161321232462676012) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 9150593986731289870426) (lf 169328347742228) (lf 169328347742228)) (lf 12913153249393488019486) (lf 954862086377865268)) (node (node (lf 1269787) (lf 8634040095779488186420) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 936857586492899398) (lf 12953575611) (lf 12953575611)) (lf 1925227) (lf 7379400274593406222360)) (node (node (lf 106113677893777) (lf 954865383100809274) (lf 106113677893777) (lf 106113677893777)) (lf 127557309112456) (lf 17181671612) (lf 7896161310237346398232))) (node (node (node (lf 10000375941) (lf 1008892085954936860) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059301) (lf 8486466156383682871372) (lf 103915460059301) (lf 103915460059301)) (lf 1108007568553951430) (lf 3482023)) (node (node (lf 1728659) (lf 9150566939844758159404) (lf 1728659) (lf 1728659)) (node (lf 136902151184567) (lf 101164197117960) (lf 136902151184567) (lf 136902151184567)) (lf 123710025212065) (lf 1116992772475125814)) (node (node (lf 18143888236557) (lf 8265006136212335362102) (lf 18143888236557) (lf 18143888236557)) (lf 106115691323553) (lf 630829) (lf 774702706307989528)) (node (node (lf 15235063971) (lf 7822320312737077985344) (lf 15235063971) (lf 15235063971)) (lf 8634058124478159274122) (lf 17249018081) (lf 8486511163792654336024))) (node (node (node (lf 1269899) (lf 7379517379178834346028) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 8265105231896812109908) (lf 16040452267) (lf 16040452267)) (lf 8120868889) (lf 702645114081869848)) (node (node (lf 117108525703317) (lf 8633913994989921583156) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371814563866) (lf 936849886958714892) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15772442819) (lf 1053952273296474184)) (node (node (lf 8117414157133615939732) (lf 9150539923744552026166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14161633475) (lf 1666396739890462770) (lf 8633895965198249279512)) (node (node (lf 99517413499013) (lf 954868681635692608) (lf 99517413499013) (lf 99517413499013)) (lf 14027448523) (lf 3391773) (lf 8264952078723155656732))) (node (node (node (lf 81605370723245044590002182) (lf 9150449846254446313516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 1117009263874408532) (lf 3691421747) (lf 3691421747)) (lf 999920078253867162) (lf 981870490002604060)) (node (node (lf 14429708441) (lf 900818889037381684) (lf 14429708441) (lf 14429708441)) (node (lf 12953559221) (lf 891813891624452122) (lf 12953559221) (lf 12953559221)) (lf 9076843046387410583718) (lf 117657073221718)) (node (node (lf 1318945) (lf 7379562422871689527354) (lf 1318945) (lf 1318945)) (lf 1035945575865442498) (lf 16712130743) (lf 8265006119719660945432)) (node (node (lf 12416491657) (lf 7822338331533634011208) (lf 12416491657) (lf 12416491657)) (lf 123709085573325) (lf 3408183) (lf 7896071240443822080028)))) (node (node (node (node (lf 1335443) (lf 954848890426392604) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 1008916275210747976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14698569875) (lf 3359067)) (node (node (lf 10805715081) (lf 8634031084182186917932) (lf 10805715081) (lf 10805715081)) (node (lf 828761849185206420) (lf 9150639022727563657306) (lf 828761849185206420) (lf 828761849185206420)) (lf 123710025195679) (lf 98963563118599)) (node (node (lf 120407194837147) (lf 981883682330198068) (lf 120407194837147) (lf 120407194837147)) (lf 12953575583) (lf 131407411962027) (lf 8486204919017992585240)) (node (node (lf 123705863905425) (lf 963872582355566650) (lf 123705863905425) (lf 123705863905425)) (lf 120410416455883) (lf 16577847519) (lf 8634031073187070640152))) (node (node (node (lf 581639) (lf 1053928082228723740) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 8486484170782192386124) (lf 846773498580123812) (lf 846773498580123812)) (lf 5839167513) (lf 3375481)) (node (node (lf 29139004497941) (lf 8634112148975479734316) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 891787497708224520) (lf 12953526453) (lf 12953526453)) (lf 1153045214564941984) (lf 1008908580441292858)) (node (node (lf 1279039888305635340) (lf 8486403093894271664182) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 141300197630113) (lf 16040943823) (lf 7379508360984463310872)) (node (node (lf 8338730055520019054755) (lf 9150485886046581620800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5167996997) (lf 3350935) (lf 8634112137980363456536))) (node (node (node (lf 80999653353768227677749252) (lf 8043600165833586163756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 9150548947436481200212) (lf 1450033) (lf 1450033)) (lf 8120770585) (lf 810731505138958360)) (node (node (lf 99516339626117) (lf 7527136372163099492404) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911276715) (lf 7010456383720266088468) (lf 105015911276715) (lf 105015911276715)) (lf 15571108004) (lf 1053954472319729740)) (node (node (lf 2214846491) (lf 8265123229802647207990) (lf 2214846491) (lf 2214846491)) (lf 46734412128261) (lf 1859795) (lf 7527109335172172431384)) (node (node (lf 1368103) (lf 9150548936441364922432) (lf 1368103) (lf 1368103)) (lf 13893198023) (lf 3277089) (lf 8043600157037493141532))) (node (node (node (lf 1695889) (lf 8043681230626878980140) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 8486511197877514797142) (lf 12550840499) (lf 12550840499)) (lf 15101305051) (lf 1116978478823964700)) (node (node (lf 117658348617874) (lf 8265060178308352278580) (lf 117658348617874) (lf 117658348617874)) (node (lf 12685058205) (lf 891813892027105312) (lf 12685058205) (lf 12685058205)) (lf 66528037642343) (lf 1053962168901124186)) (node (node (lf 35736342732817) (lf 7822320309438543102010) (lf 35736342732817) (lf 35736342732817)) (lf 40136939708425) (lf 16577781975) (lf 7822320290746845429784)) (node (node (lf 15637815433) (lf 7896161336625625464904) (lf 15637815433) (lf 15637815433)) (lf 123709085556881) (lf 3391803) (lf 9150449837458353291292)))) (node (node (node (node (lf 872488965) (lf 8634040082585348653084) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 9150639012831959007304) (lf 26941055131661) (lf 26941055131661)) (lf 14765695186) (lf 3162463)) (node (node (lf 14027202705) (lf 8265105209906579554348) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 1117015860944175200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14967070935) (lf 864791193341919286)) (node (node (lf 120409073901723) (lf 1008905280094470196) (lf 120409073901723) (lf 120409073901723)) (lf 12819292335) (lf 130857656139946) (lf 6862963498122637312024)) (node (node (lf 8264866511433774596240) (lf 8634085135074296856634) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 129207314784459) (lf 140753999085790) (lf 8486466127796380549144))) (node (node (node (lf 13490069641) (lf 7527082324569524437036) (lf 13490069641) (lf 13490069641)) (node (lf 846773498580074636) (lf 8634085144969901506636) (lf 846773498580074636) (lf 846773498580074636)) (lf 8120885321) (lf 3473785)) (node (node (lf 83418980732527781374738436) (lf 9150638997438796218412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 7010429357724455305228) (lf 16711688377) (lf 16711688377)) (lf 1859683) (lf 918839886428602432)) (node (node (lf 103914654638235) (lf 8265060179407863906358) (lf 103914654638235) (lf 103914654638235)) (lf 9445602264933595480224) (lf 1076488969238724782) (lf 8043591147639215128600)) (node (node (lf 1351843) (lf 8265060184905422045248) (lf 1351843) (lf 1351843)) (lf 120960239378634) (lf 3178761) (lf 6641602571436743295004))) (node (node (node (lf 112711552868493) (lf 7822257251347178405932) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 8486511196778003169364) (lf 106114751783085) (lf 106114751783085)) (lf 1558297154224275530) (lf 1053925885017407512)) (node (node (lf 6641530511650192507012) (lf 8486367063997741006900) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855787295844221082) (lf 891813891221798932) (lf 855787295844221082) (lf 855787295844221082)) (lf 108203214782563847118798918) (lf 981901276328181844)) (node (node (lf 12819112095) (lf 9150566945342316298294) (lf 12819112095) (lf 12819112095)) (lf 127007083520195) (lf 2023543) (lf 8486340027006813945880)) (node (node (lf 11879637157) (lf 9150566950839874437184) (lf 11879637157) (lf 11879637157)) (lf 16040845519) (lf 3260721) (lf 7822257242551085383708))) (node (node (node (lf 1433759) (lf 9150485875051465343020) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 8634112172065223917654) (lf 12282388627) (lf 12282388627)) (lf 15101305045) (lf 954857688331354156)) (node (node (lf 1253401) (lf 7896161325630509187124) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 855785095679164458) (lf 35738356244535) (lf 35738356244535)) (lf 16712016103) (lf 1117015862219309152)) (node (node (lf 106113677910173) (lf 9150485882748046737466) (lf 106113677910173) (lf 106113677910173)) (lf 5436416069) (lf 206716307161192) (lf 8633977029991542095896)) (node (node (lf 1044936280432230536) (lf 8634031099575349706824) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1008921229322158224) (lf 3408193) (lf 900805694897848348)))) (node (node (node (node (lf 4630814725) (lf 8634058096983858167836) (lf 4630814725) (lf 4630814725)) (node (lf 3020251149) (lf 8634031101774372962380) (lf 3020251149) (lf 3020251149)) (lf 14765695124) (lf 3539297)) (node (node (lf 12013707411) (lf 9150548925446248644652) (lf 12013707411) (lf 12013707411)) (node (lf 16577454263) (lf 1117021358502314090) (lf 16577454263) (lf 16577454263)) (lf 8265145767599913156766) (lf 981884783653765174)) (node (node (lf 8043618172539944263818) (lf 9150639001836842729524) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 175926223028272) (lf 876621) (lf 7895981166252251250712)) (node (node (lf 8265006124671490523280) (lf 1053944574903140410) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 129207314768067) (lf 135255903944894) (lf 8265123213309972791320))) (node (node (node (lf 106507) (lf 8486313016404165951532) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 1035940071998275660) (lf 12819243183) (lf 12819243183)) (lf 8120967253) (lf 3416479)) (node (node (lf 117108525670547) (lf 8633895980591412068404) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 7010483400919983849484) (lf 1531963) (lf 1531963)) (lf 1859779) (lf 1008911878976176192)) (node (node (lf 103914654638221) (lf 8265096208204882935862) (lf 103914654638221) (lf 103914654638221)) (lf 5033746499) (lf 974931) (lf 9150395792063801491480)) (node (node (lf 11611185285) (lf 8043735284817523802176) (lf 11611185285) (lf 11611185285)) (lf 120960239378572) (lf 3162383) (lf 8486276978811053899804))) (node (node (node (lf 6346382602072256233604) (lf 7822284272944942678060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 8634112170965712289876) (lf 106114751766673) (lf 106114751766673)) (lf 122610245066955) (lf 819740903416971292)) (node (node (lf 7822230220957683957892) (lf 7822320306140008218676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559227) (lf 7010483408616565243930) (lf 12953559227) (lf 12953559227)) (lf 135805324288199) (lf 1117009265149542484)) (node (node (lf 14966579355) (lf 1035927977370370102) (lf 14966579355) (lf 14966579355)) (lf 963883583378350274) (lf 7986798679) (lf 7379562404179991855128)) (node (node (lf 15637733513) (lf 9150593972437638709312) (lf 15637733513) (lf 15637733513)) (lf 62128917192781) (lf 3424565) (lf 837755300114546716))) (node (node (node (lf 1140957193) (lf 8265060173910305767468) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 1117010363386036310) (lf 1482805) (lf 1482805)) (lf 14832803997) (lf 94567329038380)) (node (node (lf 12416393365) (lf 8634031088580233429044) (lf 12416393365) (lf 12416393365)) (node (lf 34638576148527) (lf 909831590682116158) (lf 34638576148527) (lf 34638576148527)) (lf 16712016073) (lf 1117021359777448042)) (node (node (lf 123708011454623) (lf 918836586081779770) (lf 123708011454623) (lf 123708011454623)) (lf 7047028745) (lf 136905708339384) (lf 8265060162915189489688)) (node (node (lf 90068884478223274941366282) (lf 8486466154184659615816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14430150867) (lf 3547567) (lf 8265060165114212745244))))))
set_option maxRecDepth 524288 in
private def p20327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17741128286835706ac0d6855497e72fcc17880609847055c03e40938126056403e436587aa0d92610c1a30415307e012803a982f305c03e804705b5307623d8b8498370f542cb4c198056037211fc23f0635305e024824500f930560548120827f04fc0a08586982717dc1904c118b46165a607c15b014603d25fcc3cf17f130361688b3a98172d0c2fc4c09890201740a64c0784b60cea602c1bd0515300e23b841681c3101c23340db81c2000c06d4c0197ce105a5ffc4010bd52ff6200841697f7091c1134bf986820d825fbc5010af12fd602e823697e702340314bf18aa2134a5f6c47117d92fbe1cb848897db100420e4beb83920a425f4c3ff08352f9e2a784cc97cb0ffc20c4be385ce161a5f0c26d051d2f7e2f88b4316ed2f761028b2e97b712f428a4bd983160cd25ebc473072e11925eac4bf09992f4e01c838697a3034420e4bcf898212fc00a4bcd880211925e5c167095d2f26171858683132d5c1904179831205e403e4bc781a60a425e2c24d0a6d2f0e05a813097830bd41904bbf96de17125dec2050a2d2eee25e84ce9773081416a4bb784d20b225dac1a304192ece12d8332976305c40974baf87f611725d6c045011201f259fc481167e0bac03e804502912eae2c283b6975311cc2354ba7833e0e925d2c4c30a292e8e23d814c974300840304b9f880e1192259c15b0146046a230c461161d12b6259858109591226203846f091211925cec09d02a604d408d40ab8236047c0558464970313245c04b9b88fe161a5ccc56d0b2d2e5e24884aa86870d141a18554865f0bbc145432d865e0cb42c34b9581ba11fc0a44b9387fe105a5c8c5490af52e3e136828a971b058403e4b8b8ad6168c248859a9713058c0764b838a5e165a335c51b0cd5190625e84cc8c7f16942cc463d88fa161a31ac3ff0bd518b604d80f4853f05845c1429b853e0a6c2aa462988fa10621f1c5f30c2a115a116c22d0b0d019e03383e28bff17fc18d4627897a146a312c5630af1187618d856b0bff09342cb43c987920d9a2dfc56b0b2d0e360148089045a068609f805e8083068402041ff8b422c820d9c5a30ad612442cb404f8bca176a020c1b3008100fe01f804e806300fc2df402d805a00c2028c03f00a1010602081fe86ab010c1c6402f805e0d522f4c6350bd1171e31f85c68b8718b42e140678c7a019a2fec5ff0bf9178e2ff85e28b9b17fc2e6461b8c3a186a30ac61d0c29182e30e860a8b9718742e546238c4e188a2a3c6410a8d188632086208b9f18942e745478c52151a5c3c5650af92d060248b409677012459d42278092089a1d0c04b07410196022806480c7011403143a380960e8a108c0490421082e024820a841b0124106420f8092083a030c04500c1017e022805e961f011c587411d808e047208dc04702350d7e1a0835e970b168c2c34b83849a2dca0aac155020603b207dc15501f62db25c0c4c7002905162d58b128203055408080ec828705142c2814296ff169c2e9c5650af106ce0d985d296fb16ac1748b128ba302541fa43398b02161419943318672160c19841b38c5a17440d94b7b879601f25bcc25900f918ae15482a0874b012c1d246078126065a1d3c04b074d16fe00b805087c7181c1f140678b7e019a300c63f0c56151a2dec62d0c01013e016807f009e00c42dcc5b90b7917be31f85ee96af18cc2fc46118c7e18422f6cb570bd918ce31a863296ef09a414145b5863e16d42f64b7584d20a025b9c3cd00f9180e043860296e309a45b845b98c5a16e25b8c281169e0b125b7c6410bd92d865b0857696c72d8c2bb4b6b83160cea301c0450042017a2e0c0210046052a2d7c60300ce16bc2e045d9878e01f22d6c5ad0bb116de0338b6b0b6d047e023811e96db026c0764b2780962c9a5b5c63d0b7d2da628e88b88243011c09045eb88fa105a2d9c5b30bd52d3e5a785ec967f0bac2408b3e96cf01541df4b65821604b25b1c28316c318c42eec63f0bb92d7e2b385a9054e15f22fac1a7002916d62da85f496bb17ec1904b5b87f611625acc17306412d5e2da85f506412d5619082990bea179632085e496a705c41904b5187fa11622efc3ff08fe031c20c45b18bbe0c842d885f8969f19042ed4b4d84ce0a0a304c6350c11183e30786410b892d2e320860e969316c42f48298968f0b5c16c827904192d162e48b438c6a177a5a0c1ad048e083259fc18700aa052259ec2eb0b0d2cee122820a967311f41db43f988e60e5c1db43f387e601bc1fc4b37834a068c16d4b3585ae0b6c02481a3048a0832113c1a3044e082a599c30705ad2c7e1a08b1e96630b9c1454b2f85c60b6a2bfc5630afd2cb62d284df85d2161a26dc36109b6137c2aa4b2b85c209bc1454b2980ea00520d3c1a5034e15521afc3cf06bd2c9e1e883a6964b0f5c03e4b2388f20eea4b6c159093d185e31e8616833f11e41df4199833e01ac0cc486790ce0b8c4b64b218ac615f258fc04b079e0e8258ec1c309a9129e0ac8195032e16ac2538586837707340dd80149637120458cc2f10b0d2c5e1758b158902161a589c4790b0d2c461c5845c87d30fa41f8807c961f02ac08e4b0d961a296c2168a72961b10cc21f8a4c9477100c2028014848709ac17b82c2835306a412181d487c30f84219843713590f864d4844913950f761ee83e11475) (ReplayFast.packedGroup 6 0x864119865a803301c4039831b007e0cfc00480ed01ea01a402580450cbe0064244819b005a03fc084804715c900b60228047020200b200cc64300fd005e038800901ea19d4076801717ca006403f803d0d2904063548ad302522afa03fc33f007e199c34f855d04d601cc038804506361af417b834f05321aa416285ef0bcd0066038800901ea005c5f2803f067e01cc00c831b00fe2e2c359407f801201c407a807f1716198203fc07f021601140238acf157604ac1a78b8b0d5501fe2ae826b00960124332866307f60bdc14c85e70bde180412184b70a1219aa00cc071001203d40768019007b16ac0c88030805b1ab456f401980e2002407a801717ca00fc19f86850d66002403880f517ca05542dc810b00321a24023804915c2011455c82e7052606f433c8217065a2b8a00cc55d04d6042c10f8047001204040aa807101ea2f9407680f70096011401e82f505fe0c0421f84490c8a15ac2d2859b084a2a8c5748ab9159a2b9c00c807f005a0f0c2db45b98b7219a2342c071001203d400b8be5007e0cfc35985a500e2002407a8be501da0ad434282f5066a0b9c34485b902161a66022804715ba2ae40958acc8d13011c33486d90d16042c05a8acc8d0b1574135868506fe19a2342c5b90cbf1574135837f8216087e1628b490be1005e038800901ea00fc0398017063616945c9800900022f8c06f4183809e1a240668694806312442574017801201c407a8675007e00040c180170062190a00bc183007e0cfc00b865f021600fc004807101da03f407d80ff01ee03d4000800b005e19cc176837e805f012c02485210d45005e0c1800900e203b407e80fb01fe03d433a803f067e03dc10f802f02161a6400b84490d091a66038800901ea03b407f80fb030600fc07e80f70002002c173837f84fa037c1ff837e89b70fdc1dd437f80ea0034023801715460da41bf837515d6136c573421f815a0024000821f0cc600c61738030843f011402482f7009e2bdc560865d05da087c32d41838306161a321c0fb001201c407680ff007e03d434f86990ccd060e004807101ea19d40c186428d3300bc35e464381f6002403880ed01fe00fc07a86430d322e2c3344699805e1694342cb8b0d7d190e5c586a08307002403880ed01f603fc07a803f03060334321843f0d39190e25086430ceb012c023840708d5190e32185a50d55190e01785b9887e19920c1c071001203d401f800100632e4c06f401780960114024804715ba2ba455c8ae115460ecc040821f002e00b42dc8030807f0cfc004807101da03d402280470c8600fc0c186750b02160c3424183807e002403880ed01ea177c19f807500e6012c0228049008e0bd418d82eb03062cfc34c8143015a031435a869b0a3e1a8e31386a28d6b013c343843f0d15013e2ae826b0506013c14c46958dae10fc37546758cea0bac0c183348d0b052407d814a8ceb177c02280470cea0bbc06286990286059c359834f0d5519d602585df008a012433a82f1046608d434c824f036219843558ac115fe161c18f84810bee17741d98b750d0919d62ef86750d321aac34a86b38d3a10fc35046ab8d7210fc35f4699808a011c23d8185029119d62ef85850cea1a5435c843f08861afc35a8185096a0fac36085230d6d1a562ae826b008a012402382f7069e2bdc560829902ce179c2f481430bba17e4056831f0506085c33846758b0a177c34e843f08861a8434c8185096a0fac35285230d351986330843f0d720bdc34e46618d7e0bdc350434f8aba09ac17b8b54807f002403880ed0c860cfc07a8073007e160c17882eb06360d3a321c045008e040c07f8142869f012c0248b870d4e1b0c34082f715ee07f431386fe807f002403880ed01ea0cfc039804b008a011c01f818301f6055418d814b0b0212045c386d30d4e1b0c17b8ac107662bfa01fc00900e203b407a85df024603dc02280470286052405680c501fe03f42c0848108ea2e1c36986f30dbe1a4c1fd804b008a01245bb85e10c1610541a6834f0c4e1bfc1c58ac515562be40fe803e867f002403880ed01ea0114023833f0cc2190c07f80fb0cea1acc5c385810b06052233ac33f0cc2002403880ed0c8603ec07a85df0d5601140238675029211ec21f86ae8ceb0cfc330800900e203b407a85df0d5601cc175831b087e309a321c00900e203b419f866101ea177c3558045008e050c0aa81850d5e19d42c186428ceb0114023814b0b02190e21f8b870d650cfe321833f0b4a190c19f8695156e19d41748c0695ab161419d469580e2002407a80ed0c860cfc55286b3032203ec34a86ae956f14943584aa58aca16a42be4643801201c407682b50c851ab6567812b15751aa60928127156d190e03880730636002407a8b8b0d5e0cfc32186b301da03fc34ac43f17d21aaa321c00900e20aec076433f801201c407a833f0d6616be2b285a10af90cfe3548695001201c407680f500e60c6c0258047067e00bc22ac407092e11b219fc12300e2002407a8073063601a45c5819a85fb2b94560812915a900be0228c2902120bdc01786ac82132b040938aec805f30a408486430842012c022803d05fa2e2c3578171157a2bc4094845515a22bd407e8425154a2bbc03f8449067e0f0c2d7802e9853011c56e8ae502e20bdc613cb8b0d5d30962b5859a835b)) (q (ReplayFast.packedGroup 6 0x1552196c02b09a50b0e2ac855d0b460b0c5c581b30922093419684b7172614243588923130e0c64244844312e91426161855d0ab22e2c0d9832d092212dc5c98311128a168c12686a5062a12242218932896f11e42848311096e150628f893a8a1326744bf852d0a3e267a244c3e909550cb615f82c3171606cc12684910b4615642ae832d091212dc18c85b90df22a64297807d0a8220ac23d817909620fbc2848a3f0a4e22c22a0c2c3171606cc12685590b721be42ae8489096e0c6454c852f00fa0cb454582f50922168c2a0853f02160b142f985cb0c2a11741c486450c1e190c51f46458ab21be423b847914c228fc1d9812f02ce110c25683e9142516e61618b8b0aba15640d98489096e0c6419682bf049a0bd424885410a7e14cc2968a8d0dfa16e4417810b058a17cc2e5861508ba191423b847914c629041d9812f02ce110c25683e9142919161c48b8b0366093437e807d0922168c3078a410c870fbc2588bad1645183e1d98bcb025d16e65c581b3049a14cc29686fd00fa12442d1847b02f212c41f785090b53290429388b489130afc1618b8b0366093424885a30ab21574244895f0d4a14cc28f893b08f216a40ab84ae8b5311e418d807d0a0f064c1f784b089130cb41618b8b0366093417a84910ab20c642dc84790c0214cc244851f1465122623c847b0912150429085a90b0a141c15f851f02161b44162807d0be6172c30784ad011a025c119823703720842307c47908f6122423b850d02ce063c09680b109b5180628f8a3e8b730b0c0d984910b4616e41e684aa8b730b0c5c984910b4616e436e851f0da212ac1f584430d9116e62d182c31716124418c84ab05862e2c0d9824d00fa12442d185b7812a12ba284c07d02f2023428445a98a3e220a286c51f1441142617881491746027409044db8a3e1e0a244c51f10090cb615f82c303661244237867501c212241e9832c896f257c296896087c70f4c286834907450cb65c581b3049a168c018817909650b0e2d185590ab615742ab894d0dce29e41618a6d091a166c2cb8317063214cc296807d14f611bc2ad851f14560fbc25542c38ab2156c53c855d129a150429f850905ea0c5c18c8311131e0f8c24184930b2a0cb426185410a7e0b0a196c6e700fa0cb44c743e38dce168c2ab85970a66136a161cba50a2e0e240fd83e305850cb653d851f14560cb416284b70be514262ad85570ab229e437385a30b36166424a84930a6a136e296807d14f6147c51583ef14f6114c290889d00ae2e9c591432d87de114c085881900aa2e9c19644b78c2a1162254c4590c1e04ba22bc2df0b0d11562b4859688470ffc2b98554879316ac26f4385870a0f241c343c38ace0aac2be43bb88f612c201ec56d061600f21c5c4010952119c5ce8bec86ff12f43138bfb0a290cfe1cb83bc85ff12ec17f427184e20304148432d88f20fbc02a83ba864f16a42bd407f808a012403f4301837a0a4a10bcafb1592085c57e42ff89f2133217ec07500d2012c02284da85cf0fac25a42b980960124313412795a22b340938ab482ab11bc0aa428d84ce02bc141410385d601140238102830711dc5f241558096011c2468468820711ec0c58148820313b426740ff8716115a01fc03f01fe193c05a865481ff02c40578686807f191c32e80b30cc900b602280090002011c5ca8142803301140248234802f01c400480ed005a0ad40168071067e00fc00b80190b4a002407a81010ad62a9433786a70de609ac08582c50be6185407f853f0ac2116437d84830b2e14b437f851d0e0103fe19f8019007e005c038800901ea00b4552866f0d4e09ac080837f0de500f62d2859a805b006400b803f067e002403880ed01ea01cc18d803d005a0aec337403d8b5e19bc02381010de6042c572402d820603fc0164019802e0cfc004807101da03d400c803d0213168407dc2bb170d00f635382f70d8500662d28071001203d4076801700321c0401e85250d0100f61748045009203ea00cc2b9170d005e00b8019007a01c400480f505ea2e2c084804b0092055429286270df9042633f8679087e0bf433b403d802e01c400480f50ad6160400c82f50b32166c2118049008a161411a807500e6012c004800b0c4e072429b827d0976155200cc017007e006401e8585008a012408480fb0cb50426292866c807b005c19f800900e203b407a8109007900be0178672821302b40808109051a060c34f428d851a0b9c17ec47d043d0b9e32f86b2851b02b435286f5009e1a44066843f0db90426080847708f2087c35286f104d6042c16285f30b961854098821f02121bc210fc04b0092147429186270d9d042636e86d107662eba080c04b008e115201ec01700320cfc01e81090b0a002403880ed0096011402482b5043e0c9c12d819b0a3615441468101009e1a6409281291579087e2c2804b008a012411986270337055437e85250cf9055628e85210cfd04262c28045009200bc33980fb84b608ca01ec00900e203b407d803c82031a44292867081f716142c080ff01f60cd201ec009005a0554022804705f9006600b833f003200f434b407f837a08d201ec585008a01240178673046608d412781b1063e17dc2ee8b75037a1a0a00cc0170b0a00fc19f8045009209ac2ae80190cc60a642f385e90bde17e4121831f049e) (q (ReplayFast.packedGroup 6 0x1162646c42b088a1e520e6c43108961e1a067c0cf039a0a422bdc2bb0af52d1e1838b4699171164644c4830b35321e2b58c4e9883051c0a5808900c530be6208c2e990b071426a4c7b98f62b02641c43f0886111c3ba469d8d3a14742908890990315742ac894098ff120402c83be98fb1204003805915e931ee2208445142131e64ae843d126931c654383fb14b91b0636088e9123210f448146c198e21b0422488de98e3238c22188fa98df24fc221892c95831eb43bd843d0f252a0e28e8a828dbb31c436e8ac118dd31d662c82d498e331e463a8c7098f3291c52e843713e531de52d851d14b131d6216844313f931ce04a8b6698e328442158a7498df293c21889fa98db14743da4c6b898206dc2694bfd8866238209dc47f17fa04ea633cc670e7210ec4824c69866a078419b4c67889a10cc39a4c6588fe107a631c2d705b2012462c4c61808e012416c496d87ae25b262fc44d086611243b84c5d87fe2bea016c06900e206740164c5b98b610ec22789fc98b71dd421b879498b309e413d801498af011c022814a968f0b6416b80490a9a2d1a59fcb3f189d2cd61838334827711fc20b85a90806154c2a782e508fe134c59a813b15eb2bd41de4c55838a1342629c5010c492d1e2d28307168e0b64628c2470b31143e16a850f0aa9313e2d283070b35313628184cc951b09e42608554910714fc22e45a98b52147c290851d1105228e4518a8d0a422292451c51d11452da65e0852116d1312e0f284d29893148428e885290a314944284c478ae2074c25d84fb09c531161328280988722ac619460f898212ec3074c418a42147c43f4c3f89da3002455c5210a3a22aa61ec27306220b5a61dc27306220b5261cc5f7064530de3018382986b27842928862910311c45fe45a98b52148c292888097832a7c29288b6973b16845ce46f385be1bcc2d28bc091471494451413b8276107a619c8a90a4a2a4a618c4ed099930be51b8527115130b62198449140130ae013808b00bd30a61398422955305c45544c278aa20b52604c0ad1699301e26081b7099d2d762e58b5c97f700ac20e4bf387fa221a5f1c27305b92e861278ba096cf12045b34bd1801e08325e5c08900bd2f0618386b08c4318843174bad82ce2f022a3c4b904ce15842a34ba780ee06525d0c16706452e762b1859680cb00a40324b99832212ba5cac267050112261a3848896af0f4c03e4b5585be09cc18182d69693093c1174b41881e04642334b3f8a9a1ada599c3c707452c8e188856d0b3515be2b784e0962b0d041e783a29603070411746b18d62166a409c42d10252bfe2168a7095fb0b540ae811c880311f41e38417080610041d34afb8ad6155257cc3c707ed29061748a4095ef02fc00a4af5874e0f1c1df4af188fa2f42577c449086e29c2375c5a10dd52b7e03b807915bd2bae28e8a9095d30fb403e4ae785e2017437d434986920e9a571c31115c52b962d285968cbf12e42ac865e95c715b42cf4ae18692133256fc21100260e9a56cc43f0886283256bc43f0886283a569c15b01460472567c51d14cd2b361df8ac9812a0fda379c3070de504ce0b881328df7096c37d46d788821b5a560c433089227ba55bc0b5156d2afe00a827b1577102c2aa4ab782e22d3455acc0b06452aae167859a95530c8c552cb570aed2a8e5a18612954307a419946f38b4a1bca26bc51d138d0d4e1a984d69483096c11b4a3f89f6133a509c1cb09a5267641980b514cd263e0a9807c92eb1474480495f8a3a29fa499c1c109a5248e28e88da916b070426a482b887a10fc3fc4819887a10fc50b47838382133a37dc1c1046d1be60b8812c89cb13f427246f58a061352379c59d0b3615a435246eb8ac6166a373c17113c91b7621e843f0852281236bc43d08521dc2369c4330f0d1b3e12e82368d8310f421f88e8867f11cc19f438b88ee0e2a018c5a300611ad623a86b48d07057c34146558902195235fc08d17e51ade16f8b328d5316943544227848a089a312c5a10c4901fe176807e88c3057c230450f8a1e2d0235ac11508d11ace123807c8d63153416a46ad83160eea355c27305411aa618585088c7f15ac31f41a181120682316c0f30c5a0412352c3d3048e144429b46a38ad6101c24b84268d43125c070469f8b46166a06fc02b01bd1a76447852514c503f6384870708861c4a06cc4770831021e0438ba08047008c04d80fd01b11a6e26e85b88d332e6418d464385da190a34bc4c7072a145234ac42f086a10ec52e4689832e0f240ca465f8cbe15da342c481029919e60f686788d07118c08e42278596089a33fc5a3096919f612883228cf307842674675899a19ce2a7841c8ce312ec26641fd83fa090a336c2e502390dce5508ad706e62b62335c66b15520dec580466b86ea0db455346698a9e134a333c52d174919965f38c028cc72d845a64661822a09cc16b465f8a8e18ba274c4bb099d1396274854909c90dbe1b78b048cbb0ffc314465b872e145232ac05d077d15fe1938aa88acf16c45bb4379855615fa193c37306f22c02153c567054e0c9a15bc2b703fd193e15d81fe8c8f0bc46044645860e0b7c19b464383922fc4145415182a22d52302c2e305ad00ee23f841680430084043803a8b7b16f4302460f96520d822dcc3d506c114262b68598896f0b9458a44898692) (ReplayFast.packedGroup 6 0x11f45de4d55802210345d4815b08c9354e02b82e3046e354604b83be871f0e3c2458464811708d404580609a9f13040dc84d28803195420086ac8b7f125c2df4d4d811e307a6a5c3910a2935262ae8b61172906262ae818894af295c226878c9a8f10fc22387a69a8b204405987cc9a8710fc22387aa9a83063c25a4d3f82b2054c59f4d3d898614b428b4b4985ee090c18f81fb169134ee1788b9a868f0d1c22f83a695731694174830b17651a0e18383328adf1a0c2218ab886b70d6c29684fd0add138629684e09577023c0cb4ab9882e1e2a35acabb0029024e1eb80928d070da42218c5b07fe1e2a2dec3970d6913c62b5849d0b35138e2b4852d09c50d4e278835286ab11bc23d811c86a311fc68e433d867a0d542de835081ff0ff407f412b840a0b6416a855101521a0c28d4129825604a455c4d3988fe10725c7c2a3171d04ae0958ab898f3152c63c4d378a6e0f5c2cd4d35848e08422dac24305ee16d2699c5a519ea166a55ec47d083d16de2db84aa95732af40928ab8825304a456e4d3199a2035a697c2eb029134b60d5820a9a57057416880aa9a5311dc2574d2790ee149450c40a7814e03d21b3c26b0589056e0af811a8147028c0ad4341879e0d041b34a3f897628fa692c3971751348e237848d08cd348604d80f0968b2d145b24d0388e21a825c8c1910922340c25642b3881602942aa428b8566070c690828b0b062e442674d218aa2133a653c2e105211c8e6538723087e1c7268fc893115a11043944ca7889a111c445471f8e3e329a68eca3b082d346e25e8a3e9a33169c2bc4c6398c6028c00a4207840e080409d45d982a6011c04a85d89a2f054c08d4b7b82ca2dea194c329064a161a68ac5031775344e28184bd0f05344625e85169a1f0bd464443798a0a0de2686c55305ad342e5a68d09968a04b2665c0b5169930e613482c497730b8c5dc4bbd8ce6134a59acbbd040a309a37dc2e90df52ad62d28b348d5b0174665429385de0a4a1abc4fd06ad033e17780ce84bf16ac356411388ea044a0a8c4771725053e0a7815084472ad45bb41ad844606b461c425784be095c03e4d0788ee12d2679c5a308de33ca602c2ed180934161fe810b08b1340e2d18b8b036600c4187830d079a161403e80970675340605a8b769643168c5904cff82ae0934255809516e533f65b28cfb968a2dda67cc599048e233c16c80a9023933de0c98cf4831306242bb49399272148c4b040938482024a67ac30f061a01f2679c48d09612cd616f8b3498ab12ec1ab8c5504e92b6656c89f708922962678ccf1153e148c5214cf18a3a147c5224cef808a012c1de4abb84ea2aea676c52119612e8e175818b174524a624184ae8daf24a436b4ceb88fe315c063802c99d305340a4809d1831339e00a811118c50d2e204834a992315cc6484cad889a28724d4ccad085a110c4d44215842a0c7a672c4030839338e293852112f9338629385211371331e023804905b5044e0898cc682b7056c0774cdf82ba048266dccdb12e6110c4c14cdb887e336a66ec75518df10fc3a84c5f848a084249ac347074124b6150816101dd24a66378449125116c62d88280821f043c2334929925224b421f893498b7317c62d4cdb889225ba66cc0a70aa92aee2b98aba99af133c2a8828a817b133c2a884bf09820a4405e801498f721c421f886a84eb09d463d4cc990ee22b421e889286c301e41b04ca3880e332263dc27700292b06560876f089a27ca560c447087e1dd24e7cc7b1582328c52e47658eca273a66ac573081609dc2aa4cd388fe28ec00a80bf083131162ee8c44852703141494c798aa60a8236bcc79128d073636b81cc99a3027c0508554833b01bc03c819c999f12041df4ccd84ee0a82665c4810779332623a8464998f103c2334cc585e201740e08234998716442aa4cab897a24ca4e7c9cf13911d96655842d1956111c3b24cc1881a0e8a65fc909086e239a659ccb3085a111c3cc4cbd88761e42655c9bd08761d8a654ccab195211142178a049977299c3da842f14fd273e4e7842f0ed532e6399844f11bd32de65b8443088e1c6a65bc86b089e1c7265accb50886111c3bb4cb593ee113c3c747878886113c3c340018012000238fccb5085a111c38f4cb5910e10ec38e4cb3949610ec3c74cb19962110c216886c9963221c21b886a995f32bc221842d140132be4fb8437149532b64d38437137932ae5278793087227ea654c77b08561e72653c893113e10bc3944b899712109a5acc47b05ca2e120bcc4ab096a124c0bc40dd830a00c2000c00101ba315a295c5a716b10d4e2958352994b0c1c5c54b978b462e5a650c2e5062a043416b4bf387f62fca628c38908b9233e1898c5105a9139e1f783e700f9131631a88ce86af15c40e984c506ae139a647cb4b16b51e56223842d0f29302e64785da8d0b01643424b598a0a15e2141cb5918160a0a646c3d1093d2ba61e98489074d0f961f28ae8839b07344f784350edd27f664689fd085e1dd264fc8410a4a2472619c4ff0c4904ee09d869d1942327c619489b8a4a226a650c13b19421a72651c44b13f532864558c9f8b5212dc2d0843f16d1327622288e2992f01ec1238c9699370f5c24f4c9989fe174a64bc5a50c7e127c2ce4c958ad21662649c40915f513460e184d0992310242aa4c8f9696)))) (q (q (ReplayFast.packedGroup 6 0x29ae17882ed142634c2373ca970dce20ca4fec56517ed010611c80409293125c2c282f105c6038625980e0923f12cc681491d8a9a154c6bc491b8936306a48ac51d1405241e05d80cb002923fe29288a091cb0e4c6aa412b85c604aa3cac6d919d5141e03b85068ee316ac4fe473b894225221fcc2ed07f10e3e237838e8d670a9455c44e38986138a307c4bd18990dee23c837a8667168c1994135826a29aa145c50105150bbe1898cf8817b0bbc05e45f585ca339a13bc27719b1141e1868c9688c71dc465442e788f20b9a1eac2df168d0df625f860e86f716ac28343778a2a146c1ea86b286eb118c3ca4371805617d21a8c02b01ae0d4460c436d86ee0dd41b8836d15610dde1be837b06ee2aca1becb0b06fa2aba2bfc57f160d14ae23c83eb076d115648e8455122a14ac48f873b087e23fa39dc73b120e18d458046a3892e11c43518b1517991cee295891b123d16be5ea84cd0a9e130469c8af115ed14ae472873b057614ac2d7890691cb115448a844b18662392295c455122a10d439d82bb0a55246e22a84331229243615280928afb11cc596433b85d609840c3833a81271694049452b88aa245421981ff123d115622a891f0afa239448d852a8afb115448f857d16fe0aec486873a96ff11545bf891e8afb246c22a891f0b4e15f25bfc50116fd2c8615d8b20923711542b1891e921b10e448348f18a0628ba463c1d103a614da3e4c4791709115664f8455091a2434248890707fa156c2d1891d0906246c2bb86310c22116429188f108f22f2458d88c702161f2248dcd81123522d628188b488ab168c22a4aa583822366269854f0bd522fe1f58654908311e45e4468d88ee12aa22acb9908aa236448e85250792210222acb99095e059c48e84550dd6166c623891f0ada246c29288bf170a2104171818905ee231a22acb99095612bc2db868d1b4611545ce891e88ab1a345cc85b7095e12ac6d185970aae11545d6891b1549368e1e68c22975b2e645d684ae9733247423c8b018a4623c2523cb8b184606ca4fec477173127ce174825b160104b605a812c93df11cc1c983bc8f0f029413e47718ee210dc3c347718ee210ec22389ee8ee31dbc2168770839b07344fe89f30f1610e45234da181362e226cfc2690509092612481d4977f042c0b582f716ca2efc1b340938126166a6cec3070126313a6cdc2f506cd0cfe0c6833e8d07169416f86829b2b365421f85010942140c6644d99892e365e2038bd69b2b3654281886a9b2b12841b484490a023322156c2ad170d0cfe130833a84531544266420d897a361c34d833f034600a4114820c866715a424985330b2d024e2d283350666024c2cc4ba780da2e9a642c5ab08ad311e2b4859a8bff17fc2cd4beb8292009c0a3414b805600a40a54a8b899a190425f8af495132f3c0e484d29507027408e4a6b813a054c08e4a69804e0182247cbf10521043e247810e9463004c105820f048e1a5a149c2b105250d561aa8b84945f13346428bce92a705ac05782228a6b25242ac8a810a6a1574623894e92a30bc40a349498aba156c29a81b3129215646238a6889cb074c27246ed85da2faa0dec2ed037a2e3a29ac9511b2a1bb429a8a828ddf0c2c5c545358a6a11e428e8523146114d62d185330a6a156c2ae851d0dde29ac4a9849117160c642db807c8cdb19b416a49518dda1564544851d1b291bb62ad85590aba14b4298852f0dda2a2c4a88a8114d212442d18b8b063201f46cb8523145e11e42554d978ab20fbc2918a2e9b2b0b0c5424d918022001c06b4d479a8e02c405987ca9a8f203c05789008f8b1f1440480af11f11f1605880b30f891a5634a8d91088e11345234b578096092c5ab4a579a8e295a6c8c6951b2229d26c9c3eb033d364634a8441149d363e16f8334991b1ed429187848da71b4c3d6879308521e723cac15f19191b4e36987950f151b4e21f86d28eff1df43bf843f0f092f662d582eb17b1246e48d84ef123936362a484cc978f0bbc5e348978a42225a6c5c1b109a53626102851a9b0f0e5c28d43f9838e0354148420d80be01b404683f9041936161de8d83811a017a5cdc2e5173536060e08a3e984709346114d7f85d60cda653c26f194d35f6219843f13791a6e25e84d2868b1a6c1a284d296e70fd423c83f6812f025c5b9458f8b1e15525b9c24116e535ee2d184ae9af306ac10843478a2e0d1a6bbc16101e935d60528cd89ae7058c0774d7187a20d1a5efcbdf1871273e4e78ac19582320c22784490f1515be224856e82531c24386843f0e25049e094812682bb0b8c0ae4d1f887e235421f80b50fd11eee4e487ef016a2372391c7231a3d1ede6b88d730f7602cc3db4d73815e02c441c4d718e3a1c0c05a8714821f11d40874b2f89020eda0aecb2f02ba0b520bec17d095935be0be84ae98af05c45b246d981a61b6237ec2b903361b8627688b48db30bbc23f8c568da3070c51f421f843e1b4428f86fc8dab1b54216843f0dc11b5636a84330db135b623e8cee9ad711dc20f4d69808a01242c182349acf0b7c6634d658e02147415c86fe9ac70b7c00b42c185820c7a6b0c049008e09cc5974d5f80e601a41314be38092011c1888be28ba716042e94d5d8092011c6ad4bb385d22eca6adc2df05b113862b484c309c111b6203846c9ab3004c008827c9aaf) (ReplayFast.packedGroup 6 0x15140fd845d0712142c31384548477057c08f42398be6172c30a812d09462d6a0baccfb18ad05be5a68b4f136d007e1fd8b5b175e105421e84850a160ebc00f833c829f30e437c82f5150e31c4645412597ca2972058c2f70bda26da041c2690f12294449e82f70505013e220843d0e0d010e0588449009e02c40b7804301062d1c174812509e636044ec412584d2113c3b380e9124e15745b1404f8162010c0b78269010625242c18b770bb62d2c5b7814f0892013c0928b62809f020c021816f016211240278b4709e6113c6c0895901d21e9a092c53f0aae14d408581250589053e021808302de02c40278b4705e2053c3e8844f01d21c320a7c449016316145c98043010605bc0a78b770bc2172c0ba894905e202c462b8238816305d4178843f038202c211cc583087e2ddc2ee85f70bc2186c404817116a6088c17a856b0b36120c252853d14a5053e4a482e905e205d4021816f010616145c9843f137e2ddc2f085cb0bb62dbc5a5843f0fca042c5b28bb7029e128c22d4175968e0ba40ba89ad05d22d1c0b7804301060bfc4ec855904d20ba45b184ef13b905d65a3804302de09a4041894902ea08e40858a070a6a2d8c17f8a8109de2a1211ccb4705e222d43fa41758086020c0b78b770bb62dbc5a58269168e0bc42c28583058a26dc17a823902ea1f445c985730b36202c2418b5a8473010c041816f16ee176c5b789b7168e25242c2894f1726294422380e90f3d05d6021808302de2ddc2ed8b6f04d20b1417a85e10b962d2c2c18131009a05d41d98b1508b505d6021808302de2ddc2ed8b6f04d20b1417a8b4b168e25242c28583172605d450e83fb0ad6322a0bac58515160ef4276838911062d8a0b7c2e300ce2d1c45a8cda80872d1c17682e30b0a010c462843f1726230a021cb4705da15d40218085916a1b02021c295168e252417680431216042c17488d509d203dc178808308421614109841117ca02ec065817505f205bc04285e70bee18c418f82fb175a22f42ae826b052e15dc11d82390a76114412985ad0c190bee3458bce810b17bc1b3808485f32d745b2417585ee021607488bc808716145c9894905da010c5a38174808713a414a82ed05d2020c2c1804302e2019c21f88d080cf16145c9404382162d942e285cd0b962d2c5b7861f0bf610fc02188d100ce120c07488bb0ad6366c2cd406788b612941d584c48087042c190832305ea0bec17c8c250906112422d84a500860eac1e080850a7a1a3c03344e9852a2d1c4a482ed05d2020c171858309d21cac325864d0e6e1ce4396810b02e21be42e285cd0b962d2c30f85fb06420c8c17a82fb05f215ac2cd848308b6129422483ab0782021429e806689d30bb45a382e309d2113446244e9852a2d1c4a482ed05d2020c2c1844d11aa242c0b58bbf02162d9445e85c90b8a172c2b98633169617ec190832305ea166c24184590a7e15dc29d8916869f2b4c5654295968e0bb417885850f8e10fc5c987c2847313cc6c0891282eb242c21f88f8829f0e240fd850b0c4e2712092cd0f08b1020e45a808281f313e427440b78a1a298a058c80f0a3a1a6c40640838b0a02b40588be5010615d45a380e90dad02c60568575168e16145f289ce813315cc2cd4083968e0bc417682e30106026421f87db016a231204cc58505c60bc404180ad01322f943eb40998b0a0b8c17682f1010602b404c8be5016102662c282e905c60bb41788083013215740568b4717ca260c0b880b70aee039c14a82e305d2160c07c84830c3a309207cc58505d20b8c17682f10106026407c84a50c3e17f4623832281f30bc417682e30a722aca05bc083168e0b8c2c182e905da0bc42c28099130605c414a86390c76186c2fe8b5306460bd4278856b0bfe120c252853d1565026605687d5118202d45f2896881072d1c17882ed05d2020c68f8099010609ac056858505d20bb42ae8be511a202dc318857709de36044e140b78bba0a0428e81b10d36271204ccb4705d20bc404180ad05da16145f28d1f138d020e05682f105da16141098be5069e09ac2ae82f7193e17bc1b3814f0132090c2ee80f9024a0a642d985e90c7617e42bb831f010614ec11c82530baa175c2e185cf02ea10fc3e180b7003a2e5264fc2f704d615742f38298968f0b8c17485850b062d1c0184c9787a60e82027c2f7009d311e29d8ab2806315ac248859b0062055c2ff4c1b808a08c25a3c0e9168d306628e851f11e5302e4888b650f992f3628e84549793267c28f897e8d130bc42c2808f0d112eb666a80e901ad2e7629a8b62973314744e249b18a4626c25bfc10b15e302d457849ab993226aa4b3cc9912cd1f160858c0b16ed06fe248861c836b06d40df80148e0b1f143c480b50e6d02c605887050e5502c605780b111852d1e17882e90b0a160c24885b7095e06540ab84f09253059c4944b4596ee05ac5a24b1589063092585cb7702d634223ddc7bb1a8a02c405789028f771e4c38980b50e7d02065a187bb16ee2372028c08100a126de17b8366869b26dc1a689ac8fc71f8c21e87e8960f287c28e8a209603111c6564af785562e1a578ccfb02592ae625e85010f051c1655c87d701661c1255cc0b5015e1d42559c7df130d1f763ee84548fbf1f7c05a88c8956314744cb47dd8fba02d44c240e1892e0382557c05b01ad)) (q (ReplayFast.packedGroup 6 0x48469745e991d21cbc21d88e08baf2e545a681b1015a175a2f3c779089a283a2ebc647174211422a2c2f10a890d861b08b6c81a7282c21989fe80cf11fc069806708311756292871a8b9f0c1c2d28c4f193616622e6c26116f1143e230811d04f6143a08bc48d022d05e623d817887732ba41dc45c386222e2a2dec26f056230122ddc52313d905e62d181788b67149443b45ad891a348c660846889d70d7c275456782d602bc2b340ab815611a22b0c56d0ac115e60628646848b084469a82450b310aae292886e83ff0aac0ff4561861624322a2c05d0469138e0e984e289c3138458f86668a7f152c49a8301170514f61028c271b1114e61588b2a8a3314641688d248a330e5c2ca85188a1b2f5c2de854f08e60e5c6c38d2b08d10d56246815504a604662468c1081630c4c2988598809f02c4027411785be2cfc08c811706a9142e15a833089d312346bd44b99aea03ba1a9c4b906a513160e48cd68953169458b44a5839208da251c5ab05d62daa243c0af16c51216172866088a7114c1d0421585ee0854121445f88fe116e063841e88a30bc45fa44158b460b9a208c5a31929103e17a8b8a87b30bdc19042db84120b6a1e2c2df060e31846ce409399ea024a19fc2b5067d0f0e28a851b048e34b21e0c24512390ece23e8674875f13fc2bc858118010eae023898e86cf2a5c56b8a5a869f006c11b434d95ca0c6a19ec51d142d0c0622f83d1126905be0b7812085f70b8c16a42f994761072163cc910d690b1634a86d28577241c20d4295852a127a156c555052f103c14b4299830a11ec4a84297881a005214ac5a30b310a0e25a81590955094e2d1869f19fe12ba06fc0df09a5088e22784370f3506ee5868a9714fe10a453341af85c60814119417585da0c020b7c66d05b905a62168cbc829f01ac03c83f6824b110c21f887081f70a7412440ed9a8e1c4405a873c8167058407640b18842316c50884350ef502662d283071afd02061028d1080cf154c201840503762f1a027cc5b0f3a28142258a74808715b4246869e803f080c26481ae80370bc41718585168e010c6c082530102006c00f88290fc220b4134804f10222f940568b770bb6179403381730e2603a43e9856101070bdc14c4067815a2ddc2ee85f70bc2186c414858304460c8417a856b0b36120c252853d1065013e021801b05e2007c5a38829116a20aa00fcb470086252400d808104a60b8c00f899b0b0a013c03380ad0249019e543810b02de2ddc4ae85e10b962d940b580e90f59013e543810b0b06104405a8d0102de176c2f0895d16962dbc2e58573029d007e4a4801b0086007c02788b51411013e21e804e80a32bac547401f803e013c021801b05c6042c45a843d12ed007e129804f016a02040b880431292006c1718583025a17242e285cb168618245a58b6f0bf62d3419082f500a22d6c241801f0132249200fcd9f003e2eda028cd011329013e04081710086252400d825305c6019c52a8989021602cc171804300361e4c040898901d202c44a3401b8102094c5a3894905e20bb417182e90b0a2e4c00d8051009e160c64c80fb0332036c04184410166112c4b740b3815e05d2041c58301f632640b88083016602d421e874d02160d3a059c0fb07861d12041c17101060a5c3a8408396fe10f43a6404f80360bc42c185851726326407d8083009e1c22041c44108961fc2028c081003625245a382f10b06161417182ed1726094c17480510fb209a440480fb0332036c385817301660a0c56882f705561f3a028c58505c60bb41788b930102094c5a3894900a226042c180fb15ee1c14041405184a602d400d808102e2160c2c282e305da0bc45c98b4712920ba464c80fb0332036c02889710ee609a41418ad105ee0aac4954051887a006e4a48b4705e2160c2c282e31726020412982130036294464c8a07088a03ec3cf401b8b0616145c9801b01f6260c3aa8c99088a25ca00dc5650b06006c405857901f61c3422285050fe9006e2c1810b0036014405780fb0f1501462c1816f127e0ab4585878a8037042c21083fb016a2dfc68081690bb617845a585cb0c162ebc22c8bc3082a0f141d8801b00a2121c30b85ba8103094c0218b4712920bc417182e90b0a160c040896b13a21fa44ef810b1726270464c8d01016a0fec2ed85e11696172c3058baf178610541c4804d077a0d32040c94905d2010c2c285830102275c5c989bf087a26aa040c04305d202044f282e90086020428e8cab13c5020604082e90b0a2e4c14a8ab917310a562c282e901022e4c4e34081968e0ba4178825305c6160c21e80810aca15e44b382950a0a1f8a14ac10b16fe34042518c8f0bb5020617480430426219c12982f10fde042c20882ed047230e417a85830ad632245ad80810c25094e2c282ed04a62e4c5a38583170e0aec14a4297821602c214ac5830aca15e42828297052a327447d42978e5e1ce421e8732852b112c22088de84a72d1c4a482ed05e2010c17182e90b0a094c49088cb0f9a244408588dd123205c414a8619094a0f641ef88f50c6a240c1fd84a9009a0efa14ac8cb0f9a244408588dd123205c42e3861118162d6c0568be51205094e17682e9168e120c2c180431292244448c856b0b360bd417887cd11ba05c460982ed05c6232c17887cd021617bc30882c5058e) (q (ReplayFast.packedGroup 6 0x147440449598a3e26ca346c3eb1806160c5d58d710d1925460e0894988fe134c5de80d198d612fc06847b19132149453c47258e4a14943d849478a4627a24a0c7810a461ec246bc8d311ae0d4c46d43f989a635b41fc461799c6216a1fcc6171aad09c617682711256134c2a883f88adf113c2b747af8a061eba147c503051d134628184d08c3f168c30f46758ad619d2305c3070c150d1e1e883468e2316ac388453d85c614f227fc4ff1b19239623988e48f13168c3c443c1859e0f0249fc4030c510bbe03b82ee927b13f462a493598c2318a496c125199116be6b685ae925701fc544455f98c231d21a9c55f06a5049663d81250892222a3e1c7c3087e10cc403475f9256111c221875e92571d8c22789a68d9f113c21b879886cf015c3674333800e016c57a429f80b608d611b823504aa08420bec57506cd00c65c583330b46124400b81bf006201ac0be829f16e5249e27384b0924b110c227879081b315d462d80d908c5240e2d1803091870c541898c168faf070412d81f88c7f18fc24d8cf48f370c1c19f46fd831611ec5d1809d1a5d1b863c8842d0f350e0e1c184ef0dc20bfc45a87d687071b8437e838308be2492049c5a50ad6024a409c0e511e1202628f89ba8f5f0fac5e9428f83861344158828f017223c237ec3830dfa11fc61f46fd8fe21bf4370838302d211ec14f8b9689a31544268429d89220fc414f829c81e303c4690840501b11d263a48944820b04146bb43838706230c404892709de204c277844712061eba493c6e1124b249445a869c924b240c3708447116a1c9a3a4c4470e91240e370890309da2f4a489c56906a9202617f86e087071b844818809124a13b431a847d05fe2ce41df8341070622d4301480990121b82485c0b7087e244a481c92509da1e5c370892507d6202617f89031012242c455c69d087e22aa492c9030b51247621f842d1209246e484843b0e7924664a6843b0e91244e51c851f1525243648b84331211242e531843f15250fc65c58bc503650a7e1f88b8b053e06ca483c917087e2402481c8b50dc123d6515851f14f5041604d810491e711f42f58abd17fe100c2028aaf15e9237621f84331495131617684c4838f071c0648ca68c0f34fc30340bf8a9e02fc5e748d5868230da460c959087e2502306c3fb0c191b86370878d09e623043eb487393ea13bc4fc450f82be143a149c1c305251eae22784490f551f8e3f1869c90cf2e2c248837b19e91f8e221878d8fc6147429288728d2b148422a43b38a42222a019c4ed0c821a5445a803309da1e341d985a88f1b1e340e286fd18621fd604d8bce8d2b2304019878d036e1bf40e28a3b0bd61fd224fc163093d00ce276864100650e865938596853b065425640338066230446a874509de05a60b48694820311ec1788b84806700cc0e2810083eb038c3ed41018dfa13b426680e3179d00ce0fa85a3118215b4080803303a20a7419f41f58742038c37e88f080670aa437e84ed01c607d40198bce874315d446a86dc87333444313852f074102de5838523016d0536014802b0299094e1cc849304a5200660c84548faf20043eb47f58c0213cc27788668c031fd43008a9891ab13b426a84cd097e1bf407587da918b125c5cf48c388ee30fa460c4ed0ce1219e4338a14917b300c26a88bb880622c620287da870b00e45ea8384907f149441f48af8a4e23ca441c521108521c605c8bce90df22742938a2a905b11ec41648678a3e27aa416c5ab167920ae0e18b8e9027147452f47af8a3a1eba404c4ef1003147429288ae8e4f1ec429087268feb14742918a3c8fe3350c52d844d0f211fa627686408fc7285429088748fb707140db80148fb30f9c2584617897e130430b47d795321484458436788920d9a05fc0bf1a711f5625e8cd48fa310fc2168a248f9f10fc2168a250a3e29c23e3cd7d139610b44e047c39026202a3d3c7bf0a4e20023cbcbe70bd51e3627684d48f172f541d984cd0982241a3c4c56d063212542cd47458e8a292421d878c8e8b111c21687968e6f113421987968e5b11bc2c340638006018a395cbeb00c634ba0bbc17706691c460c88d068e1b30b4506446d994612cc236470b862e01f2382c01b0469185e06a86168df311f420b86d988fa100c483841e8da7111c221872e8d831b04399843b11ed1b0621684470e691ad601e83d70d511a5652684470f351a3e3478a7308761eaa347c44d08661e6a01ac03503e91a2e05f83708ceb1244129461781820052299ca3b120e0362272c193073b0a9413083308733168c30f83e90c2d0d56237835486070c0c6c742538b46094a068c0d119a50e3e2458465071e097c1cc839d16651216188848486b302fc17c403586b20d5c0e98571006a00dc13a82a1062e2e321acc3590a66139213bc277125919b61718b348ccf2d3422a450b8322142a330c4790969193602e84810291192e23b83c880cf1b640334639816a2d8a275c4eb1749187e24a8d6e8c3b09ec5c4461b9236109a30cc2b517650cfe69b859881270cfc04946179a8201f2129c2530b2d1856501843b0ef118360858b10876b16740ab8698832b01bc03c81948763043412b43ad893601f21d4c3b1076a0eb41d48ac2876b2c0c1da8ac487632b1c58483b11609182e185801719e9182617585608be7166c4b685988bdb) (ReplayFast.packedGroup 6 0xbfc0a18188817b02f40c2842d0886105447042998a3a2432135cc19007f15741c185770c6217740008d49036200fc13588d905321ebc28e83531996110c3fb42999a9206c414c426b807e15741c185770c621774135851d0a3e0ece05b8ccb100909ae1c1803f0766157413544018a3a147c1f0c8f5086e27aa1d9c55d0aee18c42ee8b4d015a35240d880f50f86147c665828d943a10cc50d40f58cd2106a01fc55d007e0e0c2bb86310bba2d340568d49036218ec2fe8001051a23642eb829901ea1f8a14cc8d90aea1bd436e428d8aba0e0c2bb86310bba2d340568001051a0a642d44353949a10dc4fc4299981e0a62146c383051a0d0628e8b0c851b15742bb86310bba2d340568c6483f3112421b8a6e828715741c185770c6e188c0fc851d028507e647b890111fa0d4c45a88de83130bfc29583eb1b260d04301838082eb0b8c3e44143885a242207fc2e50f91033e28e8882817b23dc21b88df017a061423d85a3095e0b9c241848d11d603fc47c40bd923a23dc21988fa807f02f401f8189000226a40e182b10072140c14781f9098a357a01fc0bd007e00041c18175051a033c6c08864819f15742bb86370c4618c42ee81430766332c06789bc8767235c466428d8f5e2022138cd6d1a9e1be20bac17510c907f66b685eb18d61b620bac0bd03fa0e0c0e088d90aba15dc3188175086e25620fec5030cc906260008477019a107a0bac5dd119a2e5428f81b111b22692094c341070102f605e83e081f303341588174817b04a400080bd01f21aec14740f990ca072407c8bf10dd903e605c842d01f102f609480bd10c904a609483e082871f9c21687e4825300fc1c18129124615742bb86310bba14743f68ccb138d04a640485030f2d00fe0008293007e000422f8383135204a42ae80f50aee02b431885dd169a10b4469412988be135a07ac47b030a303c0a381430b060b9c25784b502c61afc00180f4807f00fc3e340fd8526000207cc6b911e100fe22f8001800200fc3a3843b088e11344a5894302a2256a01fc001007e03e407e878f087e1ea432b867508f2250207ec0f9000200fc31a894081f3000401f879919661b3c21987770f5203c64a080678b461a3431e403f80020e0c223844d007e019c07889c5101a29640b5840f031103c6033803f089a00040a8855d070615dc31885dd104a0a3431a8455017a30ba033c03f089a111c00080670db625bc52c4067807e00042ae838307fe11fc0338419010711540568662807f1134223843b000229c40788a4a8003000407c8001010600fc31a851f0e8500fe000803e8107000404180f98a3a1d22041c44d000200fc0a886350a3e24da01fc51d12310006000803f01f2020c290855d070615dc31885dd196e1c0c38e8ccb12ce1c52041c0f9007e000404180fd02521484324896e825315741c185770c6217bc2ba8723027607f466e40fd807e00042ba85210e3d020e04180f9807e000422380f90252148407e851f08f221e2094c447089a0eca07cc44701f103f633b867481f310ec2908886807f000401f896a810700042908718807f000421d844d007e11dc5c980010876148428e889c807f225c31a8c2e8003000401f808301fa04a4138851d01f20a76492877884e315d445a84628253072437a8ac0810700fc0e480fd0252111c21d82ed000215741c185770c7617f41388083053a329c36884a509a10a7628f87c912f103e60e480f900fe0a72138c1c90dea1d7a094c03f01fa259c56040fd807e02f60e48270807f00041c180bd0252100401f8733116a1b4a01fc55d0aee18c42ee857504ce35245a681b1007e03f428f8ccb0efa11e437a867508c503f62ba80fd0e1203e4209865f0e1d1006200851f11e61cc2243c6350e6910062ae838304d711dc2f24129817a15d4000855d070615dc31885dd04d604a44ae8ccb0e7109ae317847d09b502f6000855d0706111c13584010aee18c42ee80bd08f2147c3fd828d11d502f621d8447017a121c3438674890f10ec22380bd0aba099c5b1803f0ce902f62ae88f7017a201a200c26b089e10ec000855d070615d423b85770c6217745c988b50bd20a343f9426b889a111c000855d070609ac40580bd11f509ae22680010aba0e0c2bb86310bba194423e851f11de0a343ff40bd84ce121a000c2f1183a000403380bd158100061788383080209ac3b0876508f600043b386750d811d9e1c1840104d615742bb86310bba18ec2fe85d709b7147426d47658eca1ccc39cc43f0e711d962ae85770c7617f431885dd0aea175c28f877e8c5f18bc5c98c668c5f15742f2c5770c6217745a680ad083d09ae17884010aba0e0c2bb86310bba18ec2fe8761183a113422388fb0bae147c58040838aba15dc31785e504d6020a3b0c55d070615dc31885dd05e211fc60e86519726107c6048c6688032544328857508021d8c3b2843f12de1d9a200c9510ed21004291876092e302b45b14951888e135c69d81c11ad225423c8c54b0d3d129600d83f117161f2403782f514d20c7c12784a481db03b46a3879090cb1474290886492df11ec33a496d8cea01d41f843ad893a0eb24b5c51d0e4d150628e854092cf140c58e484d8a4a213205ec1c30a0601fc05e44d18a3a293205ec4d10179257628e8790819f270c4e38353134d02f606780bc9013))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc135436f8daa1b7c37b84290dd10a9e28282a686d70e5428d4037806e0e1a1b2ca670f6a110454b42af83860abc5f88b3086bf1a6c2d4435583660f341f8433597f216e45ed42918a9e15442a484bf05220d846d04327943227b41ef8a1083930d7c1b28bda809f072402742ed8bd635b451d41c998b6072214cc47d07790a4e0e1869a84eb0d7c26e8bda84d70e6c28a424b848e082a11bccaf14fa29942158a16820b041419a421380da01dc0cb411b8afe046c1b78aac8393072422584310f3907263d6843914e9060e1f9836c82fb0f6c522411b864e0dac55340ff848214da07ecad702fa27e207ac56d06a9031628188bc817f2f3c13a8422817335b405f40838c4215da03fcd571ada11f46728af500520be46a7804380be01bc04683a7167100d64fc852313cd00be3c4856d08de00bc246811901560f4c1d185ad0022046a017c311008500760e984fd0069000600e802f0106000403f81fd1286110c3d78930810701fc00e802f12b610fc4a184330c6a252a018c01d005e0004018896108be250c03f8851117e110c498407f805e007449c4031805e00744ad80010062252c2ef843f128500c600e802f0866256a017c01d006200bc2a04031803a00c428e8945085a253201fc24b0b3100be01f8479003a09ac0178674808335b46ab84d30176032c5e7403f807e00c400e8575116a1b5a01fc01d189100c600e8c49000209c42a0801d800200fc020807f003a020c05c8143053211e40188189195d02e607e801d808200fc2ae838308aa099c00e80831a9215dc5b181b10c6202b46ab85dd0172149434e8ccb105d02e63e080b5111d007601f8455008201fc1c18083186a007407f80b8810701042d4407f808200fc041855d00020e0c06280f50aee18c431d85ef0bfa0a640a180f9132e01fc45440f9887e1a7207ac041007e30d2062c041007e03142ae838301f215dc318863b0bde17f407a8617185e0bdc1218321063e05c410c87c081eb020c0a18000818b03f4041c083007e010422a8383186a007405cc85b0a4a267a00ec55d0aee18c42ee8b950c7617f42f782150039020e01f804108aa15741c1857704ce2d8c05686310bba2e540d8813b010602e429382210a4a03146ab882f19962aa452c40c5870630bc5548802817322a421f80f5111d020e43189db087e27146ab8ce080ff0bdc1218219063d0106000804105da02e2020c07f0106084c01f855d00020e0c22a826704e203145b18183003a05d43ee401d8aba15dc31d85fd0c6217bc6a4826716c6007417b824300820c7a0c1c55d007e0e0c06285770c7617f431885c708aa35240d8826716c6000403f8271030602d452c8b5315520bd417b824f130a0b8c11b804d07662ec20c1c03f0106000403f8271101a10fc41240c5800200fc03f8455010609c4133855d07061fac31c89c480ff00fc2ae8001070603e42bb86310c7617bc2fe80c505da01fc0e48b490526060c4be4293807e157407c83830aee18c406285ef05da18ec2fe81c91692148c4cf80010b7a0312147c46f09d104be21b8a14818b0e0c01f84550aba15dc31885dd025e031466580b6818b00fc041855d070615dc31885dd08aa04bc0628523105d071e51b844913d104be01f838308aa03266a481b10aba15dc31885dd169a02b407a40c59006332c50f4083807e1574000838305e2020c2bb86310c7617742fe80c50192175c147845481930404000803f0192177c0978a37087e287a097c03f0a462a4c00080c9087e177c05b40c5815a031433340c9807e032451b84331451032629188f508662a4a041c03f0aba00041c180c9030a020c07cc03f1372148c4f040c9807e000406485df138a10fc4ed40838802020c32340c9807e2734219810113b502f66ab8d4f03960be201fc03f017a03e40648479033619d2064c0f9007e18d405e88aa806300c44b640bd807e000400d80b9070600fc0e380f9052609ac31a801b025e147405e89070aba15dc31d85fd0c6217bc2ee8d49169a06c45a487de817b15742bb863b0bfa02f440780c9130d04be28e812f0c6a241c2ae85770c621774665843f104d04be31a801b0a3a15742bb863b0bfa18c42e38a5b101e24040b88d4916a62aa40d882f5049e08dc026812f0767041c5f88604852700fc00d8001052603141474293838e03e401f863500360e0c3e4855d0aee18ec2fe86310bba175c4ba851d087e245a064c17107b102f62ae85770c7617f431885ef11f6260c05e8d4881730a3c06480b912550a3e0e4848e81c311cc07041c790ca00fc07c81c704d7006c3e441c7807e03e431a84d70a3a10fc4ee40f98b5200fc000855d0706006c40485770c6218ec2f785fd01f201fc0e48b490a3a147c4bf8183838e329c43884d281f315741c185770c62177401f80f9051e0a4c2ae83830aee18c42ee826b03050a4e28e851f07663062147c03f0036307407cc5a900020a3c07c8292851f0a3c149c51d12150a3e1c1855d0aee18c42ee803f17d209ae0568b4d183100fe000803f04d60a3c14c840f05260624676440f85da1f22200c1850af10a3e2ba82990dba1b541474299819a2af2135c5a9000200fc03f828f0801050e0e18538817b06c45a4403f8aba0e0c2bb86310c22000401f826b053207f405e8143081e110c21b88f6881f238421688de8287) (ReplayFast.packedGroup 6 0x58e008811c807300e40b144938b46124a271c01b05e50c061808234898f168c2b6825300da124e3c4856d09ba165c28484930e15130e2b6852d09c6074c27e84c2897302c412944ad8a4a20ea238c6d319710506185856d007a11c43548531028212e2238c2a503a610e2226c52d036500e601c809107e909ae263826a868f153c1a3436b898e0daa208c4030bd50ebe27f83ae81270ad404943e988fa354a1c2c50307090f8628c850c8763081409586b0871f063419b410f8a5a1042081c10308f60e3c08741c3838610cc226879886bf081429e8d5b0cda0f4c1d842bb849a0cda14ecd59091102660178d81005e346c2d4403185ca30ea017c02f0a0e0aec1f482f107c211c401783e905e2026415d80310aea0d7c14e88f101c603ac162447187d200c46b0802f05e20264478811118790fa62d4835f9a2a026615d802f0a0e0d7c178809907c31e544a44099857615d44e785750062026415dc02f08f6168c58c835e853b002c0228234816f0fa421680b6825f156c2ac86e2805f1a6c0978031005e0aec34d802307ca16a44008601003615642bb86310bba2e4c5f4858105390c0601384ac857711c448f8497118a30a41f18ae2853b02b403b8b77150630f414e8bc8825f1bd409782bb0a3a0f8215dca29086e27a2097c5230a3e04bc47a419595de1c3201ac3ff057500be01780b7005e065418084371a2a00d2180ca4d0a46286a017c19506be00c401183e50d3600bc2b682e3062230ec100833f0b4610fc586851d076900be21687cf060200bc2ef85db0bc62d2c31d85770ab21cec53b88150c1a289a2efc5df0a3e23b468087fc8bbf115468088168917148c51343e98bce1792180c97b0a3e26320cac031032a1a6c07487f1016e111c2ef41958a0e00c434d80e90b86065212fc5150602167a068c54f01a234e20e3c07d0bae0fa412f848b038d17a647a85e78a46147451445e5816e10b447a45df8a3a148c3c041c799be018e03181c68baf062c23d82eb0e55171e66880de8a0f00c4359835e887333346b942a1892e00f20e3c18b08f61bf42f64141854a15242a8830b05420cfa04cc0e90db9021e0e38438806302642eb80870d3600c41af85c713e6141c63582108133021c1af869b00622cb412d8a410282026214ec51d0539175e1af80870d3600c423a8b2c8b8f1a6c043882d006115fe01181a8853b148c4be41a9835222bc42141f3892e321a0e3c5250a4621220d4c5230a4a20da043c1c70afe0d7c520808704b636044f981a903e6140c0f882b5053a15fc1af8a4113e6360412d8087035207cc28181c70d3607c415a851d1969071e0e3857f06be2904043825b1b0227cc0d481f30c96140c0f882b50b7b1eac2f341c78afe0d7c520808704b636044f981a903e6140c325869b0a3a148c0e345b98a461d3a082c5ab056a064401c85ad0c5a04142c2861e8b5b329400b8b90882b148c292841510d1163e2d6844917f9088e111861482f705ec0c68538852f0c1c16f85a5097a2ad433c833681530e5c32d8d870406005414b8ba917ae02a42c745ad920a10dc47145898f72211c66588348aff1a6c000412581fa1494092457986a615062928cb089a328cc29388a4895b022c534806d04210a7614e8925088e27e21f2c4ed17760e0a1aac4d110aa148c42e43198e4e1474392420f87ca0efa0cac49106aa0652105c20b041d01de2b6807706320cfa0cac5a3032a12b229cc2b909b913ae1e683cb0b390dd61ba86f28987130c27544e9872201f226ec5310a5e01f226dc44d18dd135e26b8a210a4e224226bc5250a4621e2268c5270a4a25fa262c1ab048912d62238754894b0b245d7848f83f6117e1c486268873214c293893a84eb13e413a43f9872e11cc69284690a9e162432d407f97da01fa1dacaff14b1084e109833685c313b432083828523098c442852311710a2e291887c838729c421d87a88287141c6104023838628fc145802305c220ac0a141d5880e2bea0e6c0550779050e01182e10386050c4b381cd0522134a0e6c02302860b840ea87c9076a259c0e643b583860fe2151c4890779008e151864300450cbe25f8c9285632f3c26942938a4a24b2011c02305262da2151c1c3054506560ca8ba70a6e0ed2151c32f03aa0fe44b382b105460abc4e7847912050cbe0ea896705620fe4231411b963e046a124c51b0a2a14c461041d58526008c1458cf0807f0754124803e852b09b43b5420b84162cec03b807b0a620a542cf426d8eba0bdc3a542638a4e149452241bd872a1ab2011c023055e06f421c40238da2008a07dc2370a3a0d4a011c1c3091e0fe4149845f105616142c1826d05460cbc5f082af0ada0a846358263067e03ec011434995ea009c6c1805f076e01bc1a4448f852616a222fc2af08730a4c000435386a610b42218a02854315b418b81d10541008e01181f0825304a41db4419912210b444e44138ab21574460439b85ea16042cd41738736104c0b98828882b112443f44138ed60e6c3f7440f804e364a200cc6d0f65043e087807c87e305a465d43df8a4a299a19ec33d14310e1e1c3871282c7058c31643dd95f20ef2131cc2b1aa2098a1edc7b507b31494394421b843622da1d9c4c714620daa045c08b045d092e28d824b0a290c9e1ee8326873705b40b589de870f1eb40b8876a84d7)) (q (ReplayFast.packedGroup 6 0x10cc31a89088107156404184d883a331dc0e88cab1115055e0ab8aba83a3149452d41bd891a0464126869e835f18fc10b40a181b6035c050841683031fc41b2401d8aea0b1436e836f055200741c2416583820262071c1b107c901de21684430279013e0e084d500ba36044998549097a013c17489f316260604100879a809f06bc49984bd0982152412281c1009e010403b8501116a36040b280e3067e09540de822e81c712f46c0824d0a6e01e41e983cd1756038a0b2c1af126612f42608549048a013c2cc859702ca038c2c281d081c713040e08019053e08bc071823e83a324cc45a84bd0382013c02080770a0206f42c341af85c62c4c0e08367126615442a484bd1b02233c19f88c30a02331c0278041116a1b742a4854f075a186a027c501116a07040278b1311b2006c231404f8a0222d40d7801b009d06be28088b50c7a273a0c0c4c1097a096c4f98c5f04221864109407780ee006c49984bd0a9215446c08181119e0cfc1838311000106060e080770036006449984c1097a152414f824513e603ac0004077838223646c088b5126612fc1b184c1097a15242a88501038206bc03b81ef03da19ac0c081a480ef000403b833f03a218ac231407780ee0c4418b820318be1a64117853707a60f345d541af897a15242a7805d1b020ba459689f3162611cc26282ef035e0c142e742038a120594188831718be08c4117805716f601f41e88baa837b006c11b833d12be08dc2158ace8303147411b40a3933a248202eccc5037a028c32382f10c9a02740c0804700ba080c0da89ef0d5a12241698adf1829080e051864705e2193404e8181008e080c63e82b08407114411e82f101461934323809d030204546a78210837b15244994181837a12f450982b9036a080c00a40a38caa028c0c281810902017445a83dc8147040432a8ae7116a028a12ccd010bb62d2c5b78baf091e2eda0efc5c90b962d0c2fd81df050d08e654e8525116614746558a9a845b11f405e412b8a7a04ac379422b83621a6a0fdc1fb08be1172114c51d128d03be34a8714805f0ae40118229005e1f5434d87db081203ba114c0e9057201c4354849f02f60e72077c2b911e21a6c3ed8023057200bc25e829b16be1f5415c857300e20a94011822900261024077869b03ca0d4419c841d139d03be25e8ae10f060f0a038c6ef00e20ae42854071804600bc004807101dd08a616f82731ace158210bc56b15c9077e110832283b30b9461e84850222074c15841d78b4a062c63441d38d3631f20d2c1a518a628640e9809913d6149c0e0887483a7314c50c86c903a627e421f8a0f08f219d41a941d398a62864170847d18a628640e9869b036218d420f813d015a156c30641d38d921e340e3cd4f08b617aa09fc8bb0aa903fe18382df1956166462781af01fe01b41238337046604fc25341af99560cfa0d2c02311cd05b6057816d19f904f609e8a030a4a32ac436413d922a280200fc4770b4617ac1f5866100ce2af42c38d930aa612ac141840f175604f41798089045a08ac51d834716ae007a0cec1a50f0d05de17185a5060e06bc1d8415d87f20e5c35682ac818b09a408580c504720e2416481fb0c4d031605a810b1b3e2a8c5d7408185c60f8425e8081040a284c1b5855f18b22f740ae8b0f198501ae036806b0635028e0ce8ac8805f0a94017856d061610e401e402f805e077c0ec84d4805f00bc2ef8609018a0a94114402f83a22d7c15285df0a061f5c30b825900662b6c16285ab005e062c5ec8b1702ee0cec18181c6805f0a945af850300660b140e981d10f6e09dc01781d701463084032821684b30a9412c8b5f0589185e2ef80c517da127a2efcb5f0bbe118a30acd57005d177e0a085de8c1b2d8414346098c12036a300c58115a917b66c283f28ae3353c251c45b18050a7e25e8bcf09960a7a22dc54f142628ea0d3c1a701150eee28e8a0c86af11dc68e405f88f6116a014c05f00521352153c1eb09a5068628185a307d614ac13b87c917aa333c63f860f034233cc59383ba84ef0bfc1ab42598b5609dc153847b09462f6419d8b1702ee321412c81c6854f140c15383570521028e0518b5486af0fac29588d5033d0ab625e869b072e09220fac8450a4a248200ec1f5003908a6281856d0d520c2c35a88f1093e08a46038003199a0ab425e88c684ef15c449e81d3097609da0fac35703e9179e0148bca8bcb010404c45df9102127a1e7c41111b222c42f541dd83ba06aa1bbc3cf06ed175e3db852501d915161718c3c8a3320c405a8a6487bb0f741f943b7821624421cec6a906160edc1ce84dc893f00f435a849e8933364449f43b7893200f2184c39107ce0eda0bbc2eb061205da286c27317710c9e0148d82835715b4286417d864e2a5c0be8a18811706ac04544e584e60c445dc41418b561bbc18586b50f1213940a0807c851b1f44146450b86161ad43c485cd0a1507e623c867481a707e4069450d86221aaa284c04918350e561ca8b2e8407080c2a244ff872a00521fcc48105ca161c08a83f8876b23741da435f87220f3459741af86be06ba274c6970a2e082400a40c381861a1226dc5170a2a081c27444b589b612d44c1412189fe17d2031c5d700c60482283c4dd1a9513fe104855e86f70dec69944fd8b560b7c58943e1872e362429e854f07c1) (q (ReplayFast.packedGroup 6 0x2600580090059077614381c28117022c18040eb88fa0cca05fc2450036108c25f81dd0382006407580bf09aa2fa401381ed069d07761228423098232ac00d83ff038200641428003145e0a6c20e8027046a07741a7429b83fe32ac2c0847d01ea33c2142c01b038200641228423097e03ac05f408b800a022a122c551126500ae00d83ff00b618a401582348447012c27f421f8a2e325c28d402d802a00b406b417382e60e1a0e1cbcd047506d625f834a82b3056415c821f057233bc2c2819b038200620acc6f50ada05642a784bf036a2fa40758370836b03a40ac8c33097a22d45b481958d3a111c18c415999aa23c20abc5530c3903ee678805d16d103c614d856b1a6606bc29883ac81b70ce40ab86008177056459240678176019a065c32b094d02ee6c8836080cf0b2406d4043816e02ec07880670bd209c402f804280cf10dc05d80b701e2019c06582710f19032e11481a480cf019c10f85710b5102de06580bb01e21ebc05b40cb8aea03ea05dc0bb06820ed2021c47d082201fc0658881008502ee0118383036a02b40ca81c30176088c11fc1b1050902ee07880bb0dca23c20e1c0f1036a02b40118383050a06c4111851d0a42070a111c4330ab6183405541c38bd209c444e4195836a02b40118383032a163c28e828503620a1c2f1863b0aee156c09e844914e506d60da828518ca01fc0e08c2e836b10cc55e85e882d3101420181b5050903c607881690a3a1a3a0b4c0f102d21474111416982d2019c2d1847700460a1411f8b190b5103c60e181690d9e0914182843b01e10c163728a7b0ae2226a181c023047505a6659851d02d10916122843b02790bee5bb807a85e312641a442e38d360b360f4864085930ffc6d042bd96ea01ea158c60f00010ab628e8a8e85531494435429b80de01d429781ae84ff04441b584b71702157c2c58516826f1d6c13f813715720a6a14fc023057909fe28e8758847b00cc2bb40e38aba038a09bc75d004603bc13f82a9047a0a7c3a082670aba12d409b8abc853f168c589875b00360a7a11ec27f0eba08f41c184bd0eb60e0c27a84ef048a0d6c3ab423d8eba02640d882a9047a1d02154c75b0b721d7413f80230552149438b851d00361d643e487d5097a01ec509843f01ae2af43a842a980ba0a7a13fc75d04fe168c3ad852501ea1c5a14fc5250e2d038e5a18633172a038c2bb429b8e2e14943ad427f80f61d4c219875c8143028420f4245834a0914144877b02321ddc32985230a4a1db438d80810e9a017438381190eee12f413f876f087e10b41128775027a2fbc3b9427f9426017413f822d08fa0282147cbd519a50a2608c877715721752142c8d9013109f6225844503a109be23c8308845b35b4116425f9ada0f3a126cd6d0f1508ee00f89208423143c11d420f8a96097a0deccef041d06ce37785ac83170a245f84155816a0fec08587c51a1e2f7a0a9c5d317c904de1708970823314740d241178a4a148c43b805d13d903d60e0804f0131037e29288468157245c055851d042103362d0804e8103017404040ab907a149448b40a991ca02a204fc26f013e15442a98581082e037a03dc9991562183c03d8c5319b6266a03dc07b18a6266a03dc973089e10dc3aa898b01d218d404c80e5036e0ffc03d86af065e00d203dc27d019a106a01ec913051e03d401e848d0b4611bc03d846908ca054c2a5859b0bfe0b34396407b80f604642a58d230366303a03dc48d0b4611bc1e9807b0b6e055424683ab18461e44691407b8d4a0f4c2d1846f037a14c4126854b0a9a348c03d8b1905f6345c008804f074501ee1e981bd0a96348c24685310a92168c237807b074612ac0aa85d1002223c203dc023007a0554246846f07261f2409b82f316821f6c269403d891a168c23784ab007a1234147818b08de045c0bf80ab0b46055467b859d032601f4298869f0a96348c68b801107461bac523819107160fac231406389de13cc0d2403d850a123401e81170b4611bc03d806f00f20a6c67983c707ce13ac1e6806301550a6e2d18079091a045c237818b01560f4c194859c850b168c23784de84ef14743d94245804603ba11ec0231a9203be12282770e7e03bc11e42778e7a1474292845515721c5205ec63d08fa29ac05e42598b4a1912122c2450e61095627c8640848b148c39e423f88ee35ac01580a0847b1cbc21b848708e103be45a860f01dd08c63d28a55088a2822117c02311d108960858258820708941424063869a018c2a58102803f007c4808691045e1cf4221842d034a204c484422f803e111c48042138c2617c4252420380ba0592067c203019e084665584548407007c48084470e7a110c0d282030f5e06a2106c5a5009d033e0678203803e241a067c0cf05c61f2460c415d82ba083200fc01f0352059400fc01f04061a4406884d300ba084c48b821117360ecc219890907fe19742b5868a8427007c31a805f123507be1f78b66803f084c0f7845508fa033c1e4801e842f01fc23e80cb082209c4021c04315e9084e10981ef83de245a109c20d121e1a6c17087cb08fa18d400f8909058616ac22b83fd0aee161c464863106fe042c3088c50803f236c00f854b0bd5007e0f7891702a211f418e82110d2232fc48d80670972007a108c5a3122e07bc2d189068407115402e80ce83df) (ReplayFast.packedGroup 6 0x6ce07080990492050c1cc8ae1026a07a4198415d8ad615242a58c4d0bd615d436e41359896190206cc1a7057204e42a686b70ad60dd45ed852f02ba03842a58297056a183c09a80d882bb2ad4341815d0c0d04e609c84a901320bac0d3854901c21694124814307323444570859103ca2a8209cc5a5034e0bac2c3854d0d6e04e414b41a78ad6010a0cfc59b07ae16620ccc241057501c6038833e832f008c14e83a682bb0ad40ae8d3f1569057615a85cd0d05047e08f81a881c31694011815d054207cc2df849708da038404c83e3033a0752070c4a901c10576021803d110205742ba828d0a4606ea0c6c1e5066105f615e80aa82ef0bb436e4173889210f452a41698f6205cc0b48165047105a63d881c102e6289c2808bbb02d105ce0b98a4902ee29bc21f843d047230cc09e417782ee160c3e44177809e1ec20b9c7b10dc6071a0b4c51f14ed05062858140826f04dc4e3802311a2147429289c510be13944b4826902d2272406986310bba08ac140416983fe04de4e389b1138e04dc0b180cd1391058e0008cab02c50486172812082c7271c09bc52510bd04be25086250c9e1d8c13e8505134d047e5ba835481a7047c02184c301a6168c11e811f026e010c2ac855b025e124c0b187451492063c221813d05ce122a0b1c11f047a04bc09b85590ab6149444c852302d217ac51340d3847a047c2ac855b02c629bc06983850e6d058e08f815f8986010a09bc0430ab2156c1618a7914e60954224813c823f047c0a8811f02b218d405f80e9024f10542de411f823e049a095c44903a1049e11e8559024e03a452b41278172047208fcd81023b047408f844d033607e42d4411f8aea047a08ec575023a047e0ac829301f9047611e85590aae1284161803d0b86168c29a811d0a4a223442c867b02aa25bc3df411d804608f42ac883e81df0ad40d940038b4a15ac16f8c8707aa0c1c0f9813b05de127408e8bd1000503860f980e0807306443b88711079600e2075cb6f1696042c0fd8bb681cf29fc292889e813f1494390408b8116027a072c2df060e075a06bc60f0085029621f80b51739027e04f88b50349027e04f81a48117029404580b902ca22d43628a07087e071c4f840c58b461a6c26980990aa2152425f852b15d20e8205cc5a301e9014e18380530255022e0458a09014a344c04582ac80ff140c139831100fe00c456982dc80ff091c03f40b388fe0be2052c2ab013f183c451409d8a4a229a045c08b186616842b185010af634641448435140d022e2d08c3313fa04f2044c09903a602e4269407f8c822ed2035ca8f106226846828a7c80af148c51a402b810e35240d44003823e0474001802a805b1004035802301de015c09b869b036201fc01687130f261ed406284290f4a1e742918d990f0900b6646802d0ed611f459683da80d71eb43da802d0ed6148c292878516fa1ca202bc0891919014e18382eb0b4a05dc10286b10cda014c16c815f09b900b63da82770013323400487a5004603bc04481370f6a01ac389810b005a2dc413685250ada1ca425e8225142634c41168792805b01ac3898089026e00243d2802301de0c740d8805702e62dfc67e802d0f25015e044813700d606c4045826d0ada1c4c00487a5004603bc18e85a300ae0554179863d0f25022e00487a50e26042c01180ef17be02b46ab87ba80af1964249805707de067a044c7b50cb202041ec4009910200f43d6879308521e74203849700121e145eb840080ff3234035c05d07b50186292823a80b70e441af8514805b02b46ab401b95b2147407e401989022cbc1df80590445002e17d80aa8013148c3da40079956314c002c0bf0036001400085a50c7a0592002c0fb02a2008c05f801b0012001401a80070d261bdc36186a70cde3184133817105ea16c40d88018800f0024002800b0df21a8c003825d0ad6006c1ff80e7082e160417783ad0c3601f2003c009000a002c37c86a307fe001c016856b0036039c072801500b60eb403e835d084d016e1898201005500b6004802d000a002c37c86a300de0e94005800701ca00542b5801b179e06d41198c5d17d2109404f8aaa808b07041a740358ad6006c2d28c87060e125c24e849b18c20bbc12b83ad031a0962016c009000a0394022800b005a2f3c499402d808a001e0038034801715ac1ff8a8c800b00242b5801b07fe002c0028635034d002e016800b008a15ac00d83ff0df22fa40e0808a805b15ac1ff84c50b02105a005c1c10e090026004815104b6002c12c8d3f032e022437d402b8abe058c16c400b801216942b583ff098a27ca004c151116a02fc14f819902e6002c05f829f02a206640b980090056008c01680d70cb900b604e865c8057054445a83ff000a002c23e802b00b60efc5fd83e907b900260a88173033202fc14f8d030012054445a80eb001500260a88173033202fc14f856b004622d400d8009005a1544698806118b2126400540618036008c0a880bf053e00240168d0302e6066456e8ad100fe029403580af052a0182035c3b71195018605f8aed00d6197403040a5853e1f4c3f787e105ee02940598aec80ff099409387cd0fa61fbc3f082f70b622bb40d883c10e0900260cc800d008a0024093866e805b0ffc57d8151017e22d401687f500fd00b60b98199053e002e1f9817d15e5)))) (q (q (ReplayFast.packedGroup 6 0x11ec5ac801b120501de0368097010e01fc00d802300ee01b42ba808302c6135c292884b10ae20e417b80e30bf20c7c29d80930342032a041c42d00da025c01985a30a46149425e887b01ea307203fc06d0ab61574426407796b200ca036c0330b4600f406986310c2201b42e18b2305ca30f4241810700ee149403f845916a20fec526407f80da170c01982e5187a168c5918483007a034c3188611020e01dc292808b14a610ac536407780ee022c444842b112901de5f9845880db008c019847b00ee01b40cd8675016d01b615c849300da0fbc0bc407781a602343184063813206c408f4033806602e4041854100ed00ce2d1803f00c6006c05c802300662c4c17983110b3200f403f80c480ef02e404184190a4201dc53180878c1e0d4a03bc4470046018c00d80b90b4600cc58982f317c6020c23c86e10086131c03b40838046006c05c803300c6170c17987c880c7025c307806301062e2c1a94083812e183c0d280330b462c4c00d80b900460bcc041803f016212f42e3826f057211e42ba8315059601f4273836b1a220cd42ca84b1031e023c14f80ed06e5018e01980970b462c4c00d80b900460bcc03180839a7a0b2c0874063812e183c01180b900c60aa417080bb0aee18c429285dd0b11018e04b869b004613d405c85750362110c0494033806602e42bf4033813206c405c808701a618c42ee8287006602d426b4033804602e404c81b1010e034c31885dd0502150c143803f0b46018c18885990a5209cc2e1803302be175c3d38083039e18aa043c099036202e404b80870fd23522031c0630b4602e45c580990362008c00d811f0bc618ec08e8161037d018e05c803d013203941c184ed09c200cc0d884d7010e183c03140e5813206c4011808d0c62034c079408d813206c42ee811e807f01c407280b9011a008c0d4808d00e200fc2b185a30046013c0fa403f8a9215ac03885a301f200fa046c03f00e2168c2b5854901ca023407cc7c901eb01dc17384d3071a364a079cd49010d0236072808d007e15b42b4856b01e610b40b48d13013206c40438d4909de21ba079c0990362070404380639a92018c216816881cb023434d856301ca070414840e58a92313403885a3009e15ac2b180e700e2168c0278563007e10ac69340e18a4a069206cc09d152102362b6808d012f006c000408d807e158c2b58549011a29fc04b8a450856069428187830a4e22e204bc56300e215ac53f803f012e068421581a4812f168c027408d80e21494046851d0b46158c02788b6807f158c04b8a67007e149444940cb8aee18ec2fe86310bde15044a28891042a261a04bc0710ac615246188023007e15b401e856b012606c40628578812b21cc03184f514c1024e049806180c220e2049cd49128a1494425403f80e2168c07a856300e2168c533804f007d02362b18cf080e710a453e40718ac615ac36e8549189900fe2918a228037169407a807100e604d400d86b506161aa415288c718f203a42f58194803704d40728071002e00a400d403781f2310a014c5a5162611e4433849117160c943ec401b807e00a400d8503006d006e01f807101c203640728073005201bc0cb801a805300fc038813501ca005c0708073095203640d78029011a006e59c801a811b0f4c0cb4029989a140c2a88029077100fe038813501ca005c25480d901c2169401f81af079a182c1fb8d3309e21bd428183ad012e0c9c54585850672066404980ca807f023401f80e101b20394039806f032e0254130807107da12a407981e9099903ce0e286010bd90236269803f8122098403883ed01b201cc2d280e10952008c26084bb007e0234079813903e1023606c85a500e601c4072806f0976130401f80e1032e0244046826107da132c0fb829902730ad4560413580e6010a079ca3f09a6010423e82f10c29039603980710952036407085a505be0c1c62783d504221662039c02f057212f403884a901b203842d2807305be0c1c1e28c4f0b32084435b827b01ca313451781e9056a0d140ab40e580e213f418380d901c216942f9829680e701cc34d40bb8aba15646408443125d01ce0db8071097a09241c882b901b201cc05d837b01c203641058d11097a165424a84cd0a72064c09c40bb80e201cc25e81c5189a02ea039c07100e60ecc15c840b0fb501ce25e80d9004601ca05dc57502ed01c606c80e10b4a008c04c80bb00e216a425e82490a7e01ce0ce855480e30394377815f061603642d2807100e60502072c5a901c2026405d814301b2008c25e8249073200bc14e40bb813203642d283071aba313c2cc80e501e604ec0588297030e02ea079c09901b216941838599189e0f1416f80e104220b341ea40e581b216941838599033e313c6ae82df01c2039424a82ef042201f41ea8193052d03660798135013203642a484cd03d207942d283310c02164c25740f381b206442b5856d02fe03ca09ac0d90ada15ac09a817f032203ca09ac56d0b4a03645898d630a9204d426684d3027307a40c6413588f21694186830f0b26249a06cc549034e036409a830d0b22344461084d2826b03640d3856b01c2057409a80990286183c688817b18b504d60ae80d90272069c2a48c4d0c82134c09a81e90492179c19c8391159906ce03c850682bb03640d3854902ba06ca0dac2a70c81) (ReplayFast.packedGroup 6 0x13d42928d49107500be004800b011206c44878d4909da0a3a005c0511522002402e809c80130024017800b1642015c06c400b8012168c00580571522148c0278a34805f015c017802d0f460184390851d15721e82030c02f0a4a1e8a02bc01d00ae2a9402b80090132072c0dc80610a461bc41ab406180121b34251405780ae01c42684057805e07f404f87a2805f00bc0454051946a148c548402f80a2002c017844f13ae05ac03680af1522015c0d882870bba17dc33e81c1114d015e005844f1522018446c805680db008c005844f1221018607b800b06d2007411840518016113c411400b8012169c2b18bf6801300bc0118051001600244ea890f1042264c0b88c53152210fc529823f04d22dd42d885e305ee18ec06989548013002c0178009011611244eb8061087a04ba030c02f011611244eb85a10ac61af428e85250a46274c43089b5097a09c405e40098016022c2248c530a4a229c2918a350a3a2a3c22581c1001201040b9400b80a22a14005879f11fe193c0e08a870bca0072005c02f13a2008c055881d00f601844a780af12a6002c12885e3114218ec29180d3145a0334543406185ee159c3cf808b010a193c543405198a60184017808300020142030c02300c2020c0468955152201b4067408d811602344a7844912ad0236045808d0046244422480aa811b022c0428cab0139021600e84f501910186041802f10420184411800119560212030c82100c2208455c80848107020c0468c5315210236041831103fe1474547850d0139021629287bc8107007404184e5017e010a041c08b0106112454240838116149422488a080c3147440f402f856e006c0308a910a3a00bc547406180c2006c15b8083013900e615a803881070adc00d8061041a015a038c5250515018615b8a9100c22554410806d85c2099c06480a514a50186011890e80b31324007820904f200c46c38afc80a70074533402b98a600ac029805901721e3202cc0530f1a014c01581a50a3a1b1c5068229087e071c4fb405381c2014c25e82b900b200ac06986310bba00742b684d303620a04132813e80b3008c25e89331069014e0d280531956037a029c02b034a008c25e84d3099a06c40e084ed1a92149441a402b845e069401581170ff100ce24084d3038a06dc1ac87da805700ac08c8a17097a00cc508803d141208944fd8151027a0ff407585db011d00ce08c8a17097a00ac15f8123034a1b2c29288770066148c4f68a13015100ce01981a5135e149443b81710232285c0158a09044a33f44fd80ad045a16ea015c977034a00ac2d94033834a16cc0198a11034a148c5be89ec806706942dd8119142e1b2c02989770b4a128417482af11d200cc3fc857d0c7a2824038815513f500ce08b81a480570694365851d0a46285c04089ec803b007404b80d30c7617f40088033003600ac0e8813700b2147440681710cfa223c45a8ad880b3298c2908891116a03f2015c033003a00ac00e8097006610fc021806d02b20eea015c0970086056456b401d806600ac02c860f003a03a46414059897a362c019802b0aea008c02c8083010a0182041c0d30c6217745ba860f19b50166008802b01a618c42ee85750066008c2728061050e175c074801c805700ac15c84bd006615d401f80230d360704124829d0fb6183c25e82b30db900ae63584bd099a13b402c82b9097a00fc01180831956007c55f836b0d3606c401540838a0615d401986dc80b312f462682050066049200fc1c509a5004600f80970c1e007c04b80110d350156240805518e6052201bc48109ba14440e6403184f20b6a008c037003e025c02c803300620b9401f8b3701060234008826b15920062046c037006201641728b37003e00cc240814b012e12f417e803f0bea316455f8315014e1552041c4bd09020bf40a4814700aa33440d983f7003100de00f80970066026415c8083002223c40d8864109f601b401b4083807e007c04b803101320ae425e81c50fb6316466c4059810601640e2809880b3020c0188115003e00cc04b81d3008f0164240810d0222045402382e518fe05341de8c730bb21374103831309b615440b74083806204340888047003e025c01f8b81010613a426e808780aa021a041c0830362007c04b8047006204445c08115006600fc47887db011a0fcc29680370c8206d40f4809305a6046c3134093806600fc1a18182806f007c01980370046069401584ef012a10fc50540838062007c0418096811b145c16882d3041e1552043c4810222011c172827f04120b4c15180148107011c0888b8109a500de65580968063080c0118033003e025c25e803109da020c2bb8d8b006d020e01984fb082500de2ba86310bba05f421f80928063007c3208096803f007c01b80310066081c04180990c82076c0f481aa810712f4172827319422f8c188803f004612040ec805b00fa015463982a319d2030c090401f806e020c02e801f004612f401980d30c62177426981b1010d007e01184bd01a618c42ee808d003e261c047cd8b16e9023601981d1004612f406986310bba0234292883916ea06c46ca84ce811b149442b4087887e05f2041c099004606c406986310bba080c08f4037840600da036c443025500de01b803380660404036407f804612b203bc47b01b901b603b806d0066)) (q (ReplayFast.packedGroup 6 0x32ac039401380f20b9460e813b0026026c04b80310b0e006400f804b002a052c34d401f812e026c1728075014216346864019813202740504013814600fc03c82e5183a04ec0448073096e00642c5858d1a222f6c1048c0d002500661728c1d027612f400c8ca105ae0b54103805b09a601f40238086803309e413d82e5183a04ec25e84d3003200dc169801e806f0b9460e813b097a016c16c805507ee01244784013814600fc053807905ca307409d8209040e012435285130b3e165c18a82cf0b021224009839100aa01f2009c453006e01bc02c85c1002501665948cd11881005609080150b1a0162053c07905ca307409d84fb0c81028e03c825f00e501e6655801a80eb026c04b80a280df01e4037807506ed027e0118084806f0f1c229400f813e002c12580a1006e003c0ad40a58b461a7c694803e801302540488008805710f4015400988ce0022051c469001102862358008813f0e5c004409d873e002204dc115001102662068008812f11d40044095880e0022040c2b9010102160e184bd12660212049c2ff0251024624b8008804b05c4012400180020f7a047c00101cd00b6000802c811b0004051408b800208e2044c0011ac9021600081f4810700044ce407f8002098a039c001052101c600086e680db00043dd406b80021c02034c001149d01960008a7e80c700044c840618002279202fc0011051015e000883280a30004449404f800222e2026c0011159011600086808083000454b403d8002268a013c001131100760008964801b000440d400580022042001c001000a278c0068a95003a268402f8a65004e000c0394027800200144f1801d13420c1c2d2805f007e067c0138d8101fd009e000800513c600744d0805f14ca003454a801b006a01ca00ec001003a009c0038b68804f000400e856b000a278c2d2802308aa006c4188a65004e000401c800513c615f4678403980022da200ec001153e000402b8001001a2a540398a64801b000400289e30b4a008c22a801b106200f4004800d007200b405782870bb62d2c00e815108ee01044d0806b125233f2020c001008900760008039005a00144f18a65003a10bc4d08ca514f900e6000803d000a278c00d86ff028204140778237042e00e2006c001000a278c37f81b1001a050408280ef005629f4020842b14c901060208038801b000400289e3005a00344d082df028a33c2006c0010046115400d8831015e00f4004800513c6042c5bb801d0bb6178423b8b6f0b962cb45db821b02610016000802308aa013c006831104e601943028107003620c40318a9502e200145328519025a17245a181dd03621bd440c400d8002013c0068a95008b168c54f852300c2290a006c001003620c40118455000a14640b8800d004a22da006c0010046115400d8831000a14644b18a65199617842e58133009a2adc127804500e50016000804f0036018c54a8065000a29f454f852314860034028406580022f02031c0010b46013c678800100c321045b4404f8002018454a85a316d2013c6784061800226840118455003620c40b8805f14ca00fc6808b7f15e210a42ee8009020e29f42fb86a1092e0e6c190405f80022a7c02bc52304be290a028c431005500be0008cf0803b000401e80090b46008c22a801b106200bc532401b81f6000602b8051000209cc00e8099036e07145f183110ada28ec2aa84bf179e24d404d85850ce5000600d80010039014600d801d00a20006158800080a3007412f80d30c621774028805702c90166089800880af097c00e40518046018a021cd97001100de2328008806710ac015402f807e0552013c155001100960d681df0265008605a8bde803f011c13f401386da0e040154011807a0022006c00d08fa004404b8cef010211f40068011012e33bc009858300b21be4011847d082e02842a7832d1579004e0068011012e11f420b854b0aa602c40098299037a0c542cc859b0a22118416e401388fa105c202854f157a33bc31a80271b06180c274852d0251004630788b516d1003631a80d70c1e22d41bc8b688003004401781eb001a1904000400d805e00440098c1f0122070401081e7001a078c00f80db077e049a009c013005e12f40da4013805e00440e081eb049a16a2006c011036e004401780250066003429982ed00d201d415c83f50e220002006c013001a0d5a019c477002200bc60f8d4d012219fa017c25f005e0044019847702a2105c440854f0806010c15c821f03460d5a019c01f002200ac1f9801b000219041b68881163e07040f480650752112443f8525147100be0e28010803f004423f801f057200bc0638ce5116200ea017c47f005615bc00f82b9002222ec601401f840616a4008801f005e35b40688033072a1a5c1b5814f006d00be2d7802b0c6a017c0f782e3183e19ac13a81c8803f00ac000882d00ba112462140118d36025a005c4730013314c00580090406228c005800900ae002c017801112aa034c31885dd0012008c48784bd003e0ae40d881b705020a1c13280ad058e29b4028842d14a501460db80b2802300bc00584bd003e0ae4004820300a201840d881b7002228ec292884f01a615b43188c450aa90186005800900af022400e40518012080c03f402f801612f400f82b90012080c011808b002202240d881b7005e) (q (ReplayFast.packedGroup 5 0x2dfc3e2802102ce01c424182f501490006002805300120fec00380170026020c02b8011010205d4001804100e2000400781070a8a00745a685db00560bfc2a3808a801300440038005002e004c04180570016003401e817500e200240008107001f342c012400d857e0032003c005002600440038039007a12f400c800e802f0014009805700a600440118085011a005c003804f007200f425e8269001e0fec08580eb0b8a176c0818130802f008c04280050026015c0298011007e007c2d28001006a055401e4013895200140088013060601dc0004013813e00140308005002609a402e801100a6013c00d80370002009c14085dd168617dc109801704320b0200bc005002609a4008805d009e000401382810bb62dbc121801d02b2005a013c221043a16d4012c0e90039004e009803c802300140dd802500061484002804f0036015c0ba803d002200140298023007e168c0aa8084804b12f4269802508f200fc2d18b85004e145c1138598804f008c0428001007e00140298065004a11e415c853104a600ca012c1bb000b14740018cab0a4a14740018005094200ba002c525000a01e4039804d00a2008c04280010b4601dc0c2808f05ce00ca007c095001d00162928025009a027c01380070009009e292807300a2023c0c48032804b14746558002800b005428e8003006e00140e8805f044a01ea00bc0410056014a006c015001612cc0044005802a11e404486748003005400080050062003437780170051003601d8001000a00c400885a3004a00fc031806902aa0032002c0010b46009400a80051082001c0474005804600ec036800100220094016803f000a0054011802700c6138c3e44027802a11e400885a30046055400684e3170900160138137168a001201dc001004a168c00a8b1b011225bc04740018002010429289cf116a1c8a000c02d08820094016801503a2014c034800100a201e4002851d00060204013816d006f0244021403189fa0052012c421005a0b141f88463085e005423c83eb0b460a0c1738525170a01443448092803f002c59640078026007c04f80070106013c02b803100c200dc0128040806f013c01b806b0b0a19d201bc7c900fd00c616f80310b562c4c0394031803e0b7c003806b007212f401f8307078a1694078818109a607841c7401f803e001c2928039005f183c496401f803e14940228674803f11e400a40078c6a007c0038072803f2fa40178109075e159400f83ff01aa0304164837d03161552017c02f02120ebc2b2801f07fe00c401d8066806314040a9402f89ee19c200fc1ff0c6a02fc039401980ae08940294015805e) (ReplayFast.packedGroup 1 0xc53000600045528014800701cc12f8001802a027c00280170026015c029808300120fec000803d0216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20327 : (runProg 6 (evenMask 217) (s20327,get4 s20327 0) p20327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h75 h84 h98 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20327 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5007,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,Z5676,Z1051,Z1051⟩,(R u121 Z2115 121),Z3635⟩,⟨⟨(R u7 Z336 7),Z5264,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5818,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2394 126),Z4248⟩,⟨⟨(R u75 Z577 75),(R Z5379 u120 120),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1565,(R (R Z7741 u28 28) u98 98),Z1565,Z1565⟩,(R u114 (R u84 Z2707 84) 114),(R Z4724 u120 120)⟩,⟨⟨Z795,Z5543,Z795,Z795⟩,(R (R Z1866 u98 98) u108 108),(R u126 Z3202 126),Z4855⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5033 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 Z1089 54),(R Z5714 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,Z2189,Z3784⟩,⟨⟨(R u65 Z422 65),Z5285,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z6738 u28 28),Z1389,Z1389⟩,Z2454,Z4344⟩,⟨⟨Z651,(R Z5415 u120 120),Z651,Z651⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u62 (R u54 Z2781 54) 62),Z4776⟩,⟨⟨(R u1 Z817 1),Z5582,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1919,(R u127 (R u126 Z3291 126) 127),Z4879⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5204,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5747 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u44 Z2255 44),Z3881⟩,⟨⟨Z476,Z5327,Z476,Z476⟩,⟨Z1461,(R Z6992 u28 28),Z1461,Z1461⟩,(R u121 (R u114 Z2542 114) 121),(R Z4460 u120 120)⟩,⟨⟨Z693,Z5468,Z693,Z693⟩,(R u65 Z1698 65),(R u57 Z2941 57),Z4799⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z5610,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,(R u7 Z1981 7),Z3390,Z4933⟩⟩,⟨⟨⟨Z295,Z5239,Z295,Z295⟩,⟨(R u84 Z1225 84),(R Z5780 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2334,Z4068⟩,⟨⟨Z492,Z5354,Z492,Z492⟩,⟨(R u126 Z1533 126),(R Z7333 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2660,Z4596⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5503 u120 120),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,(R Z1814 u67 67),(R u57 Z3033 57),Z4827⟩,⟨⟨(R u84 Z1007 84),(R Z5647 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2047,Z3569,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5013,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1067,Z5685,Z1067,Z1067⟩,(R u121 Z2123 121),Z3710⟩,⟨⟨(R u71 Z362 71),Z5269,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1322,Z5828,Z1322,Z1322⟩,Z2428,Z4284⟩,⟨⟨Z603,(R Z5387 u120 120),Z603,Z603⟩,⟨Z1585,(R Z7754 u28 28),Z1585,Z1585⟩,(R u54 Z2726 54),Z4741⟩,⟨⟨Z799,Z5549,Z799,Z799⟩,Z1871,(R u127 Z3245 127),Z4860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5040,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z5721,Z1108,Z1108⟩,(R u44 Z2243 44),Z3833⟩,⟨⟨(R u65 Z430 65),Z5294,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1428 84),(R Z6841 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2489,Z4372⟩,⟨⟨Z657,Z5444,Z657,Z657⟩,Z1642,Z2825,Z4782⟩,⟨⟨(R u65 Z849 65),Z5589,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1925,(R u126 Z3303 126),Z4885⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5211,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z5756,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 Z2259 44),Z3984⟩,⟨⟨Z480,(R Z5337 u120 120),Z480,Z480⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6999 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2551 121),(R Z4504 u120 120)⟩,⟨⟨Z702,Z5473,Z702,Z702⟩,(R u65 Z1704 65),(R u121 Z2955 121),(R Z4810 u120 120)⟩,⟨⟨(R u114 Z908 114),Z5615,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u71 Z2010 71),Z3454,Z4948⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5247,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z5791,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2345 u125 125),Z4096⟩,⟨⟨(R u75 Z529 75),Z5361,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u126 Z1541 126),(R Z7356 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2664,Z4616⟩,⟨⟨Z761,Z5511,Z761,Z761⟩,Z1818,(R u127 (R u121 Z3055 121) 127),(R Z4835 u120 120)⟩,⟨⟨(R u84 Z1011 84),Z5659,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z2061,Z3575,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5019,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,Z5691,Z1075,Z1075⟩,Z2136,Z3735⟩,⟨⟨(R u71 Z367 71),(R Z5274 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1339 u122 122),(R Z5835 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u127 Z2433 127),(R Z4304 u120 120)⟩,⟨⟨Z631,Z5395,Z631,Z631⟩,(R u127 Z1592 127),Z2761,(R Z4748 u120 120)⟩,⟨⟨Z803,Z5557,Z803,Z803⟩,Z1900,(R u127 Z3255 127),(R Z4865 u120 120)⟩⟩,⟨⟨⟨Z163,Z5052,Z163,Z163⟩,⟨(R Z1125 u118 118),Z5728,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u44 Z2247 44),Z3859⟩,⟨⟨Z453,(R Z5304 u120 120),Z453,Z453⟩,⟨(R u84 Z1434 84),(R Z6858 u98 98),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2504,(R Z4412 u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5450,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1653,(R u127 Z2866 127),Z4788⟩,⟨⟨Z864,Z5598,Z864,Z864⟩,Z1931,Z3333,(R Z4898 u120 120)⟩⟩,⟨⟨⟨Z270,Z5218,Z270,Z270⟩,⟨Z1197,Z5761,Z1197,Z1197⟩,(R u44 Z2264 44),Z4000⟩,⟨⟨Z484,Z5342,Z484,Z484⟩,⟨Z1487,(R Z7072 u28 28),Z1487,Z1487⟩,(R (R u114 (R Z2610 u98 98) 114) u122 122),(R Z4544 u120 120)⟩,⟨⟨(R u7 Z719 7),Z5483,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1735 u50 50),(R u121 Z2962 121),Z4816⟩,⟨⟨(R u84 Z948 84),Z5625,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2018 71),Z3491,Z4959⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5251,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1271 121),Z5798,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2380 126),Z4192⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z5369,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u126 Z1546 126),(R Z7447 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2672,(R Z4640 u120 120)⟩,⟨⟨Z774,Z5524,Z774,Z774⟩,(R u44 Z1823 44),(R u121 Z3059 121),Z4840⟩,⟨⟨(R u84 Z1017 84),Z5664,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2074,Z3593,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5026 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u54 Z1080 54),(R Z5705 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,(R (R Z2185 u108 108) u122 122),Z3759⟩,⟨⟨(R u1 Z392 1),Z5280,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5863 u120 120),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u127 Z2443 127),Z4324⟩,⟨⟨Z644,Z5401,Z644,Z644⟩,(R u127 Z1598 127),(R (R Z2769 u118 118) u125 125),Z4771⟩,⟨⟨Z807,(R Z5569 u120 120),Z807,Z807⟩,Z1908,(R u127 (R Z3259 u125 125) 127),Z4872⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5198,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1132 7),(R Z5735 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u44 Z2251 44),Z3863⟩,⟨⟨Z469,(R Z5310 u120 120),Z469,Z469⟩,⟨Z1439,(R Z6922 u28 28),Z1439,Z1439⟩,(R u57 Z2518 57),Z4432⟩,⟨⟨Z682,Z5460,Z682,Z682⟩,Z1657,(R u54 Z2890 54),Z4792⟩,⟨⟨(R u114 Z897 114),Z5604,(R u114 Z897 114),(R u114 Z897 114)⟩,(R (R Z1973 u98 98) u118 118),Z3353,Z4925⟩⟩,⟨⟨⟨Z291,Z5230,Z291,Z291⟩,⟨(R u84 Z1213 84),Z5770,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2318 u46 46) u61 61),Z4044⟩,⟨⟨Z488,Z5348,Z488,Z488⟩,⟨(R Z1497 u125 125),(R Z7132 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2635,Z4564⟩,⟨⟨(R u71 Z740 71),Z5489,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1797,(R u57 Z3020 57),Z4822⟩,⟨⟨(R u84 Z999 84),Z5633,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2030,Z3550,Z4971⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5258,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5808 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2388 126),Z4228⟩,⟨⟨(R u44 Z559 44),Z5374,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1555,(R Z7646 u28 28),Z1555,Z1555⟩,(R u114 Z2695 114),(R Z4700 u120 120)⟩,⟨⟨Z788,Z5532,Z788,Z788⟩,Z1831,(R (R Z3118 u108 108) u122 122),(R Z4846 u120 120)⟩,⟨⟨(R u84 Z1022 84),(R Z5669 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R Z2082 u120 120),Z3616,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5008,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,(R Z5677 u120 120),Z1056,Z1056⟩,(R u121 Z2117 121),Z3651⟩,⟨⟨(R u7 Z342 7),(R Z5265 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5819,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2401,Z4256⟩,⟨⟨(R u75 Z578 75),Z5380,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1580,(R (R Z7742 u28 28) u98 98),Z1580,Z1580⟩,(R u114 (R u84 Z2708 84) 114),Z4734⟩,⟨⟨Z796,Z5544,Z796,Z796⟩,(R Z1867 u98 98),(R u126 Z3203 126),(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5034,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u54 Z1092 54),Z5715,(R u54 Z1092 54),(R u54 Z1092 54)⟩,(R u75 Z2228 75),Z3789⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5288,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u84 Z1422 84),(R Z6769 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u44 Z2461 44),Z4356⟩,⟨⟨Z652,(R Z5428 u120 120),Z652,Z652⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u54 Z2786 54) 62),Z4777⟩,⟨⟨(R u65 Z843 65),(R Z5584 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1920,(R u127 (R u126 Z3293 126) 127),(R Z4880 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5205 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5748,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 Z2256 44),Z3918⟩,⟨⟨Z477,Z5330,Z477,Z477⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6993 u28 28) u98 98),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2544 121),Z4464⟩,⟨⟨Z699,Z5469,Z699,Z699⟩,(R u65 Z1700 65),(R u57 Z2946 57),Z4802⟩,⟨⟨(R u114 (R u84 Z905 84) 114),Z5612,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,(R u7 Z1990 7),Z3415,Z4942⟩⟩,⟨⟨⟨Z296,Z5243,Z296,Z296⟩,⟨(R Z1232 u120 120),(R Z5783 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2336,Z4072⟩,⟨⟨(R u75 Z522 75),Z5356,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u126 Z1535 126),(R Z7343 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2661,Z4604⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5504,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,(R Z1815 u67 67),(R u127 (R u121 Z3045 121) 127),Z4828⟩,⟨⟨(R u84 Z1008 84),Z5648,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2053,Z3570,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5014,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,Z5688,Z1070,Z1070⟩,(R u121 Z2125 121),Z3713⟩,⟨⟨(R u71 Z363 71),Z5270,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1336 u122 122),(R Z5829 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2429,Z4288⟩,⟨⟨Z609,Z5390,Z609,Z609⟩,⟨(R u127 Z1586 127),(R Z7798 u98 98),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u54 Z2729 54),Z4743⟩,⟨⟨Z800,Z5552,Z800,Z800⟩,Z1879,(R u127 Z3246 127),Z4861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5048 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,(R Z5722 u120 120),Z1110,Z1110⟩,(R u44 Z2244 44),Z3835⟩,⟨⟨(R u65 Z431 65),(R Z5295 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1429 84),(R Z6842 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2501 u108 108),Z4384⟩,⟨⟨Z663,Z5446,Z663,Z663⟩,Z1644,Z2826,Z4785⟩,⟨⟨(R u65 Z854 65),Z5590,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u54 Z1927 54),(R u126 Z3306 126),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5212,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5757,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u44 Z2260 44),Z3985⟩,⟨⟨Z481,Z5338,Z481,Z481⟩,⟨Z1475,Z7053,Z1475,Z1475⟩,(R u114 Z2590 114),Z4508⟩,⟨⟨Z703,Z5477,Z703,Z703⟩,(R Z1706 u98 98),(R u121 Z2956 121),Z4811⟩,⟨⟨(R u114 Z909 114),Z5618,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u71 Z2012 71),Z3456,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5792,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2346 u125 125),Z4108⟩,⟨⟨(R u75 Z535 75),Z5363,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u126 Z1542 126),(R Z7360 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2665,Z4624⟩,⟨⟨Z770,Z5514,Z770,Z770⟩,Z1819,(R u127 (R u121 Z3056 121) 127),Z4836⟩,⟨⟨(R u84 Z1012 84),(R Z5660 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2067,Z3579,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5022,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5699 u120 120),Z1076,Z1076⟩,(R u44 Z2140 44),Z3737⟩,⟨⟨(R u71 Z368 71),Z5275,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1340 u122 122),(R Z5847 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u127 Z2435 127),Z4308⟩,⟨⟨Z632,Z5398,Z632,Z632⟩,(R u127 Z1594 127),Z2764,Z4749⟩,⟨⟨Z804,(R Z5563 u120 120),Z804,Z804⟩,Z1902,(R u127 Z3256 127),Z4866⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5054 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1126 u118 118),(R Z5729 u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u44 Z2248 44),Z3860⟩,⟨⟨Z456,Z5305,Z456,Z456⟩,⟨(R u84 Z1435 84),Z6864,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2505 u108 108),Z4416⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5451 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1654,(R u127 Z2868 127),Z4789⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5599,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R u54 Z1934 54),Z3339,Z4899⟩⟩,⟨⟨⟨Z287,(R Z5219 u120 120),Z287,Z287⟩,⟨(R Z1205 u20 20),(R Z5765 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2295,Z4004⟩,⟨⟨Z485,Z5343,Z485,Z485⟩,⟨Z1490,Z7073,Z1490,Z1490⟩,(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),Z4548⟩,⟨⟨(R u71 Z733 71),Z5484,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1773,(R u121 Z2963 121),Z4817⟩,⟨⟨(R u84 Z952 84),Z5628,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2019 71),Z3521,Z4964⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5254,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R Z5799 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2382 126),Z4196⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z5370 u120 120),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1547,(R Z7448 u28 28),Z1547,Z1547⟩,Z2674,Z4644⟩,⟨⟨Z777,Z5525,Z777,Z777⟩,Z1825,(R u121 Z3060 121),Z4841⟩,⟨⟨(R u84 Z1019 84),Z5665,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R Z2077 u120 120),Z3595,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5027,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z5708,Z1082,Z1082⟩,(R (R (R Z2186 u98 98) u108 108) u122 122),Z3762⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z5281,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u75 Z1379 75),Z5864,(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R u127 Z2444 127),Z4328⟩,⟨⟨Z646,Z5408,Z646,Z646⟩,Z1600,(R (R Z2770 u118 118) u125 125),Z4772⟩,⟨⟨Z808,Z5570,Z808,Z808⟩,Z1909,(R u127 (R Z3260 u125 125) 127),(R Z4873 u120 120)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5200,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z1135 7),Z5736,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u44 Z2252 44),Z3864⟩,⟨⟨Z470,Z5314,Z470,Z470⟩,⟨(R u84 Z1440 84),Z6923,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u121 (R u114 Z2535 114) 121),Z4436⟩,⟨⟨Z683,(R Z5461 u120 120),Z683,Z683⟩,Z1658,(R u54 Z2891 54),Z4795⟩,⟨⟨(R u114 Z899 114),(R Z5605 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,(R Z1974 u118 118),Z3372,Z4927⟩⟩,⟨⟨⟨Z292,Z5231,Z292,Z292⟩,⟨(R u84 Z1219 84),(R Z5771 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2319 u46 46) u61 61),Z4056⟩,⟨⟨Z489,(R Z5349 u120 120),Z489,Z489⟩,⟨(R Z1498 u125 125),(R Z7135 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2642,Z4576⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5490,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,Z1799,(R u57 Z3021 57),(R Z4823 u120 120)⟩,⟨⟨(R u84 Z1000 84),Z5634,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z2041,Z3563,Z4972⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5259,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5811 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2390 126),Z4236⟩,⟨⟨(R u75 Z573 75),Z5375,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1556,(R Z7650 u28 28),Z1556,Z1556⟩,(R u114 (R u84 Z2696 84) 114),Z4704⟩,⟨⟨Z790,Z5533,Z790,Z790⟩,(R u44 Z1833 44),(R Z3119 u122 122),Z4847⟩,⟨⟨Z1023,Z5670,Z1023,Z1023⟩,(R u57 Z2089 57),Z3618,Z5002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5009 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,Z5678,Z1058,Z1058⟩,(R u121 Z2119 121),Z3665⟩,⟨⟨(R u7 Z344 7),Z5266,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5820 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2403,Z4272⟩,⟨⟨(R Z598 u108 108),Z5383,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1582,(R (R Z7743 u28 28) u98 98),Z1582,Z1582⟩,(R u84 Z2712 84),Z4737⟩,⟨⟨Z797,Z5547,Z797,Z797⟩,(R (R Z1868 u98 98) u108 108),(R u126 Z3209 126),Z4857⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5038,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 Z1095 54),Z5718,(R u54 Z1095 54),(R u54 Z1095 54)⟩,(R u75 Z2233 75),Z3823⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5289 u120 120),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u84 Z1425 84),(R Z6783 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2478 u46 46) u64 64),(R Z4360 u120 120)⟩,⟨⟨Z653,Z5429,Z653,Z653⟩,Z1635,(R u62 (R u54 Z2787 54) 62),Z4780⟩,⟨⟨(R u65 Z845 65),Z5587,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1921,(R u127 (R u126 Z3294 126) 127),Z4881⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5206,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5750 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 Z2257 44),Z3934⟩,⟨⟨Z478,Z5333,Z478,Z478⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6995 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2547 121),Z4484⟩,⟨⟨Z700,(R Z5470 u120 120),Z700,Z700⟩,(R u65 Z1701 65),(R u57 Z2947 57),Z4803⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z5613,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R u7 Z1992 7),Z3451,Z4944⟩⟩,⟨⟨⟨Z298,(R Z5244 u120 120),Z298,Z298⟩,⟨Z1235,Z5784,Z1235,Z1235⟩,(R Z2342 u125 125),Z4084⟩,⟨⟨(R u75 Z523 75),Z5359,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u126 Z1536 126),(R Z7353 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2662,Z4608⟩,⟨⟨(R u71 Z751 71),(R Z5506 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1816 u67 67),(R u121 Z3047 121),Z4829⟩,⟨⟨(R u84 Z1009 84),(R Z5650 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z2057,Z3572,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5017,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,Z5689,Z1072,Z1072⟩,(R u121 Z2126 121),Z3730⟩,⟨⟨(R u71 Z364 71),Z5272,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1337 u122 122),(R Z5832 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u127 Z2430 127),Z4300⟩,⟨⟨Z628,Z5393,Z628,Z628⟩,(R u127 Z1588 127),Z2757,Z4744⟩,⟨⟨Z801,Z5555,Z801,Z801⟩,Z1894,(R u127 Z3247 127),Z4863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,Z5725,Z1119,Z1119⟩,(R u44 Z2245 44),Z3854⟩,⟨⟨Z440,Z5296,Z440,Z440⟩,⟨Z1430,(R Z6843 u28 28),Z1430,Z1430⟩,(R Z2502 u108 108),Z4392⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5447,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1646,(R u127 Z2862 127),Z4786⟩,⟨⟨(R u65 Z856 65),Z5591,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1928,Z3326,Z4887⟩⟩,⟨⟨⟨Z247,Z5213,Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5758 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u44 Z2261 44),Z3987⟩,⟨⟨Z482,Z5340,Z482,Z482⟩,⟨Z1476,(R Z7058 u28 28),Z1476,Z1476⟩,(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),Z4524⟩,⟨⟨Z704,(R Z5478 u120 120),Z704,Z704⟩,Z1723,(R u121 Z2957 121),Z4814⟩,⟨⟨(R u114 Z910 114),Z5621,(R u114 Z910 114),(R u114 Z910 114)⟩,(R u71 Z2013 71),Z3458,Z4950⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5249,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),(R Z5793 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2347 u125 125),(R Z4112 u120 120)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5364,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u126 Z1544 126),(R Z7444 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2666,Z4632⟩,⟨⟨Z771,Z5519,Z771,Z771⟩,(R u44 Z1820 44),(R u127 (R u121 Z3057 121) 127),Z4838⟩,⟨⟨(R u84 Z1014 84),Z5661,(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z2069,Z3589,(R Z4988 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5024,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1077,(R Z5702 u120 120),Z1077,Z1077⟩,(R (R Z2161 u46 46) u58 58),Z3739⟩,⟨⟨(R u71 Z369 71),Z5277,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5848,Z1341,Z1341⟩,(R u127 Z2437 127),Z4316⟩,⟨⟨Z635,Z5399,Z635,Z635⟩,(R u127 Z1595 127),(R (R Z2766 u118 118) u125 125),Z4768⟩,⟨⟨Z805,Z5564,Z805,Z805⟩,Z1903,(R u127 Z3257 127),Z4869⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5196,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1127 u118 118),Z5730,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u44 Z2249 44),Z3861⟩,⟨⟨Z459,(R Z5307 u120 120),Z459,Z459⟩,⟨(R u84 Z1437 84),(R Z6891 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2506 u108 108),Z4424⟩,⟨⟨Z679,Z5452,Z679,Z679⟩,Z1655,(R u127 Z2869 127),Z4790⟩,⟨⟨(R u84 Z891 84),Z5600,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1937,Z3341,(R Z4901 u120 120)⟩⟩,⟨⟨⟨Z288,Z5224,Z288,Z288⟩,⟨(R u84 Z1209 84),Z5766,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2310,Z4012⟩,⟨⟨Z486,Z5345,Z486,Z486⟩,⟨(R Z1495 u125 125),(R Z7128 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),Z4556⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5485 u120 120),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,Z1787,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4819⟩,⟨⟨(R Z969 u67 67),(R Z5629 u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u71 Z2022 71),Z3547,Z4966⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5255 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5800,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2384 126),Z4200⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5371,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1553,(R Z7450 u28 28),Z1553,Z1553⟩,Z2683,(R Z4664 u120 120)⟩,⟨⟨Z780,(R Z5529 u120 120),Z780,Z780⟩,(R u44 Z1827 44),Z3071,Z4842⟩,⟨⟨(R u84 Z1020 84),Z5667,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R Z2079 u120 120),Z3614,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5029,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1083 54),Z5710,(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R (R Z2187 u98 98) u122 122),Z3763⟩,⟨⟨(R u65 Z418 65),(R Z5282 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u75 Z1384 75),(R Z5866 u120 120),(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R u127 Z2446 127),Z4332⟩,⟨⟨Z647,(R Z5412 u120 120),Z647,Z647⟩,Z1606,(R u62 (R u54 Z2774 54) 62),Z4774⟩,⟨⟨Z809,(R Z5578 u120 120),Z809,Z809⟩,Z1911,(R u127 (R Z3261 u125 125) 127),Z4874⟩⟩,⟨⟨⟨Z194,Z5201,Z194,Z194⟩,⟨(R u71 Z1158 71),Z5743,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u44 Z2253 44),Z3866⟩,⟨⟨Z472,Z5320,Z472,Z472⟩,⟨Z1443,(R Z6936 u28 28),Z1443,Z1443⟩,(R u121 (R u114 Z2538 114) 121),Z4440⟩,⟨⟨Z690,Z5465,Z690,Z690⟩,(R u1 Z1666 1),(R u54 Z2894 54),(R Z4796 u120 120)⟩,⟨⟨(R u84 Z901 84),Z5608,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z1975 u98 98) u118 118),Z3375,Z4929⟩⟩,⟨⟨⟨Z293,(R Z5232 u120 120),Z293,Z293⟩,⟨(R u84 Z1220 84),Z5772,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2320 u46 46) u61 61),Z4060⟩,⟨⟨Z490,Z5350,Z490,Z490⟩,⟨(R Z1499 u125 125),(R Z7297 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2645,(R Z4580 u120 120)⟩,⟨⟨(R u71 Z745 71),Z5492,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1802,(R u57 Z3022 57),Z4824⟩,⟨⟨(R u84 Z1003 84),(R Z5635 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2042,Z3564,Z4975⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),Z5260,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1282,Z5812,Z1282,Z1282⟩,(R u126 Z2391 126),Z4240⟩,⟨⟨(R u75 Z574 75),Z5377,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1558,(R Z7695 u28 28),Z1558,Z1558⟩,(R u84 Z2702 84),(R Z4712 u120 120)⟩,⟨⟨Z791,Z5538,Z791,Z791⟩,(R u44 Z1836 44),(R (R Z3120 u108 108) u122 122),Z4849⟩,⟨⟨Z1032,Z5673,Z1032,Z1032⟩,(R u57 Z2095 57),Z3619,Z5003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5012,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,Z5680,Z1064,Z1064⟩,(R u121 Z2121 121),Z3689⟩,⟨⟨(R u71 Z361 71),Z5268,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5821,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2426 u63 63),Z4276⟩,⟨⟨Z599,Z5386,Z599,Z599⟩,⟨(R u127 Z1583 127),(R Z7749 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2719,Z4739⟩,⟨⟨Z798,(R Z5548 u120 120),Z798,Z798⟩,(R (R Z1870 u98 98) u108 108),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5039 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,Z5720,Z1107,Z1107⟩,(R Z2236 u108 108),Z3830⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5290,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1427,(R (R Z6840 u28 28) u98 98),Z1427,Z1427⟩,Z2484,Z4364⟩,⟨⟨Z654,Z5436,Z654,Z654⟩,Z1640,(R u62 (R u54 Z2792 54) 62),(R Z4781 u120 120)⟩,⟨⟨(R u65 Z847 65),Z5588,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1923,(R u126 Z3302 126),Z4884⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5210,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5754,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 Z2258 44),Z3976⟩,⟨⟨Z479,Z5336,Z479,Z479⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6996 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2550 121),Z4500⟩,⟨⟨Z701,Z5471,Z701,Z701⟩,(R u65 Z1703 65),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4809⟩,⟨⟨Z907,(R Z5614 u120 120),Z907,Z907⟩,(R u71 Z2007 71),Z3452,Z4945⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5245,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5786 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2344 u125 125),Z4092⟩,⟨⟨(R u75 Z526 75),(R Z5360 u120 120),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u126 Z1539 126),(R Z7355 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2663,(R Z4612 u120 120)⟩,⟨⟨Z758,Z5509,Z758,Z758⟩,(R Z1817 u67 67),(R u121 Z3048 121),Z4831⟩,⟨⟨(R u84 Z1010 84),Z5653,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2058,Z3574,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5018 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R Z5690 u120 120),Z1074,Z1074⟩,(R u121 Z2128 121),Z3733⟩,⟨⟨(R u71 Z365 71),Z5273,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1338 u122 122),Z5833,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2431,(R Z4301 u120 120)⟩,⟨⟨Z629,(R Z5394 u120 120),Z629,Z629⟩,(R u127 Z1589 127),Z2758,Z4746⟩,⟨⟨Z802,(R Z5556 u120 120),Z802,Z802⟩,Z1899,(R u127 Z3254 127),Z4864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5051 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),Z5727,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u44 Z2246 44),Z3858⟩,⟨⟨Z452,Z5303,Z452,Z452⟩,⟨(R u84 Z1431 84),(R Z6856 u98 98),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2503 u108 108),Z4396⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5449,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1652,(R u127 Z2865 127),Z4787⟩,⟨⟨Z859,Z5596,Z859,Z859⟩,(R u54 Z1930 54),Z3328,Z4894⟩⟩,⟨⟨⟨Z268,Z5214,Z268,Z268⟩,⟨Z1182,Z5759,Z1182,Z1182⟩,(R u44 Z2262 44),Z3988⟩,⟨⟨Z483,Z5341,Z483,Z483⟩,⟨Z1484,Z7059,Z1484,Z1484⟩,(R (R (R u114 Z2608 114) u118 118) u122 122),Z4540⟩,⟨⟨(R u7 Z707 7),Z5481,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1730,(R u121 Z2961 121),Z4815⟩,⟨⟨Z917,Z5623,Z917,Z917⟩,(R u71 Z2016 71),Z3472,Z4958⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5250,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z5797,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2377 126),Z4116⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z5366,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u126 Z1545 126),(R Z7446 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2671,Z4636⟩,⟨⟨Z772,Z5522,Z772,Z772⟩,Z1822,(R u121 Z3058 121),Z4839⟩,⟨⟨(R u84 Z1015 84),Z5663,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2071,Z3591,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5025,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5703,Z1079,Z1079⟩,(R (R (R Z2183 u98 98) u108 108) u122 122),Z3750⟩,⟨⟨(R u71 Z370 71),Z5278,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R Z5850 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u127 Z2439 127),Z4320⟩,⟨⟨Z641,(R Z5400 u120 120),Z641,Z641⟩,(R u127 Z1597 127),(R (R Z2767 u118 118) u125 125),Z4770⟩,⟨⟨Z806,Z5568,Z806,Z806⟩,Z1905,(R u127 (R Z3258 u125 125) 127),Z4871⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5197,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1128 u118 118),Z5734,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u44 Z2250 44),Z3862⟩,⟨⟨Z462,Z5308,Z462,Z462⟩,⟨(R u84 Z1438 84),Z6892,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2507,Z4428⟩,⟨⟨Z681,Z5457,Z681,Z681⟩,Z1656,(R Z2874 u120 120),Z4791⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5601,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R (R Z1971 u98 98) u118 118),Z3351,Z4921⟩⟩,⟨⟨⟨Z289,Z5225,Z289,Z289⟩,⟨Z1210,Z5769,Z1210,Z1210⟩,(R (R Z2316 u46 46) u61 61),Z4036⟩,⟨⟨Z487,Z5347,Z487,Z487⟩,⟨(R Z1496 u125 125),(R Z7130 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2634,Z4560⟩,⟨⟨(R u71 Z739 71),Z5486,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1794,Z3018,Z4821⟩,⟨⟨(R u84 Z997 84),Z5630,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2023 71),Z3548,Z4969⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5256,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5807,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2386 126),Z4216⟩,⟨⟨Z546,Z5373,Z546,Z546⟩,⟨Z1554,(R Z7643 u28 28),Z1554,Z1554⟩,(R u114 Z2694 114),Z4668⟩,⟨⟨Z787,Z5530,Z787,Z787⟩,(R u44 Z1829 44),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4845⟩,⟨⟨(R u84 Z1021 84),Z5668,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R Z2081 u120 120),Z3615,(R Z4999 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5032,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1086 54),Z5713,(R u54 Z1086 54),(R u54 Z1086 54)⟩,(R (R (R Z2188 u98 98) u108 108) u122 122),Z3764⟩,⟨⟨(R u65 Z421 65),Z5283,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u75 Z1386 75),(R Z5869 u120 120),(R u75 Z1386 75),(R u75 Z1386 75)⟩,Z2449,Z4340⟩,⟨⟨Z649,Z5413,Z649,Z649⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 (R u54 Z2780 54) 62),Z4775⟩,⟨⟨Z810,(R Z5581 u120 120),Z810,Z810⟩,Z1914,(R u127 (R Z3263 u125 125) 127),Z4876⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5203,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5744 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u44 Z2254 44),Z3875⟩,⟨⟨Z473,Z5323,Z473,Z473⟩,⟨Z1447,Z6937,Z1447,Z1447⟩,(R u121 (R u114 Z2541 114) 121),Z4444⟩,⟨⟨Z692,Z5466,Z692,Z692⟩,(R u1 Z1672 1),(R u57 Z2940 57),Z4797⟩,⟨⟨(R u84 Z902 84),Z5609,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1976 u98 98) u118 118),Z3382,Z4932⟩⟩,⟨⟨⟨Z294,Z5237,Z294,Z294⟩,⟨Z1222,Z5779,Z1222,Z1222⟩,Z2332,Z4064⟩,⟨⟨Z491,Z5353,Z491,Z491⟩,⟨(R u126 Z1530 126),Z7298,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2647,Z4584⟩,⟨⟨(R u71 Z746 71),(R Z5500 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1813 u67 67),(R u57 Z3032 57),Z4826⟩,⟨⟨(R u84 Z1006 84),Z5636,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2044,Z3566,(R Z4976 u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5261,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,(R Z5814 u120 120),Z1288,Z1288⟩,(R u126 Z2393 126),(R Z4244 u120 120)⟩,⟨⟨(R u75 Z575 75),Z5378,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1564,(R Z7735 u28 28),Z1564,Z1564⟩,(R u114 Z2706 114),Z4716⟩,⟨⟨Z794,(R Z5539 u120 120),Z794,Z794⟩,(R u44 Z1838 44),(R (R Z3121 u108 108) u122 122),Z4852⟩,⟨⟨Z1046,Z5675,Z1046,Z1046⟩,(R u121 Z2112 121),Z3620,Z5005⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20327 ok20327)
