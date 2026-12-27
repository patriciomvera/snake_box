import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s35892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 8633913990591875072044) (lf 2885984291) (lf 2885984291)) (node (lf 1581245) (lf 6051162634893771505672) (lf 1581245) (lf 1581245)) (node (lf 140752589619408) (lf 7674539171474529533974) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 79791760533807327459983364) (lf 3342667) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 105565599039546) (lf 12416589989) (lf 12416589989)) (node (lf 15369543875) (lf 828753600028393480) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545428901930) (lf 792723697592205344) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456905) (lf 105562176487435) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 7453151215494289850380) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 101166210596902) (lf 974947) (lf 974947))) (node (node (lf 10330573015638421454868) (lf 15436177510) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 65424633159703) (lf 134701314785312) (lf 65424633159703) (lf 65424633159703)) (node (lf 972895731106496662) (lf 828747003763834900) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105569) (lf 8781623065464292442182) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 9150548925446248644652) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 828743704423596040) (lf 12953575583) (lf 12953575583)) (node (lf 15772442787) (lf 7305649325995941199894) (lf 15772442787) (lf 15772442787))) (node (node (lf 1206973497100812292) (lf 3211615) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 90068884478223274941366282) (lf 8855464078357723643962) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044291) (lf 828759097586614280) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726061) (lf 108863999754272) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 1080947482513244184) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 9150666047623862812768) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 792710503452639244) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 891813892698193962) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 1026943867054456839) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 134701181026340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987383320) (lf 6493992585651732906004) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 126455917625396) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389105) (lf 7305586267904576503816) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 7969786155846221561878) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 647199) (lf 3391851) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 8634085138372831739968) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 7231979435594699227144) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143666798638) (lf 828753601907441700) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1237015) (lf 1026919677798285323) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 1103500665089097736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 7305703363693911605260) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023607) (lf 7969930285327948841008) (lf 2023607) (lf 2023607))) (node (node (lf 12684845197) (lf 8486313005409049673752) (lf 12684845197) (lf 12684845197)) (node (lf 12416622745) (lf 1103489672657010736) (lf 12416622745) (lf 12416622745)) (node (lf 6107521051) (lf 7231916391796985692180) (lf 6107521051) (lf 6107521051)) (lf 3195149))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 119858981978166) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6644359235) (lf 882780298318970888) (lf 6644359235) (lf 6644359235)) (node (lf 135805189808295) (lf 891795195900248086) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695919) (lf 3473779) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 123159664394326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314768067) (lf 8781559980984648679432) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 7969903257133114802212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782210711) (lf 12885426187) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 1103464382010146836) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 7969930265536739541004) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105533) (lf 114361558089808) (lf 2105533) (lf 2105533))) (node (node (lf 6375596055) (lf 125354526933016) (lf 6375596055) (lf 6375596055)) (node (lf 103916399648939) (lf 1103490773510832196) (lf 103916399648939) (lf 103916399648939)) (node (lf 12913153249393488019486) (lf 882786897133862932) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162391)))) (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 828739306377019400) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 747680004065984534) (lf 6778806339) (lf 6778806339))) (node (node (lf 10268844169) (lf 3260753) (lf 10268844169) (lf 10268844169)) (node (lf 1515685) (lf 123157785346106) (lf 1515685) (lf 1515685)) (node (lf 47833655337027) (lf 7453232278088559411208) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407546245323) (lf 792724797103849504) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1204243) (lf 125353386082315) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 8781316788803793485836) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 7453376409769309945894) (lf 679987) (lf 679987))) (node (node (lf 101715094462601) (lf 16107233392) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 134703462531104) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 747678904554356756) (lf 1777753) (lf 1777753)) (lf 17249018049))) (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 8486529189186280128556) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819325103) (lf 7674512142180183867400) (lf 12819325103) (lf 12819325103)) (node (lf 195719848542244) (lf 828753600967917590) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 11611021453) (lf 3490145) (lf 11611021453) (lf 11611021453)) (node (lf 129204227498147) (lf 12885491776) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035945575395639430) (lf 7453277314084833198088) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941733) (lf 130854232637472) (lf 1941733) (lf 1941733))) (node (node (lf 7748434236364146507923) (lf 11543085067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1103464381204840456) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434569) (lf 972854491231813644) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 7969885246033140170794) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033136959498) (lf 1117015861950873696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416639157) (lf 1103486373450989606) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930329) (lf 6494001592850987663380) (lf 136904298930329) (lf 136904298930329)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 3473723) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 8486511179185817124916) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 675614717204676616) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007335) (lf 936849887629803542) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 9150666030031676768320) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12101460473106039078920) (lf 7969849198544423469064) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507192090831) (lf 7969759141945038684196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47830836387863) (lf 12214255627) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 1103464381473275916) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 882806691430170636) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 891820490707484740) (lf 2039929) (lf 2039929))) (node (node (lf 12617728140) (lf 9150404799263056248856) (lf 12617728140) (lf 12617728140)) (node (lf 16711688377) (lf 134701986332720) (lf 16711688377) (lf 16711688377)) (node (lf 14698561738) (lf 8781442893991406600212) (lf 14698561738) (lf 14698561738)) (lf 3326221))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 128655075131446) (lf 12282355879) (lf 12282355879)) (node (lf 15235326147) (lf 972852292208558088) (lf 15235326147) (lf 15235326147)) (node (lf 16712081639) (lf 936831192174034966) (lf 16712081639) (lf 16712081639))) (node (node (lf 2214731789) (lf 3375481) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (node (lf 14027415693) (lf 8781623031379431981064) (lf 14027415693) (lf 14027415693)) (node (lf 1657386792661942320) (lf 8781623046772594769956) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7896026205551489900678) (lf 1105992) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 169328347742228) (lf 134702523645972) (lf 169328347742228) (lf 169328347742228)) (node (lf 65426780905495) (lf 6051207677487115059220) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753864851644) (lf 7969885257028256448574) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 1103512763743715396) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 7969885233938512265236) (lf 53332690018337) (lf 53332690018337)) (lf 3293463)))) (node (node (node (node (lf 286731) (lf 3227943) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 96111964126363120197550110) (lf 7674476113383164837896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 882787994900365334) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 3359063) (lf 352267) (lf 352267)) (node (lf 1450121) (lf 131953878499386) (lf 1450121) (lf 1450121)) (node (lf 56630687899719) (lf 8781397851398063046664) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 936839987327189024) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 774702707851493400) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 131957099724906) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 7231799293808627335180) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7969903258232626429990) (lf 2007251) (lf 2007251))) (node (node (lf 119309428007061) (lf 16643981323) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091735) (lf 1103478676735262756) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 882786895388737556) (lf 66526426882121) (lf 66526426882121)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 102266661453876) (lf 11611185315) (lf 11611185315)) (node (lf 7084410014100092207262) (lf 5682272789415183171592) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074083391570215076) (lf 7969741119849947774998) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1417357) (lf 3424613) (lf 1417357) (lf 1417357)) (node (lf 129205167055019) (lf 125357211287616) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166964805) (lf 855785093397463048) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 107758448312352) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268876947) (lf 1026915279751708683) (lf 10268876947) (lf 10268876947)) (node (lf 12953460909) (lf 1103475376321282056) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502259728) (lf 828753600296828940) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798679) (lf 972878686393663536) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698143899) (lf 1117019160485757030) (lf 14698143899) (lf 14698143899)) (node (lf 106115288719513) (lf 1103500667102363686) (lf 106115288719513) (lf 106115288719513)) (node (lf 136354006220952) (lf 7453232284685629177876) (lf 136354006220952) (lf 136354006220952)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8855274924974350483510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119024) (lf 7453178234893030866952) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577781959) (lf 855766398881218582) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302667) (lf 3408241) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 15301640264) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175328519692063694858) (lf 882780300064096264) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194287) (lf 936849888569327652) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517438318590189256710) (lf 1116992772206690358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 1103478675124649996) (lf 12148170915) (lf 12148170915)) (node (lf 12470404365078690807826) (lf 1071957875780075532) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 25233924184) (lf 1071964475802632260) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214846491) (lf 105563317338136) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 134703463465030) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 936849887495585812) (lf 120410617757850) (lf 120410617757850)) (lf 3260687))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 8486466144289054965814) (lf 11879637157) (lf 11879637157)) (node (lf 14161633475) (lf 6493992579054663139336) (lf 14161633475) (lf 14161633475)) (node (lf 1974501) (lf 828753601236353050) (lf 1974501) (lf 1974501))) (node (node (lf 3288473609) (lf 3473785) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (node (lf 14027366541) (lf 6051198665889813790732) (lf 14027366541) (lf 14027366541)) (node (lf 16175194289) (lf 7305703377987562766374) (lf 16175194289) (lf 16175194289))) (node (node (lf 13745439023113) (lf 136348502523976) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 1103472078725873686) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 828744804740546580) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577847487) (lf 7969885260326791331908) (lf 16577847487) (lf 16577847487))) (node (node (lf 53330676293657) (lf 9150666008041444212760) (lf 53330676293657) (lf 53330676293657)) (node (lf 855787295844155546) (lf 134703462727750) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510223393) (lf 7969903248337021779988) (lf 6510223393) (lf 6510223393)) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 128654404042796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575611) (lf 5534689829625983565832) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 82469680578582) (lf 15772475619) (lf 15772475619))) (node (node (lf 1400971) (lf 3342681) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 8634085135074296856634) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768226848774) (lf 7305676339897124077576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062978719843958954) (lf 891809487940616224) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403094675) (lf 963853892201398296) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 8855473100950141190230) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448519) (lf 8781325796003048243212) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 7305703380186586021930) (lf 2023603) (lf 2023603))) (node (node (lf 972878684850667668) (lf 1080981567373705302) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642841255) (lf 1103490771363348516) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287234073) (lf 972858889278324756) (lf 53332287234073) (lf 53332287234073)) (lf 3227907))) (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 117659824472116) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926223028256) (lf 6272568599774962565128) (lf 175926223028256) (lf 175926223028256)) (node (lf 65428391780423) (lf 7969759134248457289750) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 253963) (lf 3408231) (lf 253963) (lf 253963)) (node (lf 8633913991695816810634) (lf 136352327729216) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964745) (lf 936849886690279432) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076833871) (lf 936859778536783904) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12147957909) (lf 12080021511) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833297) (lf 1103489669972656136) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948559) (lf 7969741114352389636108) (lf 16174948559) (lf 16174948559)) (node (lf 16712130775) (lf 7453376415266868084784) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073868947) (lf 94568200896536) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297241) (lf 134702523826218) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376087627) (lf 828755799856988180) (lf 6376087627) (lf 6376087627)) (lf 3260681))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 8265006136212335362102) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730115) (lf 747672307484590088) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 882787996645490710) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 3539313) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 16643981384) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 891787499318853640) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 7453376408669798318116) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 1080966172666970123) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 1103490769752735756) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 7453376395475658784780) (lf 14698569923) (lf 14698569923)) (node (lf 16711884985) (lf 108863999950918) (lf 16711884985) (lf 16711884985))) (node (node (lf 2080595991) (lf 1008889885857742872) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814563866) (lf 16443179102) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909938767) (lf 7674701299961603538964) (lf 52232909938767) (lf 52232909938767)) (lf 3195157))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 8486529194683838267446) (lf 1450151) (lf 1450151)) (node (lf 55530236715075) (lf 7453223270889304653832) (lf 55530236715075) (lf 55530236715075)) (node (lf 1925227) (lf 7453376403172240179226) (lf 1925227) (lf 1925227))) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 114362766885004) (lf 828743704692031500) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175177937) (lf 891813892429758502) (lf 16175177937) (lf 16175177937))) (node (node (lf 48929945346057) (lf 15301640203) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424645268) (lf 1103490770423824406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 7674521155976508391444) (lf 135804250415255) (lf 135804250415255)) (node (lf 17181819070) (lf 8781623064364780814404) (lf 17181819070) (lf 17181819070))) (node (node (lf 87046201075363972919787536) (lf 8855256905078282829868) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12685107373) (lf 5460866824533992112136) (lf 12685107373) (lf 12685107373)) (node (lf 140752589619408) (lf 972858889681436692) (lf 140752589619408) (lf 140752589619408)) (lf 3326235))))) (node (node (node (node (node (lf 90117) (lf 3326241) (lf 90117) (lf 90117)) (node (lf 3422855203) (lf 9150422824656682041388) (lf 3422855203) (lf 3422855203)) (node (lf 12685058221) (lf 6124949611188743929864) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 7969687076654419230742) (lf 1859683) (lf 1859683))) (node (node (lf 9740205138888510980100) (lf 3178833) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 12482838586) (lf 11879620745) (lf 11879620745)) (node (lf 15369543813) (lf 7010510420318724866056) (lf 15369543813) (lf 15369543813)) (node (lf 1630361895557480490) (lf 882795691481792544) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940553) (lf 9060286475) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 7674512144379207122956) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1071957877524906022) (lf 974931) (lf 974931))) (node (node (lf 84122774184073) (lf 15704580202) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 134701985955872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108004270019068054) (lf 7305604288900155785236) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105537) (lf 972888576495386698) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335429) (lf 3440941) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 8412697176895033917484) (lf 29140078338053) (lf 29140078338053)) (node (lf 105015911309487) (lf 7231790284410349322248) (lf 105015911309487) (lf 105015911309487)) (node (lf 8634112179769926238370) (lf 7674584207470803320854) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887652990688889487364) (lf 3277151) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 8634112156672061128762) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127008023109831) (lf 7010555456314998652936) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 114361557975072) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 1116976279532273688) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 8855491123045232099428) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1071971074416656582) (lf 882782497342226444) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2040053) (lf 972878685991010346) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 1080987063388209159) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 1103512761596231716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930391) (lf 7305649324896429572116) (lf 136904298930391) (lf 136904298930391)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 128654940913716) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744817) (lf 7453160220494521352200) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400238163494748198) (lf 882806692101259286) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647215) (lf 3441003) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 8855446067257749012544) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101460473106039095364) (lf 7305766411889671651336) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13503521126143398363182) (lf 7305658340891777351716) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 30238247673875) (lf 1116991672695062580) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 134699301978120) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670224) (lf 7674638245168773726220) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781975) (lf 972874282844225584) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684796045) (lf 8855247886883911794712) (lf 12684796045) (lf 12684796045)) (node (lf 16711622837) (lf 1103490772168654896) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905995) (lf 7305703368091958116372) (lf 52232909905995) (lf 52232909905995)) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 123157516910646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13356277955) (lf 891787497707929608) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 7674755344256643710998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 3506547) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 125358687682646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634058124478159274122) (lf 7969930263337716285448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713616) (lf 7969930278730879074340) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6715326495144419672198) (lf 12886040640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 1103472078591655956) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 972854491634925580) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007277) (lf 118759604600920) (lf 2007277) (lf 2007277))) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (node (lf 103916399583387) (lf 1103496271069052996) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913148743045081579550) (lf 8781532965983954173972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211543)))) (node (node (node (node (lf 155655) (lf 3260709) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 11543314476) (lf 12013838499) (lf 12013838499)) (node (lf 35738356244535) (lf 7231754255613330292744) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 792716001010778134) (lf 7181492323) (lf 7181492323))) (node (node (lf 684626317392527492) (lf 3342673) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351817) (lf 125356808634426) (lf 1351817) (lf 1351817)) (node (lf 56629748359235) (lf 7674593206973476683784) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407546245291) (lf 101166210138144) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1543675923) (lf 126452897726475) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 128658296356966) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 675616912067182604) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 7674737338654227218470) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119307280507017) (lf 16107044875) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107957927) (lf 134704133701664) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 765693303332274196) (lf 53332287348809) (lf 53332287348809)) (lf 17248952545))) (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 8634103141776224976940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819325087) (lf 7969660047360073564168) (lf 12819325087) (lf 12819325087)) (node (lf 195719848296484) (lf 7231871356900223533078) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187981) (lf 3514795) (lf 1187981) (lf 1187981)) (node (lf 129205167038635) (lf 117660629778496) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575865442438) (lf 7674638242969750470664) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676909) (lf 891820483057057824) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 11543863340) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 134699301470216) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 6125057699778824273932) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 7969903260431649685546) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404369013426501148682) (lf 1053967664244621323) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 101717107974297) (lf 1103489671985922086) (lf 101717107974297) (lf 101717107974297)) (node (lf 136354476007638) (lf 828753600833699860) (lf 136354476007638) (lf 136354476007638)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 8486529193584326639668) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545776) (lf 8781325793804024987656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577847527) (lf 972878684648833046) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 14362001480) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663051) (lf 7305793433487435923464) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 7305703376888051138596) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447000599) (lf 1008906378532012039) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 134699569905676) (lf 3959840787) (lf 3959840787)) (node (lf 5839151123) (lf 891813890684928012) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161176) (lf 936856486981271620) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 103364428988556) (lf 102264782405656) (lf 103364428988556) (lf 103364428988556)) (node (lf 136902151184537) (lf 1103512762401538096) (lf 136902151184537) (lf 136902151184537)) (node (lf 14698561690) (lf 882806691967041556) (lf 14698561690) (lf 14698561690)) (lf 3162383))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 131953610063926) (lf 15503646887) (lf 15503646887)) (node (lf 13624729795) (lf 74773099184136) (lf 13624729795) (lf 13624729795)) (node (lf 1974503) (lf 8781623039076013375510) (lf 1974503) (lf 1974503))) (node (node (lf 3288473613) (lf 3408249) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 136353804124246) (lf 3288719403) (lf 3288719403)) (node (lf 13624713357) (lf 5534689831825006821388) (lf 13624713357) (lf 13624713357)) (node (lf 202317723467824) (lf 828755801064947750) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7896026205551422750854) (lf 1138760) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740181) (lf 1103486372243030036) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 6124994653782087483412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001711) (lf 7969903271426765963326) (lf 17249001711) (lf 17249001711))) (node (node (lf 104464276209814) (lf 8265105198911463276568) (lf 104464276209814) (lf 104464276209814)) (node (lf 102816351084699) (lf 1103492972668338246) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 891794096388620308) (lf 53332689952801) (lf 53332689952801)) (lf 3326231)))) (node (node (node (node (lf 548875) (lf 3260711) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 123156845821996) (lf 15235080355) (lf 15235080355)) (node (lf 11732417495893667069982) (lf 7969624018563054534664) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772459235) (lf 891795194289324054) (lf 15772459235) (lf 15772459235))) (node (node (lf 614411) (lf 3490135) (lf 614411) (lf 614411)) (node (lf 1515657) (lf 136351925076026) (lf 1515657) (lf 1515657)) (node (lf 98530627489893313900199942) (lf 6494019600652427411464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458690250) (lf 972868784883023904) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3422740499) (lf 810731504870522904) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622125) (lf 136355146301546) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 7305586270103599759372) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 7969930279830390702118) (lf 2007219) (lf 2007219))) (node (node (lf 119309428007049) (lf 16644137080) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107859607) (lf 134702523777060) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 891794094777696276) (lf 48934106505241) (lf 48934106505241)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 8264979113515059462196) (lf 12148056227) (lf 12148056227)) (node (lf 1581121) (lf 675614713043927048) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 747680007824130070) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3457381) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 126456722931776) (lf 129205167022243) (lf 129205167022243)) (node (lf 40136939708425) (lf 882806691161735176) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 909835981346619424) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190675) (lf 1053936879865249836) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686289) (lf 1103478674856214536) (lf 11879686289) (lf 11879686289)) (node (lf 12396716473473078771728) (lf 7305658327697637818380) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798647) (lf 7305793455477668479024) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 1080992560946429963) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184567) (lf 134701315244070) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454570648) (lf 7674593213570546450452) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3309887) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 7674539163777948139528) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15503777959) (lf 7305793441184017317910) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433739) (lf 3441009) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 15435874376) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385788735498) (lf 7453376393276635529224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 972878685588357156) (lf 16040943847) (lf 16040943847))) (node (node (lf 84023517546408279848181766) (lf 12482723851) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 134702523580428) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 7305766414088694906892) (lf 14698602707) (lf 14698602707)) (node (lf 136905775325369) (lf 909835988728627270) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846487) (lf 9150449835259330035736) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 134703731900490) (lf 34638576050203) (lf 34638576050203)) (node (lf 794715) (lf 972878684514615316) (lf 794715) (lf 794715)) (lf 3293455))) (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 8855401025763917086774) (lf 12416508069) (lf 12416508069)) (node (lf 15235375299) (lf 7010501413119470108680) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 891813891624452122) (lf 2040037) (lf 2040037))) (node (node (lf 5435957257) (lf 3506553) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 128657491050586) (lf 3154468903) (lf 3154468903)) (node (lf 15906513037) (lf 6124985642184786214924) (lf 15906513037) (lf 15906513037)) (node (lf 141303419363537) (lf 7969786164642314584102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 48929945346069) (lf 14362402902) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759972) (lf 1103478675795738646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 7231799298206673846292) (lf 119311441748119) (lf 119311441748119)) (node (lf 17181884654) (lf 7969930296323065118788) (lf 17181884654) (lf 17181884654))) (node (node (lf 10625612834976808763408) (lf 98967589650476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 846779546229620890) (lf 1103512763877933126) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287299617) (lf 8781559987581718446100) (lf 53332287299617) (lf 53332287299617)) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 666607513789169672) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 6125057705276382412822) (lf 15504007363) (lf 15504007363))) (node (node (lf 1663115) (lf 3178845) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 8855446063959214129210) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217821735768159698950) (lf 7453250292487068925960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 936845484885409824) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013707411) (lf 981868290710913048) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 8855491115348650704982) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 7305604284502109274124) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 7969786166841337839658) (lf 1859795) (lf 1859795))) (node (node (lf 7969822186296669536392) (lf 1080981567642140758) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642841239) (lf 1103492970386636836) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 81370168950804) (lf 66526963769369) (lf 66526963769369)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 119858847760436) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926222913568) (lf 6493929528659879837704) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 7231916392896497319958) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385035) (lf 3424615) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 8634040102376557953088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933703852101) (lf 972878683709308936) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833839) (lf 972888576092618784) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516071190661) (lf 12080701492) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 1103490769484300296) (lf 12953460881) (lf 12953460881)) (node (lf 16175079633) (lf 747674510265991180) (lf 16175079633) (lf 16175079633)) (node (lf 16712130743) (lf 7674737344151785357360) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539877081226) (lf 9150359763266782461976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 1103490771766001706) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 7231889370199221420052) (lf 6376087579) (lf 6376087579)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 12214403126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5570601027) (lf 792708304429383688) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941383) (lf 8781532967083465801750) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 3359091) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 1008923970718318664) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246211) (lf 7674755336560062316552) (lf 15772246211) (lf 15772246211)) (node (lf 16040911023) (lf 7674737337554715590692) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985504407) (lf 105562176553024) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 1103496267310956556) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 7674737324360576057356) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812229816) (lf 1071965575314260038) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228112411) (lf 117657945423896) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 134706147819630) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909938719) (lf 7305793440084505690132) (lf 52232909938719) (lf 52232909938719)) (lf 3227925))) (node (node (node (lf 40133852209157) (lf 3244363) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508041) (lf 8855464076158700388406) (lf 12416508041) (lf 12416508041)) (node (lf 55530236715013) (lf 7969732104954111623176) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030076604459) (lf 7969885237237047148570) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 129756332376204) (lf 7010429357724455305228) (lf 129756332376204) (lf 129756332376204)) (node (lf 17248952529) (lf 909828290939273254) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143619751945) (lf 15301959780) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 1103496267982045206) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 7969669061156398088212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16510730430) (lf 7969903275824812474438) (lf 16510730430) (lf 16510730430))) (node (node (lf 10625756967207516176400) (lf 9150404810258172526636) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1548475) (lf 5534653800828964536328) (lf 1548475) (lf 1548475)) (node (lf 15101264080) (lf 693636808134836246) (lf 15101264080) (lf 15101264080)) (lf 3178785))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 105564659515436) (lf 6644080675) (lf 6644080675)) (node (lf 1548469) (lf 6272523563778688778248) (lf 1548469) (lf 1548469)) (node (lf 6913040483) (lf 693636812295585814) (lf 6913040483) (lf 6913040483))) (node (node (lf 9740205143287027277830) (lf 3211601) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450149) (lf 117660227125306) (lf 1450149) (lf 1450149)) (node (lf 125357547602052) (lf 7231871349203642138632) (lf 125357547602052) (lf 125357547602052)) (node (lf 13355938164155175485482) (lf 936838887815544864) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14027202705) (lf 117656804573195) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 7969660049559096819724) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 7969876236634862157862) (lf 974899) (lf 974899))) (node (node (lf 101715094462613) (lf 15704342539) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 16443179040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108004270018969750) (lf 7674539170375017906196) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249018097) (lf 972891875030270032) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 8855446056262632734764) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309471) (lf 7305577260705321746440) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 7969732112650693017622) (lf 1876069) (lf 1876069))) (node (node (lf 1206988890464952330) (lf 3318163) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 102816082665643) (lf 8855491099955487916090) (lf 102816082665643) (lf 102816082665643)) (node (lf 963883583311200390) (lf 7231916385199915925512) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974509) (lf 118759604551712) (lf 1974509) (lf 1974509))) (node (node (lf 12013756563) (lf 11543085063) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1103458883646619656) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 909804095509102604) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 7305766430581369323562) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707987) (lf 1080987064931844192) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 1103478676869480486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 7674584206371291693076) (lf 123709622509721) (lf 123709622509721)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 131953475846196) (lf 15369412773) (lf 15369412773)) (node (lf 106115557171377) (lf 7674521149379438624776) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911075) (lf 891813891356016662) (lf 16040911075) (lf 16040911075))) (node (node (lf 81605370723245044590002182) (lf 3457387) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8855464081656258527296) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101460469257547055112) (lf 7453340364479616499720) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503516619794991923246) (lf 7969741127546529169444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 47830433718291) (lf 12214255623) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 1103512759717183496) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7969786150348663422988) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8781623053369664536624) (lf 16577781943) (lf 16577781943))) (node (node (lf 10335977612) (lf 100065759117336) (lf 10335977612) (lf 10335977612)) (node (lf 136901614280857) (lf 1103496269726875696) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909840411) (lf 7453277320681902964756) (lf 52232909840411) (lf 52232909840411)) (lf 3260685))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 125356540198966) (lf 12282290339) (lf 12282290339)) (node (lf 13624713411) (lf 909801896485847048) (lf 13624713411) (lf 13624713411)) (node (lf 16711999717) (lf 7969903249436533407766) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 126458199326806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415749) (lf 936823495592640520) (lf 14027415749) (lf 14027415749)) (node (lf 202317723713584) (lf 936838888755429412) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7895918115861830975622) (lf 1008911878707740736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 169328347856932) (lf 1103473178103300116) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 8781623033578455236620) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007229) (lf 1071975470918910040) (lf 2007229) (lf 2007229))) (node (node (lf 10671579287) (lf 128653061865496) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 1103500669115629636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 7453376399873705295892) (lf 1843297) (lf 1843297)) (lf 3227927)))) (node (node (node (node (lf 548871) (lf 3162407) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 981879282807144492) (lf 15235063971) (lf 15235063971)) (node (lf 35738356244511) (lf 7305541231908302716936) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913024067) (lf 101165136347158) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3277139) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 126456320278586) (lf 12416589961) (lf 12416589961)) (node (lf 47834058006599) (lf 7969741112153366380552) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 882796790993436704) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812111379) (lf 128651921014795) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 6051207673089068548108) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 7969885243834116915238) (lf 2023669) (lf 2023669))) (node (node (lf 119309428007063) (lf 16107266160) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107957911) (lf 134704670638112) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 792714901499150356) (lf 66526963769431) (lf 66526963769431)) (lf 17248952513))) (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 8855464070661142249516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 666607517949919240) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 7305658333195195957270) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611021453) (lf 3375461) (lf 11611021453) (lf 11611021453)) (node (lf 102816082649251) (lf 119859653066816) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486466157489704943750) (lf 7969786148149640167432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941677) (lf 909834881834975264) (lf 1941677) (lf 1941677))) (node (node (lf 29138736029715) (lf 963864887317676076) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686383) (lf 1103472077786349576) (lf 16174686383) (lf 16174686383)) (node (lf 53331750363153) (lf 828752500785184780) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 882806693846089776) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957989897410068490) (lf 1080989262411497483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136901614297269) (lf 1103490771497566246) (lf 136901614297269) (lf 136901614297269)) (node (lf 123159866687640) (lf 7231871355800711905300) (lf 123159866687640) (lf 123159866687640)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 8855464075059188760628) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 828747002958528520) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 7231979443291280621590) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 14630469704) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175256455500754599946) (lf 7453367386077380771848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 7969786163542802956324) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447049751) (lf 1008906378532012043) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 1103472078054785036) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 972878683977744396) (lf 6107586627) (lf 6107586627)) (node (lf 25233924214) (lf 972885284000301124) (lf 25233924214) (lf 25233924214))) (node (node (lf 12617678988) (lf 8633913979596758794264) (lf 12617678988) (lf 12617678988)) (node (lf 16711622809) (lf 134702926594110) (lf 16711622809) (lf 16711622809)) (node (lf 14698496154) (lf 891813891221798932) (lf 14698496154) (lf 14698496154)) (lf 3211535))) (node (node (node (lf 319495) (lf 3260743) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 136351656640566) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161600707) (lf 6125057697579801018376) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 7305649328194964455450) (lf 2040039) (lf 2040039))) (node (node (lf 5435957261) (lf 3424633) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (node (lf 15906463885) (lf 5682263784414951669772) (lf 15906463885) (lf 15906463885)) (node (lf 17248952559) (lf 7969759143044550311974) (lf 17248952559) (lf 17248952559))) (node (node (lf 1253401) (lf 117656804573256) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 1103489670777962516) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 6272568606372032331796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001663) (lf 7969930293024530235454) (lf 17249001663) (lf 17249001663))) (node (node (lf 35736342749209) (lf 8634040080386325397528) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844221098) (lf 1103496271203270726) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510288977) (lf 8781541973183208931348) (lf 6510288977) (lf 6510288977)) (lf 3490073)))) (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 11732412989545260630046) (lf 630578720930889736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 936831191234117654) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 3178841) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 8412697184591615311930) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 828755799051681800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458690218) (lf 972870983906312224) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5570224147) (lf 83571943997464) (lf 5570224147) (lf 5570224147)) (node (lf 62125695688749) (lf 136355548954736) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449862223) (lf 7674521151578461880332) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 972868785286086694) (lf 2023651) (lf 2023651))) (node (node (lf 828746454143238280) (lf 1008923973335646294) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 1103486373316771876) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 909808493555613716) (lf 66526426882073) (lf 66526426882073)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 105565196386356) (lf 15369281699) (lf 15369281699)) (node (lf 35738356162593) (lf 6051207670890045292552) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 7231889371298733047830) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385041) (lf 3539301) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 128655746220096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852103) (lf 891813890416492552) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856929839) (lf 972886377069330464) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12147925139) (lf 1053936877918584843) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 134702523547656) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298454544) (lf 7453232280287582666764) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 7969876242132420296752) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 1117021359509012586) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 1103512761730449446) (lf 12416639129) (lf 12416639129)) (node (lf 136354476007576) (lf 8781397857995132813332) (lf 136354476007576) (lf 136354476007576)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199971) (lf 7896071254737473241142) (lf 30239724199971) (lf 30239724199971)) (node (lf 1597507) (lf 7969687068957837836296) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 7674728322658879438870) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 3457393) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 15704342600) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 7674737322161552801800) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 7674728330355460833316) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546408279781031942) (lf 1008908580441292858) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 1103486371706159116) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 7969849200743446724620) (lf 14430134467) (lf 14430134467)) (node (lf 17249018073) (lf 936857586492899398) (lf 17249018073) (lf 17249018073))) (node (node (lf 4228128799) (lf 10201137176) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629418) (lf 134704134553680) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 23354671194) (lf 1071957876316946452) (lf 23354671194) (lf 23354671194)) (lf 3326223))) (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (node (lf 1368229) (lf 8634058111277509328950) (lf 1368229) (lf 1368229)) (node (lf 8338874188302428700867) (lf 7231862342004387381256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040049) (lf 972878684917268506) (lf 2040049) (lf 2040049))) (node (node (lf 3288604689) (lf 3539321) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (node (lf 15906414733) (lf 6272559594774731063308) (lf 15906414733) (lf 15906414733)) (node (lf 141303419363505) (lf 855785095410728998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143619768329) (lf 14630838362) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 134702523662358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 7305586274501646270484) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753999085758) (lf 936856480941473860) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10625756950164884619280) (lf 8412526040109193527340) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12953559227) (lf 1103496271471706186) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738332016672) (lf 7969930269934786052116) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 136350985551916) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575607) (lf 6124985639985762959368) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 6493992586751244533782) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 8486529196882861523002) (lf 58827831861283) (lf 58827831861283)) (node (lf 118211393151171) (lf 7674611221371986198536) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906726117) (lf 972874282441244704) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161191059) (lf 1008889888475185176) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672337) (lf 9150666042126304673878) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893198023) (lf 738667307118886924) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 792726999214194730) (lf 1859763) (lf 1859763))) (node (node (lf 972878684850667656) (lf 1117010364392734806) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802505322647) (lf 1103496268921569316) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 1071938082556870676) (lf 66526426767385) (lf 66526426767385)) (lf 3260675))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 123157382692916) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421881) (lf 828744803935240200) (lf 106115691421881) (lf 106115691421881)) (node (lf 65427854647335) (lf 7305703369191469744150) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385031) (lf 3457383) (lf 385031) (lf 385031)) (node (lf 8633913991695749628042) (lf 8412697187890150195264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120437257) (lf 101164197330952) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143666995246) (lf 972891874627551264) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147925125) (lf 12080021515) (lf 12147925125) (lf 12147925125)) (node (lf 16174817457) (lf 1103492968507588616) (lf 16174817457) (lf 16174817457)) (node (lf 15101206673) (lf 828755799320117260) (lf 15101206673) (lf 15101206673)) (node (lf 2023655) (lf 7969885249331675054128) (lf 2023655) (lf 2023655))) (node (node (lf 10403094669) (lf 6862999526919656341528) (lf 10403094669) (lf 10403094669)) (node (lf 106115288703129) (lf 134702523875376) (lf 106115288703129) (lf 106115288703129)) (node (lf 6107586635) (lf 7305676346494193844244) (lf 6107586635) (lf 6107586635)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 981884780365283382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033746499) (lf 101164196823048) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 7674737329858134196246) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 1026940568519524424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772377291) (lf 7969903241739952013320) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 7969885242734605287460) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118208171548823) (lf 12885426183) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 1103500665357533196) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 7969885229540465754124) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105589) (lf 972888582535184458) (lf 2105589) (lf 2105589))) (node (node (lf 6375596059) (lf 119856968712216) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559979) (lf 1103489673596534846) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 7453367392674450538516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277077))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515687) (lf 8855491097756464660534) (lf 1515687) (lf 1515687)) (node (lf 1459205866317692932) (lf 6272640657369000624136) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1630363545429098570) (lf 7969903251635556663322) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 128657893703776) (lf 7449600047) (lf 7449600047)) (node (lf 129755929673868) (lf 7231790286609372577804) (lf 129755929673868) (lf 129755929673868)) (node (lf 16174948529) (lf 936849888703545382) (lf 16174948529) (lf 16174948529))) (node (node (lf 48930482233365) (lf 15436144742) (lf 48930482233365) (lf 48930482233365)) (node (lf 30239992635415) (lf 1103500666028621846) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 675621314274443284) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105593) (lf 7969930297422576746566) (lf 2105593) (lf 2105593))) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 5682227753418909384712) (lf 12953559221) (lf 12953559221)) (node (lf 17181712600) (lf 828747003898052630) (lf 17181712600) (lf 17181712600)) (lf 3211553))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 8043645201829859950636) (lf 2886000675) (lf 2886000675)) (node (lf 1548461) (lf 6493884492663606050824) (lf 1548461) (lf 1548461)) (node (lf 7181475939) (lf 738672804677025814) (lf 7181475939) (lf 7181475939))) (node (node (lf 10268778629) (lf 3244369) (lf 10268778629) (lf 10268778629)) (node (lf 12416491657) (lf 119859250413626) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 7305658325498614562824) (lf 1630279) (lf 1630279)) (node (lf 131407546245347) (lf 972867685371379744) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 936845489248239752) (lf 123154362793995) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 666609716973174796) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 882796792738512934) (lf 811059) (lf 811059))) (node (node (lf 119307280507029) (lf 16107044871) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437512780695877238806) (lf 134703328296992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108003719927611542) (lf 738671705165398036) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249018081))) (node (node (node (lf 1138823) (lf 3522861) (lf 1138823) (lf 1138823)) (node (lf 55528357404677) (lf 9150593961442522431532) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819325111) (lf 7453151213295266594824) (lf 12819325111) (lf 12819325111)) (node (lf 195719848542276) (lf 738672808569372694) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1206988890263601156) (lf 3342687) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 102815948431523) (lf 9150666026733141884986) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177349128326) (lf 7305703361494888349704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 12348801056) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 11543830572) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1103463281693196296) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 936825693675978764) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007221) (lf 7453376411968333201450) (lf 2007221) (lf 2007221))) (node (node (lf 10404224882845061103626) (lf 1117015860944044039) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288719541) (lf 134702523793446) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762043033) (lf 6272640663966070390804) (lf 136903762043033) (lf 136903762043033)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3440955) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 136351522422836) (lf 15369281669) (lf 15369281669)) (node (lf 141300197695665) (lf 7969669054559328321544) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007367) (lf 909828289865531414) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187979) (lf 3260783) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 8855491103254022799424) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101460473106039095304) (lf 7674701293364533772296) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175194347) (lf 7305676355290286866468) (lf 16175194347) (lf 16175194347))) (node (node (lf 30238650343447) (lf 12214919222) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 1103463281961631756) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 792710506539778060) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 972881985465417790) (lf 16577650871) (lf 16577650871))) (node (node (lf 12617728148) (lf 8264961083723387158552) (lf 12617728148) (lf 12617728148)) (node (lf 12953526425) (lf 1103500667773452336) (lf 12953526425) (lf 12953526425)) (node (lf 120410684874907) (lf 7674638249566820237332) (lf 120410684874907) (lf 120410684874907)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 126456051843126) (lf 15503515811) (lf 15503515811)) (node (lf 14161584323) (lf 936823494652723208) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 7969930271034297679894) (lf 1892581) (lf 1892581))) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 128657222615126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513099) (lf 972852292611670024) (lf 15906513099) (lf 15906513099)) (node (lf 1657386792661942320) (lf 972867685774458916) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7896026202252887867526) (lf 1116998269764829248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 169328347856916) (lf 1103478675661520916) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 675621310113693716) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941693) (lf 7453376422963449479230) (lf 1941693) (lf 1941693))) (node (node (lf 12819095707) (lf 131951596797976) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 134703328510020) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018385) (lf 7674737328758622568468) (lf 53332690018385) (lf 53332690018385)) (lf 3277079)))) (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 117659287601196) (lf 11476983971) (lf 11476983971)) (node (lf 35738356211743) (lf 7453115184498247565320) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459523) (lf 855766396733489174) (lf 7181459523) (lf 7181459523))) (node (node (lf 221195) (lf 3342675) (lf 221195) (lf 221195)) (node (lf 1515697) (lf 128655343566906) (lf 1515697) (lf 1515697)) (node (lf 56630151028807) (lf 747672311242735624) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 891803990382395424) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5570207763) (lf 136348502523915) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 6124994649384040972300) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 8781541983078813581350) (lf 2007267) (lf 2007267))) (node (node (lf 119307280490633) (lf 16644104312) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091751) (lf 1103473179177041956) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 101165002129428) (lf 53332287348761) (lf 53332287348761)) (lf 17248821441))) (node (node (node (lf 1204363) (lf 3260721) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 100067638165556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 8781316786604770230280) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 7674593214670058078230) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155205) (lf 3391845) (lf 1155205) (lf 1155205)) (node (lf 129204361715875) (lf 123158187999296) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535120453701) (lf 792708307516522504) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 936856480001851424) (lf 1957999) (lf 1957999))) (node (node (lf 1243006692703223812) (lf 1008900883591462956) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 132504104607919) (lf 1103473177297993736) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843385361) (lf 7969732107153134878732) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 891813893100847152) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550660251) (lf 1117018060974129252) (lf 12550660251) (lf 12550660251)) (node (lf 12953526455) (lf 1103496269055787046) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454570648) (lf 7305658332095684329492) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 102266795671606) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151792) (lf 7231817306008113594376) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911015) (lf 7969849206241004863510) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695889) (lf 3375473) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 15033172040) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175328513094792527882) (lf 7969876220142187741192) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 891813892295540772) (lf 16175194319) (lf 16175194319))) (node (node (lf 84022336846697872777953286) (lf 1026920777309929483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 1103473177566429196) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 101164465766412) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161176) (lf 107764488323140) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302559) (lf 9150422813661565763608) (lf 1302559) (lf 1302559)) (node (lf 9150449853405433594008) (lf 134703329247300) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 120410617757850) (lf 909828289731313684) (lf 120410617757850) (lf 120410617757850)) (lf 3244303))) (node (node (node (lf 581639) (lf 3293511) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 8265105215404137693238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235342531) (lf 6272631650169745866760) (lf 15235342531) (lf 15235342531)) (node (lf 16712081637) (lf 7969732114849716273178) (lf 16712081637) (lf 16712081637))) (node (node (lf 2214731785) (lf 3449251) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (node (lf 15906513093) (lf 666609712812425228) (lf 15906513093) (lf 15906513093)) (node (lf 16175194321) (lf 828759099599880230) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143619768341) (lf 123154362794056) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 1103490770289606676) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 6493929535256949604372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248936127) (lf 7674737355146901635140) (lf 17248936127) (lf 17248936127))) (node (node (lf 53330676293663) (lf 8412697165899917639704) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221082) (lf 1103500669249847366) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510288929) (lf 7674755343157132083220) (lf 6510288929) (lf 6510288929)) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3326247) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 126455380754476) (lf 15235113123) (lf 15235113123)) (node (lf 106115691405495) (lf 8781280757807751200776) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 972859988789952534) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 3227993) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8412724206189379584058) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 7231889363602151653384) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071986469458493610) (lf 882802288551657504) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10134659219) (lf 10201653272) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 8634085150467459645526) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448523) (lf 7969669056758351577100) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 8781623047872106397734) (lf 2023635) (lf 2023635))) (node (node (lf 972861642219094152) (lf 1035945571099918422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669463) (lf 1103489671851704356) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 936830091722489876) (lf 66526963769417) (lf 66526963769417)) (lf 3219847))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 12080185396) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926223028272) (lf 6124994647185017716744) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 7674611229068567592982) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 131954281152576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 909828288926007304) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 108857959956512) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268876933) (lf 1116987274648551468) (lf 10268876933) (lf 10268876933)) (node (lf 106114751766673) (lf 1103486371437723656) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206735) (lf 7674593209172499939340) (lf 15101206735) (lf 15101206735)) (node (lf 2040055) (lf 882802290296651824) (lf 2040055) (lf 2040055))) (node (node (lf 14698373275) (lf 1117024658043895920) (lf 14698373275) (lf 14698373275)) (node (lf 16711622839) (lf 1103478677137915946) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 6494019607249497178132) (lf 1794139) (lf 1794139)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 8043645207327418089526) (lf 56628540137507) (lf 56628540137507)) (node (lf 4765294659) (lf 738665108095631368) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 7969876227838769135638) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 16107044936) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772278987) (lf 7969885227341442498568) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 882795693226885156) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 1026922976333217803) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 1103489670241091596) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 882782499087351820) (lf 14430134419) (lf 14430134419)) (node (lf 141303956054201) (lf 972886383511928902) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375612447) (lf 981868287690866712) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629402) (lf 134704671424600) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 7305766418486741418004) (lf 53332690034775) (lf 53332690034775)) (lf 3178773))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 8855446061760190873654) (lf 12416589991) (lf 12416589991)) (node (lf 1613893) (lf 7305649318299359805448) (lf 1613893) (lf 1613893)) (node (lf 136355549855972) (lf 1071957876719599642) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (node (lf 129756332376260) (lf 6493920523659648335884) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507191877809) (lf 882806693175001126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48930482233367) (lf 15033491552) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002857884217955877012) (lf 1103489670912180246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 7453160227091591118868) (lf 119311441649815) (lf 119311441649815)) (node (lf 17181884606) (lf 972885277960503364) (lf 17181884606) (lf 17181884606))) (node (node (lf 10625756967207516225552) (lf 100067101294636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12685107381) (lf 1103500669920936016) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441489) (lf 936830092662407188) (lf 141302345441489) (lf 141302345441489)) (lf 3293467)))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 55528357404707) (lf 8634040091381441675308) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575599) (lf 6493920521460625080328) (lf 12953575599) (lf 12953575599)) (node (lf 15772442819) (lf 7231862349700968775702) (lf 15772442819) (lf 15772442819))) (node (node (lf 9887652990688889487364) (lf 3162463) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 8634103149472806371386) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007486173379) (lf 765686709752250376) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941739) (lf 107764488110112) (lf 1941739) (lf 1941739))) (node (node (lf 10403111059) (lf 1035911486239457304) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8855491120846208843872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 747674506507845644) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 882806693443436586) (lf 1728691) (lf 1728691))) (node (node (lf 972878684850651272) (lf 1035947770123173978) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 1103500666968145956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438467608) (lf 6125057704176870785044) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3285391))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 125356405981236) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421873) (lf 7231799291609604079624) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219142) (lf 7674638250666331865110) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 8634058116775067467840) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 1071957875511640072) (lf 48933166948361) (lf 48933166948361)) (node (lf 110620845065368920025317422) (lf 114355518177312) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810731505810817156) (lf 12080734260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132504104607889) (lf 1103496267042521096) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948497) (lf 7969759128750899150860) (lf 16174948497) (lf 16174948497)) (node (lf 2023639) (lf 7969903263730184568880) (lf 2023639) (lf 2023639))) (node (node (lf 12684845205) (lf 98966247473176) (lf 12684845205) (lf 12684845205)) (node (lf 136902151184565) (lf 1103486374122078256) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107586587) (lf 7674611227969055965204) (lf 6107586587) (lf 6107586587)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 117659958689846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5570617411) (lf 855758700152094728) (lf 5570617411) (lf 5570617411)) (node (lf 131407143297191) (lf 7969885235038023893014) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410416439491) (lf 909801897828368392) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974385) (lf 891802892481642532) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 12886007872) (lf 118209782161559) (lf 118209782161559)) (node (lf 6863008549520194945170) (lf 134699570413580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 7969903243938975268876) (lf 1761367) (lf 1761367)) (node (lf 2105581) (lf 972891881070067792) (lf 2105581) (lf 2105581))) (node (node (lf 4228112407) (lf 123155503644696) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559963) (lf 1103490773108179006) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913153249393756520478) (lf 7674728321559367811092) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3326229))) (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368201) (lf 9150666024534118629430) (lf 1368201) (lf 1368201)) (node (lf 1459221259681832964) (lf 6494001586253917896712) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1630363545429098538) (lf 747687700647411744) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940557) (lf 83571943604235) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (node (lf 129756332327052) (lf 7305577262904345001996) (lf 129756332327052) (lf 129756332327052)) (node (lf 9445818464107209818288) (lf 972878685722574886) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48930482233353) (lf 15435874315) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 134701180551200) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 8781325800401094754324) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105585) (lf 936857580453101638) (lf 2105585) (lf 2105585))) (node (node (lf 2617548835) (lf 8412553061706957799468) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 630578716770140168) (lf 12953559213) (lf 12953559213)) (node (lf 17181712592) (lf 7231817313704694988822) (lf 17181712592) (lf 17181712592)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p35892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11443b08448a19f077c3f4488190aa22023f7c8f70fdd426617680eb20260b0c84c5077811a03ac1638049013d205600d907710294336085816f029d432e2318484a0cf419c1514f9f81323e7a7d7c0591f5d0976036825c811701c404547d180e2432a062c7d10189432e2d2808aa19304340d3480d81d22032863c06d06fe40ea862c1050a32038a861c28f08991f7646487dca183219c3d948d991b2218442f843aa17f1fc443450a7876a0e7a81ec075214d06ae04781aa8f9b1174062903d0f99428622e90a0a07740ec06250bd85e6404a85dc17f03e942e608290b690f323e443c50b781320bfc07147cb80d203143e588f70f66020c003901686730ce4071503d91f221e426647e18fc223dc815486b818a40f40a847cf818a1f2c3e788f711ce1ecc43580810012124a859c0c50f961f3c47b88e70f6621ac859849289c7026c27150b5897a14c2859c009010542c61bf87e8a15f03f427f50ad8bca1782855c069096e1252854c7a7013d429e32984aa8fab1f5406250a5818a1f2c47b87b30105428e034817502a1428633d84d2a13f1edc443509d8f96031284dc4b70a61405e80b825c90a3214406248dd91f623743855099813e1f1e3e38814a12701a4849441187a6104284bc7b710594256077808580d20212849c04300fd424601f809ea11f05d407782ed0fd1411e0349030a04f10d419147e980d21fa4452881504b6005400390268fd301a43dd87e9208d40ee81d8260a11b175c0fa48518fa223244284797803603143cb8794903f229440f508b822e41a2438c85510e11e9e3d380c4a1131f34062479f87a603143cf81a6a10f41e421d5085a0c207ca841c7b70f850a7e1e9829ea103024414f484591f6211283fc7e50ffd41f644588550f9141ee40f87c7914a1f1a83cc8ed10b51e8e3d1888aa0ef22943d048ed91de23b23e9c7d3018941d61a383669ff30a3c1cf4843886e3fe4421427184e20e7a839cfff06c941c61a38364a0df0d1c836c3d7108623f4474874ca0d7146c071506980e607a41c88162a0cf03143cb881a903323dc40c5065818a40ec809506391ce2042830c7ff0f6f239c3db505580da415282fc17503e5417603580c5207a055282dc8fd1085028e04682c7014541661b290579ffe1d3282ac04100fd4016802874c8f8323e43e05011a0220c82829c629203b1c2c80e88aca0970244036820720960a84407905191f2206a81dd03b102140de036904a901b074406280a10f4f1f2c47b87be8f4703143d387d48f27203440a87930f461ecc4379036a09f1f3c0625037a06e020a826c8e710d5412e103825ca09311742b3849aa08f01fc002814ea08b027c18f90438f8220ae47c882aa083026c28b80e2a07f40f40625039a07203123f2c8e70fc940f63f2903b91ce1f3a81cc7d11f8e053a418c7a3106140de0048494a06b23dc3f0479b80d61e6a819c06b008603bc0ba903180fe403e062900f0f651fd646487f49f9f3f3c18f5023a0462032817c8f710191fc647c87f090cf23dc433479f8fe21e5e47c87cc801b06a43f887f50f2e1e7c3e6887d018a0034266502d8fea232443e502b8ff607d2814c80d11ee1fea3cdc111018a1f2c3e687cf0f261e5c3cd87fb0fe21f940fa81a90bae05423f3c7e71192204a813c14f00fe40963f0902391ee1eca810c7fd203f23e43ec501d91fa236a80ac0992029406e04a8097039140663d18814918323ec4605017902a03143d187d2a02b0c2415c41bb812e06ea809c20704b506ee08f81baa0230314414900f91ee1f2a46ac28508a51eae3d588d49fe7025c0dd48418efe1b343ba47af8f5e2102109cff31085084610882130e4140360af83a2a01702ac27f50098e561d2a7f5cfeb1085401e3a7900586ce3ffe475883591f620d2448c7271ffd1ea647687a910b610da3d8c8910f6223a43a75003880a1da2800c731092215aa7ffc34d06e93ff639d87230f120ecc3ad4ffb841600ea7fcc7b110ad0f161fd813907893fde21c83851feb215c41ec8fd10790f16391834f078a0dd27f9c8fd10653fc61a283669fdf162c2488f809fdb052c1c24a238ba6288a46fc8df0e151fb639b87748f5b1eb43f64feb91fa23a27f4c8fd112120de1f783f106b60ada19fc8ef106d0cbe19f832f01c53f9e01a80370c453f9610b830b056d3f8e05581c89fc31c3c7d04fdf86120ad27eec307056d3f6e2a78fd988fa006c43188f70f213f5e34f84dd09ed3f561f783f30132082418482b685a7082416982b49fa7026c28e846b09c53f4639383bb07fa0dca7e7c80d11ee20a27e6c3f907e53f2e3c183ff0ed13f264368fc791921f9a7e2c4a71f87191c32887209f830fdc1a78372841b035406d803a8417082c10687208b031d0c2c080770a3a129a7dfc0770a3a12927dec11d0ab93eee38a871b0b053ee62818532913f23dc44f4fb78e461cdc3ad45858b0a1c5c2c04fb58a323ece03b8463094d3ec628c85429f5f01c4081808a9f5b14642524fab849e08ec01d4fa98e5e166c3a74fa78d5a1c447d2c4070ed13e8e3888fa188021da27cfc30b05713e7610782b49f371d343148f9991d622be47d88ae9f2f047409381c69f2b1cb42ca874e9f272bfc2c68ae89f231cbc3a74f8f8e9e1c141b24f8d86361baa7c5c34908160f527c4c20f060e09ba7c3c31b0591) (ReplayFast.packedGroup 6 0x46b683c8438a3570c6c16551a98dba146c2ff51a7861e1b728d2c24506e5468e07191a18a7a17fa8cfc2ab0d29467615583eca3370d1c1ed51998616465e10482b6a32b024c0489190a32723b446151918c0e1a0a8c7c73f0ef521be036886f209a40648c6d04f002209728c5c0930a1e21da8c4c463094910561e98414a30f1f044344d4381e6039c0788d42a30b12548c1d0c101053f26035856711c63f240aa51818c321a4a8bfc045096612548bed0c1010145ee8bd8f3d097e3cca8bdc4b309723cd28bcd17918ca039c692517981de03a46075177860a1bdc28d86dca2eb1ab427e5127813e449c0fa5173886a07548425171876a05aa8b7c1df06fe053a8b6c5530b9145ae076804b013d448e34e9122902b205412e51658aee059c8b28faca2d302c40e450138086020a32dc6212025195632a865b0e41459e1818340a2cb0e341cb916388de11b4390516181220bd43cf515f880a0dca833c09105ea0f4c833515da0460972385c70b07a9456e28c84a6a2b31b3c3b9515783fe424c811825aa2ab0d341b951538a0e21da8a8c5771f59453e03981e901c511162228768a29b1cfc8a5c7810eed452601f84bd228f41bc04046f5860a0d0435286f50ed1451634f8698a287110421851418d361b1c34b513f807e446a89ec0e7007e01fa89dc5b7035944e635291378efe1da289ac7590b6944ce3528768a147080415090a3045944c622b84928d931b24071505583d201cc82a512f8c66129a896c165006e1292895c1f522530284893c7c10ff944962338484873b0e741cd8720a247184c34c51218fb61f0a88fc62f219544763f781a8a23741bc03f5119868e0f5288bc37b086144561b2883510b210da889c1511f8e1e72888c6fb0df21da2887c7b9221b20040fa510b8eb216c2884c5e90ac641fe0fa907f02a1441e2b381548e17212c3855105806a0942881c135046600ea815c877205543ae8758430a20304bc87fc7dd0f3943f634c86130c42094287dc207205e206412d82a306f643e61e88430a1ef082c12850f58f6e020a879c5211f6543c63938723079d43be4478832a1db10c439f90eb861e1dca874c4570929439e0f490e5822e058a170c52101c50b76170876705b9438e34f8768a1c300d4090837504a1227631784849127224c44e50df87a210cc21850dd8f6e01fa86dc1d100824212866c6a105c54316812807e88cf11a42338720a16b077443b4fb78efa3eda855c78121531cfc3b950a390122072850c2ed213b03ac02482c7206542663e080a2a1230dc4847c061027d41be3da904b8f820282824c577095541163e0809ea077418c12d479b83ba1e6a006c093001940ce0469044a04f023484c5017811a42a27edc06d202d3f16036903a91fb1cbc83748fb8a9a3f6a47cc0771f891e4e037879291ef074c81945818b02160a14fc091053d23be07990b491cf0bbc81348e581264282471c50d209123860e990cc91bf01dc86248db83a6428a46bc1d3211d233628290aa9197023484848c585e6412a041c069010501fe034807e810301a404041a7811e069a12dc06d04b5029e04680a68543024415041a9811e06a20d6c08f0359125e0378496892b01bc24a409f811a027a267c093099d124e0378492893701bc24d449980de126212fc06d04bd098e036826284c301b4130415580d605520a8c06b02a1054e0358152829f01ac0a744cd81261332268c09309a1028604680a0814b023405242a381220a8a269c09309a522ee47788de916323bc45d483f91de20fa455c8ef1161208647d88208f33239c3cc489791ce225a404c8e710111f6e47387da90ef23dc84e479191ee1e42430c8f710ed217e430885e90972184425483b90c220ea413c861104d22a645588a8912722ac4494875915621d245fc8d7118922f646b88bc90e7235c43948b391ae22ca447c8fd111d22de47e88be90ab23f445b455190aa1542464c8551199229e42a88a69133215444c488b90aa222a432c85510c9229645288ca911b232444647a591921e92451c8c91145200646488008f2b23e43ca480791f2201a385c8e50e152276471870a91372384385488f91b61c2a2eac89b0ba9223644e85d48aa3223c2a847a5911a154200dc7a500351e863d0801a8f3b1e7400d47998f32006a3cac79500351e463c8801aa10b03bc0349084a1b301a40e880f102f6010484250bd80da42f2864c1d1219140f628c903c9fcb02647f24fdd81323f727efc0991fbd0b4e04c82d29f5b01dc7d64fb182063ec21bbc72706ed09be03a826e857b026415e42b581320ad215bc099056d0ae604c82b89f3b02647ce42bb81320aea253c077094d058e039816282d301cc0b4416b80e605aa0b3c07302cd059603981648c631c9431843758e4e0dd21bcc72706f10dce39383728eb71c8c3ad44a980ee12a2255c0770955129603b84a4a11706148454fc18e4e3f027dfc46b1f7d3e2603a8f88a1af13cc3b450d58f021da282ac30f20d51f6607a810d02f6010482a87b511f21f6409750d38d521da2868c117027d4216842807ea193023c86450138c3e00ea412c8d71049214e078905490a3100c35682de90570bbc07a8435063d206e415881a8bb317644288414895b01dc256484f8d8e20463bf877888a32294429441185f201b40ed841120262044473884e8893)) (q (ReplayFast.packedGroup 6 0x247c24788f6a6534ca448b4e879c4a31ec0ba8e8692df01d40398071191a38c40ba8e9292db4cac4b789950b3225b24b7c58f0b2625ba995c91d122a162c48c532992ee16644b4466981b603243348542a64f0f2498353258d3e1b727bfc07300ee161406d80c90a863e147348f7f097215944b6532180e64c84992817902fe3832992d32100e64c8e72581751d494c8698d807300e24c7e65d817718794c766c7931d184201cc038816f18794c760398d8f263701c462e531980520074202813e9b1f363c0ba817b1ae1363e6c781711c194c5e13187e702a948ae91581a8a54f036c06492a6a62b44442a1531382e205d46cd51f1880e47c2988c3fb036e071a987c759260d256e4b7891503e2256a986c17502f635e2985c07500e6109c1aa83a4a61301dc03980711c8a32d40ba8ea0a3af475c1b95307805a007433a8673090a036c064854300ee01c47aa8cb91e9612cc4b4530580e601c47248cb902ea3a8a800c6730909224e398889320014aa606d80c9255100263dc886d096e124c0048080a60740940a9530185da21ba97fc2ed1fb51e4e3c9825c9fef07640ed8ff69feb3fd421c52fd8e361c7c10c52fb824a046c0e352f987f20fba97bc1e525eb15dc0c58164a5e707fc978c2fb04b943d629890f5110d4bbe02980fb0115083610684a6a5db148425351598efe4562975c10d03514ba63a08774a5cf0bc4075904e90ff133c35f88a510fd48c61e982c325ce069c002801524614b9e3fb87f5103e1f1414f8007013d4b961fd8768993b17140d64c538122023c64e83e918a548c61759230a5c707640888154a5c301ac0f087d2a5bf11cc39052dd85e6098a96dc1df02a94b6626a916ca5af18ec049867b040e3f6c12e88c5102e0c7446486bea5a307c48d1d1ad0ea12c6621791a29337101c0e481cd02323fca4c6c99b21564534395872f061e1e04535898d13124b44586499b8f021cac396872f0e5229cc4cc899b16321ddc3b9842d25a310bc96852d58e0a1c042e585c90342132c1eb92870cf94b4e1d7844ca3e70fd48f952d18db2468a967c78b0a761802966c8eb115e189a965c3f50ed11b3636692c98e7a1dca963c7470e414b16303862687570eac8fe528b8e82107494552c38aa617248ee8586a5831d9c3af844ea3c3184c89191e10d254afe26e84fca57b1d1c2bf52bb8d62182c33e42e3880e1ab405882e2a5733d4465f84b31eb54ade6408ef709663be295ac8ab11a54ace30392b18c5247668ec88b4a55f0cfc1b252ad812a0264355824b05c945768ae808290831cf442052ab88121dd2954c6ef0a854a9606a80c701360254019801f254a121427c84fd254f1be42a152a581aa031c04d80950d5219bc93f52718b4649c294fc09b0132448c04a8033003e1a7c94f52a38d5e1de2950c8eb106a41d294fc48509f94a763978f9aa53722cc41c529991d61d3294bc095012e072a94ac40120354a4e28792918d8622943e9528f8136025c2e6528d853219fa7f6c7351fd94a2e3c18776a5131914390528188064a02942c3ff012a02649425287917e2122942c33105c54a0e3038628a50308f417247af8e5e0e143a787af11e9470e39391c2a4ff150c27d527d8136025c2a985cea4f703440698095012e10c493cc401039149de200844ca4eb1d9c0e452738e4e400a938c7390eb549be36386fea4db1ce42d387890eb549ae10a82170e4149a604882eb0fa5499e03681ff0f214996287845d0c76126a931c63b09314986088886aa4bf4794271525d8126143443b525b85f2078c827525981d603d45ff422b83fe08aa92bc13b06f149562f385e0a4a719e415b52519e9a12f47af524f8a4212aa02bc057011549367cc874ca47701cc91d524b8aa646e2924d22101c6025c1f95247a32619fa922c6e524871eac4785241a35a3e4291fc6a90ced45f68be8492a47b220400d523b80ee161291cc505096e460c24c523785da0bc46da52358b8a1332918c2c3246148ce26084bd1cad48c604f907b210148be33d84cea45b118c27c522b8fea1f14050522983b204440d3520581da1b840249204a44f43140a852259de63c5c078850f10d5488e027812ea443026418480e2a43f1a7c34a521d82160444676521b824a3fca90cc7950f69485e03f87b50f82232a90ac04100fd21ae035886aa427019401d52118f021dca907c61b241b1d14390520b815a0b8a904c45908ae3ce240dc2eb063e206c840520785d6080416082a0a40b0b1c901c09f2087410c19052018dc20c8a8ffc1e5023e05aa8eec51d23b940fe0e9903f02a547f61a6840506e947ee0f383e9061210c28fcc3e91fbd47de39d83ad0eb547d619f885aa3e7105c1aa83eca3e302c40e651ef8c0a18a2829c60520a547b62d485fca3d704e41ba51e9847a0dca8f3c7890ed147962a985caa3c71c8c3c29132a3c30c2c16951df8d361da28eec46b094d476e3c28768a3b320ec1b251d78e3a18c28eac4dd22d9474e1a783f2a3a3023404891aaa39f0d3c1bb51cd877a0de28e5c0b1036e072a8e4c15f238f1d1c2c351c58f161da28e1c3fd0ed147061fe8374a37f13742e751bd8c261a4a8ddc4dd0b9146e60db85caa36f185c30a803a8d031c5c2e4433981260244340432986520ce28dac3f90ed146ce29d85fea3631b4436780e30a8217fa8d7c6d101c5) (q (ReplayFast.packedGroup 6 0x26bc21882ab1e51365e03b80751e1a3df437e8f3d01e201cc72f8bef01b2035c3a888f111e621cc45484c30bea01140ba81d311ae42c41bd9111210a3da421983fb08613656293891f01b6032403b934d1efa19ac2a14d8b923e4d0a5b6c78d2595244e6968527123e036c064807716da379c2a192a91bda4d3448980771bce1bf46e180f1131e010c03a80771b5e0bec0398d751bce019c3a888f3115217d40ba81d321261ecc3da918b0f8237940508d8589d233fa489c07712252db6696852716d935fe1448da49adb0a3c6e34b6d897212cc499887f1bea377c03a8db300e635e448f802d003a00ac2da85ab090a22740b6855f1b2e18946d280ef03a6010c84981ff0f661ed481a8807051e054c46d822d1b8e0dfc08882bf058237646c291f91b7d24ce016801d0e4a12145b6487f81b603242a192a9254e24cc43f88cb87f6444243fc0751b5a378c31d82fb0a261b7c06c802b1196377422e887f0cf219ec15e8dba919701d46d686fd1b8203c46f182fb01b200ac274911119fa101c15a8dbb058640dc3e388ca92671bf436f84e509e244441fd8933080e35b2499c0751b5233cc20380751b6a36c406c802b056a1a5c6d382c30cf624ca6b6c07300ce35b46bf8dc91b3a37cc68480f105da05d40e980930a1635de01f90309adb01cc03880670a2635b48bc8d951aee3714680817503a6023401f8db89adb18ec17d851301b201cc033802b0126117443f86790cf60adc6b68cf51b6e362c01f80e702ea074c6dcc07f0f6e4b9a696c52701b60364064807700ea00ac6968dd11b9a2da46d5854309661b7c6e584e52552373c8888dd50a16117417d863b10fe19e433d8db9057a0fe415b5215923e4d32696c91f00e634b40b685990b6a4c8a7b8ce4302ea3a7a696c527123e036c064807700ea01cc03880671a5a067449188ff0b2e3d5c7258eff1ebe3a9425981d30a8603bc7a686df0dde13947b28f5d05f618ec9494d2d9a5a3d8648f85aa9ea301dc03a807300ce12cc0228ef91c8a3a8417d80ef03a601fc3d987b523161f047a984e90142352a6ebcf551b0712cc7a54d2d8a4e360c7b084b301b603242a192a71a5a375a44ec02d003a22726ebc0db0192150c259855f005a007499e80db0192150c03a807300ce3bdc7218e9f25521bf407781d31ea23cb403f851305f618ec3db904f1b7b4c04009849a9a5b00fc0218d2d179e352437d81c30ed134b6016801d090a13c43178d2c9b07157c03b80731eaa391475080ef1b0639cc08888db1f8e1ee403f803f008a352c2788f489b0706fc06d80c90a8601dc5e891108a4f01dc99f85271eb1248679082c31e5d244e1448da28a4f149c48f8913124216ac9a949219226149c9a484c1267e247c03b80730b66397c6f48171122d244e9a484c1267e01dc48981910be23ad2489c12b0a4e4d24260933f0a56247c03b85b317de4cc44918921264224643bf872d0ea21da447588e906de20d47f4891306ce1c242b54527a692130448f85271b064d0c9984d838a4e05b49a484c1267e247c03b80731b0605c42da8e5e9b074cfc9a48527098205b448f80770b6a37a2296c07700e6384c0b88d928a4f157c9a484bd267e149c296807700e600b400e8f711b0612146de4d839b06157c25e807700e636f699b8e530082042c6de8eaa9b07157c03b807500e6360c7168e8f1b5e01040858dbda18a236a6c1c62f00ee01cc73086250abe01dc9aa8d83057e36f403b87b30f6a40d44038151000a0054085822d1b45360e03b8d830f6636f684992151b45360e03b8067005640d40a88153001e042c088837f10ee360c6eb82f323f236f29aac07703a63ada9a9c07300e2065a9a8c4dd0d253dc69a484bd09824cfc293852d1ee2245a9a7c37f05f240fa7b8c55f00ee00b400e81911ee23ad4242807300ee397c0e980751e1a00ac312862f1dba010c84981ff0f661ed481a880711b6054c116800f02220dfc15f88f71cf63da417991f91e514d362cb898ea697157c2d5534980ee4cfc03885f118c54d1e35680b109fd4cfe295933f13114d160ff92fea68706442da533f895e12dc038933f19a14d0622e84cca4c30764930533f805a007499ec67109094ce603a8071191a019c674930f05f64a424d7c937128608944d752a18c0a189a890d2a10ea140061bf9038996f0284890812e92b701c40468093181213ac65b491f923e256c3ac896900ee01c4016801d267232d48009332a67301c4016801d096e12bc99c533ba66632d28c2c019000e461299cd00119654c863529320a66f01dc99b84b7097a376a99bc07700e230942578c22a63b01cc038931ca66b19d44cc4143828e050c3cb5333896e12f47a4532da30e0282316c02d003a18b424253298d561da24add32d2652247c4ad807700e200b400e86750ce64c849988cd7095e1214667533180ee01cc25b8e5f02ea3ad2990c91d0a5624824add32d265201cc0388029003a245499083c90786256c70b8c6902e204fc6cc532fa1261ecc12c8876a6534ca4996c3cd1f6d44561a29114a2ff115c8bf532b80ee01d403884b50982321a983d0ef06c9247e98383cd123d4c9e8ec91eea61f01dc0388ce90c76335a48fd30f264e4c1c06d80c900ee01d40398071051e0a2433686750a864ca46718e671e263df47718ebd1e8205d44ad82ed11fe) (ReplayFast.packedGroup 6 0x12e476b46698d720dbc91d8deb0cd2265c2b08f10932f01dc03980711db519a691d807700e601c46568cd7188e14440f08567120a01c403a8c8d00e6311c03b8cd700ce4aa4674930f18d2265c07a866906fa2672788c0db0192150c4ca86df0b2e4cd44ce4ee58f1e17f276fc5e918cd3b6e6208c630ac617a44ca46b986de48ec03b807300e20a3c76d8cb5187a32ec0ce86b918b93b6e91d807700e601c476a8f571daf39142b18179033a246276ad23b00e601c425c8e4b0ace067499189189bb301dc6ec8ed5097212dc7af4ed59eae13047aa4ebf97da12f45f04ebda47601cc0388c6919c6311c2f585671329393e31d92f29c73081c7ed4e0380e6070c68b80751c620bb406c80d700ce00ac0df82b51c0638e40e8902724620dec727840108613ade887807e9d4f4a6c3154e658bea2f926d2c2f3206d0dbe6d2836f1bd526de4af831b1311259e4db831b12cd37de078807700ea3b0c69980431be70b1c90b4deb8f0217f26f1cf63051e3d0a6f0c1df216137763c086009bb301dc0388cb5197612d465c4db985da07fc1639017013e123c3e18cbda0c6097264fc07500e20bb41758c7c98030364038802b057e0ad464f8c0105823012657d0571fe1327e16182c718dd26c61628c928beb00b400e872509090dbe6d289b100e217d46dc85f7197a31ac038836f051e32ba1b7c07300e231240e98191168603d41b78dd519a237647d0436f8eb206440388075191e2d0c06c8067005637546688dd90ed20dbc1e7840703860fec1bd8c15056a012c8138c9e9bb301c403a8c8f05da01dc66c80d900ce00ac27386ad0d3e13cc66f82b7182a142c64f804b0586405a6dcc5f51b4a26c40388db919ca32f4257819119a218b43c088a89bab18b44544dd180520074393813e9b934c643b44dbf836e0d541f74dbb832222a26dcc0710bea01dc66c4db78abe16c26a7c741261517d64d885f5096601dc0398f591cc23adc0c88175122d17d66d289b10bea353a6cac0ef00ee01cc25b8e4503a622746ca8ece9b6b03bc0398e551daa074c6ca4db19d5612dc7574d4f80ee00b400e8d4f1b6a3ac46db8db1090936de0c88ea69b6b17dc6da4db18d5222a26a7cdb100ee01cc014801d01de353c7ac8e610322074c09f83711b2a3b7a6a7cdb1096e36dc2fb8d4e9aaf0a3c79b4d4f81b200a400e802b1a9e2f9c7a78191263204fc3b4837109e61ab434f8ed71aae244415b828f058e0b1478e4d4f81de00b400e84850d5213c44548191227e353a6dbc0ef00e63dd473481d3113a36547724db180ee01cc0168029003a05b46d88485027e1c9435490030bee36d40ba8e61096e39a26dacebf096e3ada6d8c0731cb205d47584da7880e24ba6d2c5f512ed367633885429b3723ac41a8ff09b2f01dc03a8f0d26563c2a616cedd09823b6a4d8c0771bd626c425984b71859365688790929b17035c0148ff307f635f627881cc9a5b199c2424c2d80e637dc6be8de11b364c4c07784f1227e341a4dad02511b526c60388c2c88c302340498bf909d6309a22fc07100ea30741768381851e307a1bec63b05f6413c826849b002e118422f905d07020df44bec74b12df223c47446b982ee159448c46378e7a198a2fac0710bca149c2fa891f0d7218dc61585b5183616ac0b68071185217942af887580e601c460c81d301b603242a18075183a01dc61280670dfa4aa460f8c2f246e03d4289863b10ea126c009801710d521d6436904d1f8e413c00781508c6f1ae42f2891f0bea01dc0388637196a4d0c66b46b98bca485231bc91f269a17d431b86b910ea247c2da80710052424463d48758d72247c2fa80710b6a32ea35cc5270bea036c064807500e221d465c8c810a864aa435c8cbe90eb064431b85f500e20a2463d463781b603242fa86370a86247c37e88752686086c03a80710529244e1639016915300a400e9273027d21d606d80c90bea18dc2a192a9123e4d3403a807119d2323435cc63b0cd625f2264c751099218f643a88f28c6f149c48f80710c6e4d34671463780e2149c6c58cb882270bb403390890fa64bfc3ca90190c7a18dc089811504b6223c0a188e90e96248a2fac91f1a5a244c9a185f48c6b023c40645f5922634b429386b9096612e431a875111d623cc4578835115217d42e982891efe3e1495486fd135e25bc5cf836922220dbc49d496f81de01d40398067008626c47828f171c6225bc27282f103a601fc788918b0f6526c64d88e571cd61394289863b1cca4bcc22e84cd10f2203a4d8c1ff05da010c077817511ae01fc1be87b30f6a0d9c8178807045e4a8412e49af80ea01cc7798f351e8a390476684e50a260bec79f809311ed250e17c90b08c6b149c31a8f7e8c7301cc73381751d7918d635c84b90966244c6968527123e00b400e866b136218d499e8f7325523de231ac5130d5e247c48784b9096601d4248863b0c6a18e45d88f131e0a4a9c37d86fd09ca1da47798f1106de0bc44a189af12de248a4d7c0751de603c40398e3100ce05b474981d3207e48941a2811521de0d9a35cc91f269a34b46ca8527123e036c064807700ea3df4786854325521bf47c08f3d05f6365c4d882890ce23b7475a804300ee01d4786890f01e20bec0398e5f01b2035c0ba81d311ae23dc49190b100fe0dec35c83c707823da43d989b521f6)))) (q (q (ReplayFast.packedGroup 6 0x18e475581750a4a3d246ed81910b12130c3ac8873124601f6478875080f70e0403984b306fa3dc435c837d02da12dc25983810cd20df4259838100e601ec6b981751b2101ee31c86b90bee0df403e807b02da12cc1c0836f10fe22a431c84b307020df40ba875900ea3a341b7856703c214442c484e71d5a024c22e828f04ae3a5a43fc51100ea01cc0338e2b1c22075c43f84f31a220a241478e1f1b7238ea43fc07300ea38ac6e880670ed2070c14781bf1a2238ec6ff808d05da203235cc37d02da12cc1c08639226a01cc7b8437d896e12cc1b78511070218e406d80c900ee01d403880670d7207842b3887f1bae3bdc1be854325521bf495c8f2d0c7603c46de8ed486fb01d477b856703c214442c480670a76245c74f85a50b5203bc4cc89051dae26741be875124861ba243fc36f0c720e0425984b70d7201d448b81911b5a21fc2d2828f1dae3702334c6691bbd21fe499887f1bbd1ae60398e431ae6064448b4669896e12cc1c080731caa3d2c014801d0bca04fc1b88eaf02ea36d21c0c6690c721ae41c0446180e601c40eb81e11865117e03a8071191603dc62c444783c236e21c0c36f123619a41c0844708be159c2f2851100e230bc614846109e22fe460d80e9133d30be31c86690eb20dbc48d838108be159c0f085110b1201d41478c2f196213c42758db31b8e37bc049845d04ad32c603a80671a0633cc67b84e51a0233bc04981751da930be288845f03c20a3c2b3807500ce02340738c2f09ca0a2465f8da91b1a3684658817521264cbc9814cbf81ce00fc046807500ce32fc0ba8ed500fe367c84c87b4997f01d40338d891b72361a658c0671b1a37146d0817511c643048494c2f985e371a22fc0731af213c46758d6703ae117c1478d6e88bf01cc0388c1901ce00fc03a8d6b00ce36e41448d68888f0e04038891b0bea11dc1b78073088e159c60c887f1af1111e1c0836f1236144433485f508ee18e42c4807500e6117c3ac887f1af236cc0f084471a0613ac6f7845d051e371c049825785da03c40338ed5209e05b403d904d0226126c00a825720b9111e2fa847710fe30bc6b64445888e1112617c0e7007e01d46d980671b7235fa22fc0710a2201cc6148c1908c2139427881e1184e2fe406d80c90a8601c403a8c1d00ce4aa437e8c2f183e499482692e687030dbc48d85110cd201cc03884b71832159c1c085eb18350e06038846108be01cc60c81e100ce32c43d180f907011e8e3d18532996314bc4cfc07108be01cc60c81e100ce265e3aa87d4923719a431c836f00ee246c4cb8de7133e17ac6c9499f80ee01c461289af0eb201cc6ba81e10a0e03cc03a8daf00ce267c82787d520c6222c65885330dbe19dc319828904ba07fc6d14cb18c5e368c47b8d92989b23dc6d14c2d83fe096a4d7c07500ee36bc176828f1b85267e03b808d012633fc2758de4932f19a431c86b9832237543c086b8932b0a647c5495b80ee01cc38d87150b0d246e334863906de246c2fb895b032237524adc07712b6364a4b9c0d700520fec7f9495b80e201dc61280731aea05d407781e10bca13c467f803f2255246e03b86690c720dbc03984e50d7235d46f281e10a1a01dc35c84f119fe1d640388077184a02340398d7500ea36bc06d80c90a86019c2da85ab02da157c76a86fd1b851ae60c893430eae3752334c0770cd213c435c8d4b00e201dc65a80e7261244fa35cc6b90cd200b400e84e5090a13bc2fa863906de01cc4ad85f712361da42488567037e391c6fe85cd0b8a199c4cf495b81b603246ce491b8bee37542d289728d7319a4272807106de01cc6b88dcf0ace065498e891922da362c48d85c51b0119a6038836f00ea01cc03386690a221ae465c8e491dfa07842b3889d1da24c14751804301de01fc3d98867206a054c46d800f002e4cbc24d46b986de19a40388639096e308462e80f70bd61ae43cdc7810bfd1ae60388c5d00e630f42b381e112b6144431685f50d721da46ea81bf02da313408881510fd61d5645385e08d7301c40398c3d00ea32042c480670eaa16d44d4816d06fa4d3c65f876f196119a61b780771eaa3a842f5807100ee32d49848d951d4118e61b786b90cd218e43cd89951bba3af24cac79b247601c425a85610bf63b7c4ca479b80ee01c491d807319aa335c62085e70ac617ec4ca46399bb248ec03b80730c721e6c2608e5d02f2158c48c83cd133a17ec2cb89948f3701dc6cb80731efa3cf472f850705da0a2461685fb1d6a17ac48388f68c7348ec03a8073097212dc7898e671e8218e476b46698cd20dbc35c89971bd648ec06d80d901ae032403b807500e6150c67492a9135e3cf45f78e5f1e1a3e0407882ed2222078428a8eb502ea235c858837b1ed210f421883dd07be3ca473d80910f3526be954923b19d2036c064854301b201cc01584b31cca444443f89af01e23c4476d807b080e070c1fd82b51d2a380c70b4e95a476159c0ba892d1a520b0c74a4f118a2248ec03a80731c623c5c749856705120bc448288f71d893b6e07884b3247601cc0338ed71c2e395c0eb828909e2389468b80431b713b5e288806703c2159c4828ed4935f12cc74e8289135d3b5607882ed10ee21ac3d9800500fd33a64b68f110b1616441e689a8932f19a403b836f132e3b547ab499780ee0dbc91d807300e2) (ReplayFast.packedGroup 6 0x5443f287ff01ee07d2465c07100ee01cc620807b0226318c0e9810b02de05443f287ff0fc6232c66a80f703ea149e2f585269197036c06485430f8201c403b80731882318c0858075190e2cec09580d900ce00ac8f88951181a13c42748ccb19a6013c22c89671932232c15a49678122081c3ca4951808e244e07480a090eb01c403b8073188205cc2c4812b10e918f69a6897686fb1f6c3f9411386fa1e04089437d822617fc03d807100ee01cc620811318c605bc095863d06fa21d60cb891690e7011c263c0e9196d0df603d807100ee01cc620816f0a4a32d42c48759098e21cc478875112460ed4038807719b21d642fb80731882074c03a8c87167625441bf8cc3051e329c07a887512121da4606804706f921d606c80d7087a10c44b383f9126d18f629d81128c730f342d5411380e201dc65a8113079a01c403b836f2696335a262c2890c610e063a5863d09890dbe2c58591123e26a2089c55f00ee01c44b685ad19ad01ee03b807106de18e403d811312260e0443a890f184921d603980710eb2243c60c8c1b0ace21d40b685b48703036c08980c91226150c03d838106de01dc03a807300e2019c59a8c21196a320461e8cb30a2207842b3845725521bf495c8ca10c76126c43889991812070c888491380f60e0403b8071122632d465984af1971244e1c0807b132e044c4878638915301dc0388c6118ce12bc6314755895e322a334cca5095e32aa089c07b070218e41b7807700e219a4089875518c601c4630807111520a3c62d48a980e226c460d87590bee244c48887690512070c454491185da01c40398c3308c21444033876709e6244427392590c66319443788e2936312bc0388c669333023417680eb0fa91d56089807b2635044e2f2807b070218e41b7807700e2075c0898b35184232d465984af19721d544cc8c09038624224ccc7c901d2012c050475580e201dc65a8073187a159c2888754822719a403d83810c720dbc03b80711226044c6128191263201dc0388ccb1332303402580e903ae26c42fb837d0ed126c62ff875f09fd26660e1879b121317dc86b437d81b201dc038806700561ab434f84e7056e334c64c850d05e6405c16182c5194e0a0463b411380f626643af85ff00e20df4279811317f10df631c819106fa157c885437d870201ec4cc875f0bfe01c41be84f30226302a1bec639032201ec1b7866912121d642d88029003a04fc1b589990ebe17fc28881d70b12036406b80c90056115c29d86ad0d521a7c27984e706fa0adc0e4916d1fe60fb44d7891b08820d0248dc07100ce246c3ea925901d2301a48dc2ed123526be2888871093618cc488499f80e601c461f84af1889266603d863912260dbc48490d4932f01c499b8c28922701c4014801d0e4e2c9c0c8813e822718e43ac80e9011a18e41c0807b0cd20dbc0eb890d0a221624038891318460644144828f18ea32940ff804925fe122c089491386de18e41c0807b0cd20a2425780e9011a075c484890d0ace144406c807100560a3c4898b33195631c42fb81ff0ed22444356869f0c660adc7ed891b85e6324a489c0e9011a14440eb85e500ce0bb44cb49118ebe1d8c2ff9111247d2436039807100ce30fc5fd804b01d20a241478c351b7230ea484c07300e224244868c1892130a242b387610bfe14442f28909051e13a40e18071183e309c07a8093133d2426454828f01b201c40158c71180e101c1fd8927056a26c2454c8a9121124360c893189213101c49348a987f63002334c07b070218e41b7807700ea01cc0388c87190230dc60e8c850a2207840c884af191617dc62c931904af01c403a8b2f01b2019c015876905120a3c356869f09e631b463f82b71806014407a8c9f122501ee31c807700ea01cc03d8257097a19a477c8daf1c5a3c2c5d68191226a17dc747817511521da4144828f09e637dc77848a9832201d403b84070512070c14789111d8634cc1638ef08cd3095c022807b0c720dbc3348909115217942fb890d03ae246c03980771c8a24ce07786f8923703bc2fb85e500ee01cc6dd86f91ae9243603b8d931d422e240c88dc8915301ec31c88a9121a01dc6c9890f832244d2486c07b00ee3a82454c9090cd2095c022807b0c720dbc03b88a926124aa47a88f5a9153075c077807700e6019c4548d7502ea26bc9548ded0a2a01fc3d9925d10ee37940468d84915306449a187571151242612b84bd00f618e403b8f551bce06443ac879b0b6921fe1bf88d68df305d475b466984ae12f403d836f0df221fc334820703fe036403b802b05121ab434f82b71d8d21fe03b80731aea379c27389af1bca364c049850d0512313237cc257008a12f403d838106de036403b807300ce00ac6eb8e4509ce07847a993091d421ab434f80930a1a03bc15b8f2105e640c235cc7b300fd19a631c87590322095c022807b0b120dbc06c807700e600ac144828f0cd21be427386ad0d521a7c27982b70cee0df431986b91c7a3a6478c8f3903c203bc179850d1fb51ae603b807301e20bb412e880f205e40643e087b300fe1ae471080a31a251ae697081750a1a3aca334c75f098717fc2da437d921e24243a888eb0d3e23048ca890c84af01ec1c0863906de01dc7a48ddb04ae1e6c03b8f6f032201cc7298db10bd605d448e4257870201ec03b80731ca6)) (q (ReplayFast.packedGroup 6 0x1d540f94c1b80e2080c0898c1b0a0a14446724c1b80e2080c60681130cd223fc5f988a9086a10cc10282ed01ea074c0b6807b183612bc2938cc103ea074c085807100ce1ffc3aa87e50122023c4708c97189e30761bd91fa983722a421a820505da03d43ac81d302da042c0388067198e306c3aa81f50bca1ef260dc43301b2035c0388c5318030ed421847bd82164d2c43547558ffe1fec3f28877091b12340a8420580ea01c43aa8c8484072fcc0b6811300f612cc60d8203040a13c43de828f1d2d1ef603a84f11d1a042c42987b3206a26c47584205840601ec0208bf302da01d41028d1f0512039c73f828f1be63a22102cbf3051e080c60d8bf3022601ec10287bd01ce03c469047bd89ca05b43de80410216019c6908c0105123a023dec0410216214c3d987bd1a4a0a24049845d24ce34723dec8530f7a1ed2102c203022612cc03d804117e605b408580671a46039c60082891d05080e60d8113096601ec0b688ff17e6019c1018c1f040a03bc02090c50216236c2e1c91f269508160e980ef008205b408585e50b8644ac10289b1051e351a2e1c0ef09e243144d88d56840703bc60d8113096601ec020816d11fe042c5f98075183a16942d48203040a26c42788f06840b03bc86242038bca074c03d810b022601d41018f070fc226c2101c8ff0bca074c2c4807b0216044c03a806709ca309444e912b1a6a34ec695850b08ba159c4d8899d0fc61fac3a888790f2a21c447584cd040a080c47185c30e562372612c08d012634d2611c2f110ed306e089807b11fe2fcc0b6879b183a306a60fc1d301de042c42982ed0f661edc81a902f11b61244246918c983b1d640778041021601fc3d990352696236a600c08d1801306e25984b70082042c03b807500ce36c47488c1b1a4e023407382891d0a30060ff8c012126122490c4c1b98360a247424c1b80ea3a44020806703fe13ac1478eb91d36024c22e921910a530060ff808d01ce424c3d99035205e499c0a8848b017e097248ec55d0e4123fe03d810b17e6044c03a88ff097212dc0b8891d1e260a3c7a088530f6640d44d88f84923b01ec47f81710226042c095807300e2065c48e8113097212cc7bb84e509e2300248ec56712393006089807b008212e45f980751e2a358c7c18de3011a117442987b324ce0a247734919832e246247fc07b11fe3004089463d923e18f2600c1730aca04ac0398071032e247603980770b0a246247fc07b0216044c0388c0118d2074c47f8505091a142c671815119ba1f8c27287c1199e013c48984e9182523fe600807100f604ac039819711fe31a45f98c1b00e201ec0958073032e31a467185271bba247260dc1d300ea01c464680db0192019c1478cad05da03d406288011832150c95486df267130662f281f4981b0a3c5f94c0180e201ec0b78c6897e701ec095931d17e509563ff81f4829f011c046810b03a6244c07487c30f7e1f943cc887704aa053a5f9c07100f604ac0398195122d26c60f0856702a121d683c87508f7b010482547b1858e07fc176909d014610cc3e1880920c608ac12d836106f60f3a37cc3fb239d18e617680f11bc10b6618d843a822701dc16c8ea102260a3c74c452d83be250a089c07b05b2044c03b80731c26042c095852d00ea3a3c42987b5203e0104097436f87f6071a16cc07b0226010403b807500e603bc0bd82d90f620dbc06081d31c5a397471e84bd0a4e214c72987b50f721ef44038801111607ec039807700ea38b4016801d113a1214710862503fe14cc18d822c86df044c03d817b01de010403b807500e621d47aa8f0b1cba3cec08588530f661be481a85e511b6157c1b786391ef921d6089807b02f603bc02085271d6d1ec608980ef00f6010403b807310ea149c14787b11c89149e2f285269333074c842487585b201dc1478f548c7318e42d647b183a61be22b5c72d0f6215aa3ecc1d312650b6603b807305b2074c0eb8e6085b7036c064931485b3044c03d82d905b61f6443a88ca932f244c4b6d08310a5232e09581cc90eb036c064854302f601dc039806709e213a4888872316f22f845f584bf01262fbc2d586fd0dde157c5e18bf30a1e3b523ecc0db0192150c03b8075175a444216dc0db01920b642a1811300f605ec03b807505b61bf43ec8ef91de20a246fb47d98dfa1b7c0bd80ef0082036406b807700e6019c03f87b30f6a1eec81a87ef0f8220c44898d131a82238447382ed06460dec6a9843308620f7c1e890c91a350b6e06d80c905b2150c953811300f605ec0778041003a00ac27884e900fe1ecc3dc87bb100220c40f987d905b6101433882508fb31bf436f80ef008201dc03a80670dde21d43ec8f091e1e0bc48c547d98eca1d8407780d900560bb419082bf25ca070415a87d890eb01dc79c809310e91f66219817b01de01dc21a82ed0642232c3ec8e6c91970bb406c80d700ee0b048ab91171e4921d603b807500e63bc471e8f331d96042c904926685b3044c03d817b01de010416c8445a1ba1ffa16cc5e5022601ec0bd80ef03e9044e03b807100f603640648073167632d4620810b022621d466b8c6302de074c0a887e50ffe232c4b68cd5132e03a407a8c0d194e2424279844505b214ec1a049978bca01c403b80731882074c0b781f492db1794038807700e631040e9810b02de) (q (ReplayFast.packedGroup 6 0x2ffc62d804724b2081216ac5cb09c5080e023912a828723fc5f98759029e01ec0a1816f0a4e03dc0e9810b0b62157c83f4143829e23fc5f991350406044c0a788ff17e601ec25b8071028601344d7414380e212dc5ff84eb18ca117404984f500ea31642fa8759051e316c17680f90a0a042c03382d50c5e16c462b855f03fe131c3ca8143101e096a16ac09300e201d462c828f18b60bb407c85e504ae1b7c3c585330ed222141448c0484af01c403a8c5900ce19dc31982890912315a101c11300f6080c5f94205935e07fc17680a31b721f0c0a3903a840703b402384b700ea01c4033889d18b2315c1478c6b088e316a0a7c07b022623fc5f9820304ae08140a782d5013a149431684fa85ab044c03d8bf311fe080c1028257029e149403a807105aa117c62c852700e201d462c81d302da042c83f807100ea159c64742d580f6044c5f988ff0406081412b814f02da042c038806705aa3194263809308ba2274147849118ae316c02681ff05da205216ac20511fe123403d811317e6080c12b814f0b5216942f2850502da162408580710eaa159c2b482d50126337a16ac0f703a6042c03382d48ad3044c03d810b11fe16240b68bf30406081412b814f0a0a12342d285a90eaa15a407b81d30bca0bb417d82f30f7a200c0fa47bd822603dc2f2850500f6222c29987bd02561b944688821059647c449b47bda48a1d2a3aac0f703a617940338905133a1d540a8448d822601ec5f988ff0406081412b814f0a0a05b42c4810b00ce12342af85a7098e074c07b852702a2241c4d487558fca4d3c43587ff05da07e437dc7a90ea1131e282810b00e23194049828f18b603e4176891b10d512367b088fe891307fc40a414f891205b41478047021601d4038814f098e31620a7c09d00e2019c0a78c5b24b20bb448d8067008e0234085904b0919053e023808d0216074c074814f122512260b6810b00ea01c424484f1181e2ffc60180930a160a3c5fe8c06891301c46338489051e32aa244c1d300e2336c285809300ea322c0b6810b00ce03d417685c30eaa157c60c8f6084af303412b414f8f861f043f2848d02a2030c244814e84af081427588ff09ca080c0898071005a007412b808d18222ffc29389070b4a121448284910cce242a12bc20509d613941018bf3022601ec038825718ce316c5ff850501f2246c023807100ea31641768067202e0b1c4d74257840a13ac272820302da01ec085811300ea01c403381d304ae30446018c0701ee149c17682d58eaa07d212bc1d3040605b403d810b022601d40388067008e03a44a8912b0f82149c2468c8b05da32aa102c20311fe05b403d810b022601d40388067181a081437d825705aa074c4b384e90f7a32146528c0b05da03d44a887c109191ef627481d3021601c40338457009e247c3de80c3016e144c24687c112264aa460b47bd89d2074c03a8071182a300c60382ed01ea1ef260ac1d300ea01c403380e9029e1ef463f82f125523242600c5870b55259e0b686fb05aa042c2f2896708ae013c0e9807109d2300405b851122563052600c07500e2019c6008c7f029e301a600c1d3021601d403880f52256300c5fecbfd1829259e0e9807500e232146528cd105da03d42b3851110d50b56085807500e2316462d82ed18d60784288856710d613a492c4257822623fc10182050df630345f9816d00f6042c03a807100ce095c16a850b08ba259c6428c61194a330417681d301ea40024b3c10b00ea01c4033804f12ce316462f916f0fc61e540ff89af8512315a4b3c04f021601d4038806712ce328c63f916f0fc61e540ff828918e1259e0e9804f021601d4038806701ea259c6418759086a0bbc2e187550abe07e42f285aa92cf03d40e9810b00e2019c176904f20721e641bf81ff051231ca16ac07500e2019c6328c89195233140e980f505da10d41bf875503f240e42f285132552338212bc11311fe080c10286fb181a05b403d810b01b201d403880670056095c6328c89199a32a40e98457009e03d4176848d0fe21f043ca896703fe326c63c82d523f20ad462883d124510b5615f82d5013e303a169c3dd05a5095e5f980d901ae095c21e89af1801301603a807100ce21e43ca84cf0cf2301460d8207040231b260dc07500e231f40ff8c6e980b036401582d7056d26be3b287610ece4b922e1c1d301ea21aa12bc11317e623fc10182050df630340b6807b0b86095c95384fc84af1bec0b680710bee16a412b81d3123707846354257980a1da422e850b01b201d4038802b22ea1a7c15b8c1b04ae316462d891118d5095e285825708ba142c0388067029e246c60a8567135d306e03a807100ce3214630814f181530163b184fc8b87142c085807500e2170c4848b4316562cbc5998bfd83c2159c07a82ed10d5170e06d80c900e2150c5fe81d3180a170c07a8b332221301603a807122222cbc1768b3297fb01c459591108b87142c2e1886a8df72ff4334809301b6032403884e909e62cf43b489090df6150a5fec6690126023406d80c900e22c94607911109ce150c480c5f70ed119a6047808d01220364038802b0cd22ff460283e3080e0ad2334c08f012601c40e084e918a112363f1848d21110816089820300e230343348bf300f6306c10282ed115203d4454816d078e074c08580671202) (ReplayFast.packedGroup 6 0xeae09c83aa8d9b1dfc36643cb879649b24a1c68f1fc91fb63be87ec926f0c1c7ce492f80ba0942496c66b094d248e48c8956923f18ec2fa491b836e173248cc08f0122466a48bc30b01c5244e20492c092231c641f6490d844a0b32485c90b12621a7449a490b8d561a844d5490791da1d32482c355073d23fe20c87749197107497448a987ee0fb23e7c7cf0006004c8be489d804200dc2424853a2c6456a415c8770026124a40ad1930e9d20360ba894290071bac3e3d2430ea11ef607885f48f634094040479382f601048b94755869e0fdc1f7466988ae125a31ec2c1105518b628f830b0d221b722fad1850f2515a610392dc8a4f363c61e8d8f02ee3172264c3f3059e3f521efc03f07bd131e0c592ee898b07fc17c825a891b1c84233848b8c3a00ea244c4631f59118632692ec87c71a4492f420f841e3f721efc0e7242d0b6e08f906885af1a7c30f84db0d25095e1a6813e840b2abc2c68ab8834f10040a7c7830899050e2c785951601044e02c808a817f1cac30292cd0e99028e4b7874c80f718ec978406781b603643529324803b01d4039807b02262fcc0a1801d00ce12e402084b3096e38c472b8e6709e20a3c68b8e4101ce02fc9548e6b0c760a2471280a30f8e4bca05fc01d0286044c03d8bf300e6019c25c84b31cae12dc73384f1025617f4059c7610399019e039807102562ca462384b50962311461f84ef09e20a3c5fd8c3b0c7a48ec624856100ce26743c38769051230d416384071259019e0398071188e167448c401d80e601c40a18113003a02cc0338c33096602fc06d80c9262a12dc0398e1480cf02cc00e807302862fcc089807b00ea069c02084b3096e05ec05f806705b638bc68a828f122625b471f4067896602fc06d80c9262a05ec07784b700e601d4033814f1c5e13ac1478e631c7e024c28582ed10a61ecc43b81d71cd1069e03d81a70166232a0d3c071028601cc5948bf30226007405981a7188a053c1478c3b0a4e13d40588769125e1dfc4d2831b0f0625920d3c07100e62ca416d40b3803a050c5f9811300f6036c064807500e601c403380b308ee12cc027899f186e30cc16b8543051e4aa436f8c3b189603d417685130c76069c0e084e91862310c0e89292834f01c4039828f187630cc07a82d717f612242308c4881672fcc00e807300e2050c089807b01b201d4033802b016630dc61982d7187e081462284f109ca2fec62180470a16117448987bf0fde218426684cf0b6e19e44b98c31021a074440681a705e60f4415e8c38840b01c40a1807300ea30dc5f9811300f6141407b8289186a01340ff828f18760bb410283e317f5081629382c71b4d02ce039812b008212dc05982891c46385498680ef21261ecc3da87c1040a40bc03980751c5e07fc176825d0916028c68a81c11c02023c08692668167010403980db019201d42a186df016613c412b8e091a160a3c14480e71c16381c16382ed2086028a12bc4f1051e0a24954825702f603bc020807500e601fc3d987b5205e1f044898d0f1c9e346212bc17b008201d40398d0d1c36265c70e40b381b603242a186df00e6036403a8e111c5603bc0bd828f255238ec72d82ed10a618ec3d987bb205e20c481b92f311ce38d470f82d31c9900760a18bf3022601ec00e8257096602cc05f80410bee17940398769121213bc7088e591a2203bc0bd80d783ae44aa05fc0730bea2dda059c4b30082036406b807500e6123405f80b3098a05ec0e881d503ae38147288e3305120f7c21e84311c4e0dec8ab44c5816602fc03980d901ae01d47088e091c3213c43ac828f051207740f18d0b1c16381c6fd8e0f07be10f4218837b22ae05b43d8448d89660104039807500ce12347088e091c3213c414785111a16382c04680e705da42243e082890146381a246c17b01de01042f28eb684af0074039807102862fcc089807b16523124230825712021314334848d17f51316288807300e213c40e08c3f09d230c422b8c43021a1714266902d0351123603980710286044c5f98c4908c21444619807b008e03a4244c07100e601d461b8067051e30ec17690890f82028c1448c3484af01cc0388c4908c230cc03a8c3709de13cc486401d8286044c0a7862d0286095c089814f0bea01cc0388c4517e601ec1478c3b00ea30dc1448c3503fe1e043b4804d01f20bb4282802d003a0f8c5fd82c7090a028c312845f8f86202411643e385ae01cc0388067038230c4275810d188630cc22e81d10f2d0b5e06c807300e200ac048808d011e30e45fd8c3105ae0f8c15a42578226050c0a7807317e601ec09580d900ea00b400e802b008212dc7178e15261a03bc242889d0c4a388c0ff90930f661ed443087c1100e244c1168d15057e0a3c2758e3f1cc60b04285845d099e494c71b4205851e38fa0a7c073133e12cc25b8e54828701ec0a181710409050e0a1814f11fe01ec0858bf3022601d4038820502de1d6489a910b08be17dc6358b2b18c20a3c62c895b08ae013c62d891105da1da4334853b098a095a22fc07b028608140b788a8888f1c443868586840b053c48b4143829e23fc2c48bf300f611dc0a18759040a05bc49184c9040a03bc03d804111fe2fcc3ac814f02de074c08585b10abe489a102cbf30286053c089807b122e01d4038806702e2316463384f1051e))))) (q (q (q (ReplayFast.packedGroup 6 0x374c7a3837f02e2271a6eccdc5006e059c30a85ab1b1a0fec6ce86a90e4a10a43b6876f1892071c1f3872122c611c427e84f70156150c28089eb18533d8c7b28e4b1eae3bfc7988f231eba078461440db8192036a6c4c3fb0d52362406c8033006e18543188289051637640ce8de3a3fe05ac06e88369bb300dc215816b033903666c686a907f6330c6ec8095015e1c643b680d907d937663548cc31bb202540578d9b1b91378661a8ddf95d6162c56c4c938ba627724f5c9eb1601036e06d8c930a8613da6edc617046a18c206ccc4901b20ab46e44dd987f61c6c38f855d0c6206cc7ea4dd78c161ac433f4dd581b20ada6e8c3ef07e202646e04dcf812e02641f84c358b3630d26e4c3fb1b8200ec6e3c1b31ae937161fd8d95036637124f5c9eb0b2a167456d49eb93b216444f54dc587f636546d381af02c9370e18d8d189b130fec6c44dc186b60d7401d4dbd839a03ec0cb4d8986aa109c3a08d8907d936ee3a78a558e5e1cb452a4dad87e20fbc04c87191b5936e620c844c9b6b14ac7c64cc3998613f26d9c0ff0a8536c618d84369b5f0bfc15b4dad8f06106441b83f11b530c2c3ba4a6f8e5a1cbc5374da786aa109c3a08d790749368e1f689430e413686097902103e9367e3c184190eed367639286a3226d366e392835b0c2e1c826c9c5210949363639286a925c934661fd882310b610dc20483ed039a0a5c04e82ca987b105c8f987471a3124466c68911187a364c57e4d979fc6038a660c3551912334428f875d198211c42714d9586aa109c1f74d9387f62c4450c8b05156a089418d8af3036e46e438f83ef0812109c88a8a689b230d5421383ec94eb342c53a4d8f8d5e1b926c6cd630d52348a6b1cafd15e7174c579448d8e7a123268ac77d1a2930f61fa8c3d0f06358a6c5c31b198b089488a4369998a0da26c4c20f214d361e38291d89b0b20844754d818e8a35fe30e87209af3083c1f64d7587e60fbc18482b69ae73e643a54d718e861c8266fc3b519bd35be07a9344990716242cd858d13ca320c5734c4998920ada6b6ca610ba6298a6b5ca110ba6284a672c547141d33363d4874c994b174c5564c6da49a4b12632cca51559318657b85d31601315e57785d315f124466728c5718ca324c271803908ca31b436882b70d4a1dfc1fd92e512221c4c63092490a7e402a636c4e308ca1a943bf8c9301362044214842b01c614fc85786fe98cb1a943bf91590e1a4b9262bc6a50efe3394649809b07f246d46368c5718c21c342148c651999312630b8c489ad30194242497d868a25f266fc26b19bd359e39c872099cb1a946724d63883224426abc73b07660e7a6a3c4910b22351c3a74d5390aa23a26a3c8f1117a18fa672c77f19c935061128d3b8c0a34d63958f9a9a670d14399888e9a5723ac41a83650e0e3e6a693c225250622d4459883b11e23e3a692c33d0895348e1fd81b70b961c6c38f8fd50c6213ac0e44d218e8a0e8a68fc225199f333c7c84d1d868a41cc3a74ce587f606dc6724d19841e346268dc5530e8e057c2c14d19875e241268ac7370ee5344e6868a1c9a231abc33e4d0f8e561d32686c2251a170d141b24ce988e24b7a672c5cb0e221da2670c3f506aa105c1f74cdf8e8a241266dc0730b0d336618882de99ab11cc3114cd3881210da668c4270e821dda488c9110eed333e1a29072999b0ca490580e299971cfc3904cc78a2e150a622c3ff188933167ff87509987138c28b84fe9983147c3b592df09c532fe1ff8c4c9963102c9204cab8efa30e24b8c01d12e131961fc82a5192645643bb84e307ca10ac2329249015a3192642c0dd01be3212654c037004a04fa652c5d3155d328e2928802992700b46494c9f8e461e1c3b44c9d8aaa00ea64dd0870e95326645b88ce992f1cbc3a64c9381b6138a644c427191132463c092c8991f14943714c8b8f061dca051c60b0e56028a644c7410ef5321e39e86110cc5321615e803909c531d663a8a3a902b1cac40a92ba9907057c2c24c7f8e361c542bf4c7da0e61d4261ec419187931e6475875098ef14ac3714c758ba628f2639c58d0b2e2b2a43ac875087531c601d835d18df155c3904c6da2b21dfc6284c6ba3ea10ea632c53f09fd31862158c5698bf494465d4c5b8e46476a62cc78b0bfd315e3bf8c538eee31463868768989f00ac06c82bc987b1e0c61e4c4d8e46479a109d19b042641c2625c4910c7d31261048630988b0cc41734c4380ca13fa620cd9b1f2130fe241824d0c6125a600e8968987b1de43bb873d0c5930e639b8776986f1ac47f745278a4e27a461ac58d13b530ce19982e6986336646fa85eb1bf130be07990f498530bac96b4c278b364b42612c0e9224d307e12191029837075c8844c19831a459260bc1db22c130560ed90669823045c8704c0f81d640ca606c06d204d0f8e28f83e2840703a4101400981e60022605c0f92401301e036925a980b03bc85d4c038a0e49525ffc0f324712ff60f08fc8882b0bd420a4bfb8ece47825f9c1dd193908ae021822a935f144c93149a981da02824d2c3fb2395267e0769148933b05ec86d429f85ea0a7a473c0f511cd239628588e491c701bc4714997880a47aa4b9c11f25ed25b6078925891c301ac47048cb8f06232a454c34f1151259e34e91bc85a70c24169496588064ab24adc78724e1) (ReplayFast.packedGroup 6 0x37661a28c37844a4aca46ccdd900cd22ae46c86ea8b1f0c6c7c68e05086d0dbe455928280cf163c6f0836f012e1df439192e50e6e0fec1a78bff07860dcc1ba875b037a19b42d680671a29307e6c787ec80cf1a9461b80670dba307c28d8df708d213e248ac52509f10dbe1fd891506dd163e0db858f1a4537661fd8361036e0dba2c7c34f07f606dc2c74d979b920fec0188d7507e60fbc01583090856365a6e4c4d50b99348e1fd836f86de0d741ad436f87f60dbc6ba4c878ba62bba61bc51f19d2138a5ffc4290fda0c2c4544a5d88320d3c1df88a91bfe08241b94a0d94ba343450649759aea0fcc01a897492ef458c256497580721574935491587f60d3c2c7cfd50b170f0c7e04363869e0efc6ed435b838e072411dc05b027d007611d8dd9147a0fec1a7801d036e3f541bb813913be1d542048a13198247946ce8aaf15c22bfc18d843710b623b47ca8ded160108ee691823b07f60d3c00e81b71faa0ddc09c91e50b162b2c2c789d484770fec1a7801d036e3f541bb81390eaa3f0484583f3041e35d401c840906b633048f28d9d1bde16bc6c686a90ede18c41498667051e173425484e504763d0c7798cad1d9a3cf47a28e411e8218ec021856717fd08ee11d8ab514320c6c588423b84760d8c58a8c2713cd0d8e18d8a0f142e30dc505423b956e2aac5598c37155101d63968914803b358c1fd8d8d0efa00741a780310f0636744e3872500ea174c57b8af512ea2844556836312ee16342cd859715be08ec703497786362b34295880280eb0fec6c6877d003a0d3c58080751b920ddc09c89df0b3a2b3a03acd8d0efa00744bb8783155e284c1fd834f0062271c1b18d9d15fe0c6c58086a91b920ddc31884810ea2200c47888f50a4a1eac42f86e5086e1abc358840915f61d5403a81bd190e3f4c27d45998b322b62703c37702722752702c7ab10b937266c6877d048a007211dcdf7047637226ffc419115237fc15b4e038d5e3452700c5551f5537fe18587830ef137f609181669bf71cf43ba4df98d5e10243f64df78aaa332a6fac34f1be70f044cb4def87f60d3c6f6c3c32349379e2aa87209bc7132c23b84f69bb73f541b9458b8b1616644ed4dd986c2348a6e1c9dd0c2236f657a831b142136b602f81ca9b370c6c372436f804600d41b74d4f8efa334242ac855119d348e339801c998310646d64c89a00e04ac0e34c838342071a639c15f1b4d30c61a2838492df0f1c0cf461183e210ea1b3c7250c2248321b1c6170c2a372206cc31b1999007606c801d23ca31d400e80d923ca318400e80d923ca0fec6ca835b0d5236740cd89c712d2199c39283630a8a1c241b38cca86c70fec06c8d9512d200748f2835b138e1aa46ce819b1b1a1e0c1b1834306cf370469180db890218c206cc1b718ea0fec6ce81b701b2363400e86a90336271c06d84810f061cfc4b48dc91b82366c2a2866718c20d8e66d874d11d623b441a8d6b1ada0d141b3812b18622bfc6e18aae81b3007435483fb1b3a066c0db89c701b6120406c81b30e7e1c946a78355084e369c63983b51b921c841f685730af604fc2a28297055a322466086670d5e1b7428d84fb013a31841b189110ea223c43d58a45147a31dc51b436386c625bc641872b0c163626923874c99072b4c2cb8afa92df320c57e43638ea223ac46088211ad60b341b1896f1863174c57980a315e125be57d896f15f90d8e38383630cfe30c457e40d98e7e1c6c30880d881b706dc4e386a907f636740cd801d0e4a036c6ed8dc90c2a15543188ccb06860d543338c611a47086c691496f8e56182c4b790089a47336c82c8c7499b71cbc3958a66938f1aa401280af0906330a1f8c5d315990d6e38e86171ae908361068aae804f0fec1f783f1004e0d6c4e3436f827e0dba488ca47091b28f42cb8a36841b165c55440d98366025c6cd820d19b6372200ec01d0d52348c48d401d8d520fec39280d90902120c6ce801d02563ef40cd89691b82372401a8d89091a1ca43a08c751bb2149c6149007068a35b20cdc0950136031c06a927e803b25a400e83fb252e36343c18d9d01b216ac24184811b92066c01a8d89055a1ca43a0873d0eda1dac41b83cf0952378c0d78dbd01c6244463a4de18ba628ea488c9110a4614946ec8527185237544018d6b0ba60c6c5564dd99bb22bf2488c527099624446ec8c290ea223ac4608dd52576377e2e98af09bb32b8457f8afb16022b3c48ac60b0d62351a0cdc3fb1b8237241f6876d1b11007606c85ab1bb201c4039931d0336007448a4dd987f6120424192971b1a37046e48d890e7a1db43b584a91ba20fb40d782ad039a02ac27584f10a46038a639c4270e8201d44824027812e009c6e845278a4e31cc6ef4dd58ba62bd26c4c0350aba366a03ac075041e31266e083ec986b149c61a89e902862baa614c5d315ed27ae0e391ff0331271e6ea8dc88a4f2b845808591159d11c63758afe8063025c0188d7481b336343c183fb1b3a1aa42d580db01b2362401b80250c2a371409f81670c620f3c13a82850516271c2388de11c963bfc65d8f311ba63d1c17c837f02e203c48674471938e371401b81670c2a16ac6c683fb1b3a1aa439284290eda1dbc62481c707ce1c848b1847109fa13dc05585430a02149c61449c79b8a00dc0b385ab1bb227ac7258eff1976)) (q (ReplayFast.packedGroup 6 0x4a5a1b1c01d06c60f163c38da686c70d8c389801d0f0e162c1fd8355069e215c20c83c490af2ad45888a19148629a418d8225198a445441c84090f56307a1b1c01d0f0e0fec1ae885706c60f9c1e248578e2600743c3858b06aa0d3c1a18db10c0e215c5088ce51436283c4fb8735113622f43368a0b142e233e3588c4a90af181c6e18dbd148a28e451a8a2f0636151c39a888f10ae233c6f74dc38c0e28ec6dec225256111c62a384709b631c7c8dc4da98832453268cd07d0a65263e68c83fb006200743c08d35194a369c3c0898f1851369e2d185fc9b470efc2264363803a1e1c1fd8c9f06c607241ad84f30b521802015c3fb006206dc6ba8fe30056038c26a891a9a3334644c78d919a6a00741fd80311a4934666cb801d1b8e0fec01887230e6e25d4016896907f600743c087230e6e31e42148d1888e3181c2384d87a03a47ba69ac3fb085606bc1f74d258f020fec6528c289a3b10a4368877491ab00743c083fb006237146d38d91084e4ba418588d515e606343004d19835e0fec0188c3d003933166868a6899831e048d88772994b10a41f6830b0ef132261dd844c990f151c5754c799b461dd2639c3ab1b8900b60d7878107f61c5c2ae802d187a31ae2148da907d930f63c08c298bfe2bce29e853701c52bb6305867e95bb361c3144a758e861c84245c61b0915295e0db83ee80fb01f431449ef875e1e3469249dd8b1a283a382c31b1f1a17c421d4471844a0d146ed4205884e1d0446a40678466090c01d40278aaa483a00ec027003a2be4013801d07f6019c66081b7190d019e0338027003a0fec5588a15190e06dc9258d9515c62994396858d1f2223d442f8205147e0d1464442058e4e1d5464984091b622c1a033c02700ce007458441438e0a4aca013c9dd004e081457e8a130c0e050c4db8a3d187a089494e8a628287081457e8607142627741fd8aaf028628f4112847114ea298c6c88297122a2bfc4208d3515f524564f78f8688e3284c51e8225084e29d45314143840a2abc50989dd004e1cfc1fd8727069e295c3aa88a9052e324c57f831b08e2050c531447195fa181c3978f9b18da1d3410d847711d623c41bb88c10f5606f4341891508e1295e3938aaf0812109c531872f1926036457f49dd840a019c58048d990c21efa1b7c21b06dd01f6459807c840b009c92583fb14ae08146b585d31bc22bcc1128a7514c231cc4ee859b11b231e2102c34f15ba10641024add8e4e295c013924b0e7e0fec2e98d6b155a324c6de8add15da050c5304aed955a36f41a7872f0e9a23d4476885f1a3204e46e14add8ba62ab41a78409084e309c6b689dd0e5e04e43a688ed1a31083e107875094df37cc4e84a57804e492c0338c2882870ea446a402787f6009c66081b7028631ac0338afd1602284c5708aed14c6181c537854715ba37b451e497d8e5e25f20a1c02707f633040db8add0286295c6f04c6b88320fec3a08dc50762235252bcc6b14ae2bca635c5d315bd295e396858d194a295a56ec027136f10641a78205915237fc1048fd082870fec66080671bb1009e0a1802700ce2bf45808a13147a081457040278286019c7038027136e275c2e98de11ad635b456f82250e5e163468e49d78efe33424dbc77f0b161c4c6cb402780ce050c70380270ba637845798d6b15be081611286070e5a3e6a013c067028608141fd81b71b2a365c38f85cf0136136456e89d718d6009c49d89470812249c4db8cc49b2f06dc6cb4e0787f628745898a47044a37646ca8a7514d937660db8c28840b2ae45558a35140a2ad4102872d194b089455fc74b041f3e649414143841e1c9c0a18c9315fd050e1078a13155e0d3c18d8df315c2019c1fd85af1b8a277c55f8a630286052c725828f1c81324e3bf858b8d4a4b92107c34f1be6162c1a7806707f6371470388a9041e32946b68dd9192616bc614872f0b363ea40f88af311e6181c3d68f9b04360ddc095818106fe3a4a703cdc50b16019c2048ca51bb330a46498d6d0b3607c4920458b87f606dc1a78d7500560fcc3aa842b1b923f8c910406780ce007457c858b00ce2bf26bcc0c51146177246ac3551af224122c5c58b00ce353c5098a3d1bb2298a2c5c3fb11aa478c0338a13155e2bfc18d8e030b164a0a701c8b5115e217c4688def886e37e43724ded844a0d149834dc787f600d46e34ddb8e6a43bc6854d23815e0732635c1b707f613644eb8dc095bb06dc69148d58f120fec1a783bf11aa0dca55fd1ff02ce00d41ae8d74957b01848824a5d863618422c5c21b0b152456265891494af174c5084a23807200d42ae4a0d8c0e19fa4f7d283104e22d24ebc137015e072a033c723003a0fec3be92e50d4a019c6608419036e1fb452e86af1bc2375464383f10a561b8c4688d6b11b322bc112928315e50f161e4844c80cf1df439192e50d4a295c6ea801d1a9e019c1e28a571bc2321c6528d6b044a0c6c2e98acd0a56283437540678efa1c8c97286a51a9e007403388d914ae37544eb8a230636174c56e89ef0a5607c421d885d0f56380c37349d78ba6275c6b54a759a164a6c94149d7844a0c6c4eb852b1f1a283646888af106a4a0c53a49d793ae28340f88c6a94af1df439192e507f606dc6cb871f140f173c27681c891b3019c6a7801d11b2281c2e98abc940f174c55f8a57140e) (q (ReplayFast.packedGroup 6 0x3a0630c8e809d2f1c5c8dc4e95836e0fec1f74e93868e0f5a0f9c0ef03e641840404e91843647ba747d2430e993a361a3888e9d13159c0044e858efe4ba21c1c34908160e0a741c3f923393a06350919e98170bc4605441583b61052730c16f1cc136e63c18db89a3b1dfc68e4e7f816245d2537c40514dd39ee3c785fe987f1ab461f4e6d8d3e4afa71ec78723d930e63be8c389bb70fdc6ed43b98e761e1c1dc8e3c9cd701b49974e698efe46c2732c06b2071398e0e88ff69cc3074c6ec4e5d897a0114040481390261ee472dc07f000e0972004c175001212dc7e388db002e00148be4e59811e498272bc1871b8d3846708801c864f0cdc19380e298731cdc3b9830f187139563568407193d394e200844e9ca316c45eb4e4f825647c2726c0550115392620191e89c8f1cf436d87749c8745dc3bc4e3f88061da271ec5a90eb538ee3568fa49c6f46b43a646cf8d9e46ba71ac4d50b9138ce210841f01c536e61fa8db89c5f2b542cb8afc926f1a5449b86629c5b025404d84fc9c57025c04d85ce9c4f0e8413983a49c4731cc6374e218c2e08d413282189c3f1fc43da465d8cba1c8270ec4010399370e6e18a6c9c3707340e48119211d3866031813e839706d409881ca9c2f0d647f94dd1807606cc6e84e158aaa11d26f3c355183d36463a38de6849f093c6c84e138c164a32164c299059138461fd91c49c1f0b0421b4e0b85824462704c09701320fca703cff3039135ee04d8d7a9c03101409c81cc9a7f10140d98135039534be6978f1b1a8a0b147664d2f9a5e0b041638d3e9a5f34bc1618ec893b706d44ed4dff8aa64b1a503ca07257937be17f82b49bdb07940b249a9809626a26edc34f06e9371e0f2811f02c536660f38ff29af7119401d4d259a4a2a22615cdc71b3230ac0ba8d7a9bb3042c0a84dc79b8e311c0bd8e169b8f05bc0b88c689b8b0e8c1cf81e902c9325678f8c9509663c826e1ca630b2e296a6dec7251b4e1c946378e009b2310146c84db18ace49826d3c34d258d321e6438af69b2f06c42e54d919f56329409a83749a4f01040404d258b2e2a0a688c3a319a7048c3904c6f8e8e31ba662c6990d960ad2660c135007532961a88353007531ce1ab8c7299270e34390415982b206540ae8ff298f315e42b9872082b305640ca4c7386b200ea625c9d50b362b3a614c06d1da916664f485991601260e4c18ab8983f1d1c8064c15816213ea56fccbb07be3532537c13906f1281e2da91c90b5508361068ab88f9f01bc3e7411b82360474390499b840e3052054c0e30152266a4edc55b0b9526de2a184fe931f430c22741438c0e08940a18f9a931316544f34983955616544e84975941616744dc497195aa16744f2495f8b3a276a4a3ca0f0b2a26e249dcae70b2a279249cca0f0b22282a493cad50b222b9a47dcaa90b222aaa46acadf0b222b3244dc02d003a1f1e2c48dea8f531624300467d95d627a42c98ad88b730a241bb456d9d4e0d92238c29708e1153e37087a288e3132c34142e188c612a2018c6070cf900b6016856d0a9e0b8401884708a9f0074016878f0a9e1c4c2c5801d005a1e3c1fd854f0e261da438c83430e3e0b8444d86070f1e36a420c844f0eea0c44357875111d623c43d586e5131a237457a854715d115b600e878f07f6105c969454f803a00b43c782e107f610641f682970ea223ac46092a3141900c64db802d85c200b41a78355006211c22a6c14b1c9500c601682e10e3e0d0c389834f06aa00c4303801d2372324c2a68a1113e627dc7c8897d11d633942de88c11a2242aa2a6c56d186e181c522893d127228bc18d872f1f222afc636880311d623c447a8227043e23743d5885f0a9a153c47d86e5086e1e54294852f0d6a103c844456d9476347c5304031946a281468f8a52805b00b43e382e10ada00c4238ca431432347c53440319b2e00b4170856d1a6a0fec018801d0c0e16e4508892713e611c43d447c7803a1e2c66845b985c20fec018802d1a6a15b4303801d0b721e2c49d858b0e1a33022b6c01d0f161c9c2c544718e7e3302016c02d05c211c45888a1b1a4e2912238cd97005a0b842b68471148628641128c7d0e0e01f2238c01d0f02181c2388a1113e61d4447588c10f5242ac66886af13ee19f42de897c8f53249c69a8ce512fa27dc3a088d488e3181c18d84710b73089403e4471803a16e485586af08e116e600e878114721cb43a588f111ea1eac42f86e50d5e1ac4520873d19a61dd22b6c2e1005a28d455a8d2714090d8e3968ccc805b0b846cb802c86bb019c1b9402d805a260c6c8402d87f600c400e87811a6a0d8c01690ab194a1abc1ae856d131230a22b6c31b08e31f1c372435d92be30a2016c3631a6a0fec018801d005a2624692402d86ba00743c0802d0e521cf43a588f111d21eac7f484711f1a14942ff4471955a2aac5298ab314de151c40a814b0b7215b2016c35d1a6a00743c087271b8e0fec0188975005a31e4204847106361ea44a38d248f531ea47c844719a6a257c6924363803a0fec01889271a6a34921aec01d084e453463942e1931e0d8c00e847106aa0d3c1ae87190e3e0fec855914d085210ac1f38fe305c2215e2d28dea85c3215c0b1858712e20b8244dc3fb036e281a238c355069e1c7c8dc8a4715d628745898a6d08e22bda42bc01f027e) (ReplayFast.packedGroup 6 0xc1c67a9269114a1b0a00ac1df00d60dfc8fa904f20ba418c00a8262a3eb003c0089316a21f128488751f38122081c97f51ed84c61f9c97151eb9a1247a628a8d0699a7048466951e7820a340c8f0c5071a0d476e0b6817521bf058c6754f5185d60b047a890df210146be2af8567235d47660bf8084a3a70af43508fcaa287450c67c51cf99f209cc67851cb8cf20af2143c28719e1472600a825c80e301c408080e2a17307541778876a15b18b47c086ef020d056e04882f5209d055e0ab815b2047063467c41578316055a0cbc2ed05e633dc85c8cf482af065c0ab8d02832f057c0cb415b833e0e4c0ad8cf2832f1414281850919fe3404684864d1e41056e5fc815f02da0dec05b85011a0a2d1c0cf8397071a0e4467d81571a0614142608cff010a25dc3d986332391055e0af815702b6408c0818196a047057c0ad807302da0dec6828b47215a2fe40cf8393072e0e34679902319fe458c7d651c9a05e3de2811c0b70186140425c850b0a263404684809b01c60c2c67a820704b6408c04251c588d63eb28deccf9072633ca8dcc467242546d667c839319d540ce176850500de03e4067851f1a0e34040498cef03ae17ac43b8883206612bc25a8cfd1a0a064c08951b1831634128d7c16b19d546b62888d06a34b03cc041519f99ee0a3467c519d872633e28c6c97719fd462e1c78cf88d7b01b43ea8fdb1102006426942d387ca033c1698309059e13241a086790daa1b7c35e8d089c73024471c518599ea45f68fd8cec8d7309847e2902f00061ae28bcd17522c145de00c807a8327064c67c517581f20bec25b891ea2e3139467e516585da01b47ed87d3268a40440fe8207114a33c415f8cf50d7e0b4c8fc8fdf0cf20f946ba516197f20a1e1438cf8a2bb000c008915ca29309cc67c513f84fa33e289bccf9031306240c68bf90972341289accef224f075c683511780f633fa88ac29319f1443e17e8509094a129c2af85770c66341c68281e30d86300c45188c6a15b062467c492d8abe24b468385430a2a078c856510b81f2142437085328c97192c94445998b32312e62591098b3a165c4ef51078b362be2706c5750ae21c820bccea518ba05e4706505f81de417a882cedf1439202e2be87208fbb1f74405507fa0fe2fda881c51510ed42360ec8fc70fea20040a8908d0351401e02f9006a1f7119424250f5802e124a877c1031c9943861f88acea1bb018c8684197833e45c40cb50db86363dc27f5cf911fd63e2a86bc09501324a02867c6ad2369430601f90c11eed43262a38d32a18b1aa40cd4fcd8132025c1aa8fcc924324846a5478d8f1a470a450c8a1218721e426650bf8132025c1fb91d291c7238c85f8bf2a17747748ad84faa16f08f45374d7f8e7a35fa627c2e505ce313c85b4d739ae64b12858c0990136448a857c403047a0b7a852c7250e1e1c34391867704f2198a84ec4b71731426626b8692a12f1c94391826b0ced421e3318676a107042c0f08150a0ff12dc5f7507d81e603c45e250578e5e415c68550798e0e0d9244ac867112933860db8ce0a0e7430475b5067844a4c9a830c2790895416625f84c117c5412e17d82ed1795410e0ff903f85da097281dc01904b940e63da90378f822542819c5050a6140b61448b3490c7219c4315027a65a3ada812c1df1bb139760798e5ca0431c4c3b280d31c1210c22fec75d0bf9407e3978e36a03b1c343ae8772a01b165c57c50078e4a432a801c0ab03993ab60278eaca0030d1c7ffc29907b5362630586b11b11320e0958c8299b3102c7c58437052e33627fbc31b1c053fbe14c89149fcb1b4c7f1c73d0ef53f7620291549fa31e0c8e14fc9a4d60ada7d2c31b1f493ea618d874d11e223d43d5885f1f4b1b9421b86af25553e761128adc9f2b03c48494e239c4600ea48dc4dd12353e3e39f877698cf03c407a80f918cd3e162f581f69f0710d4177909c9ea33d448494da18216074c6d04f818de218b27bfc80f0f8241da7bec3a922a93de617c8260923f144c48f4f7781ce020a7bac30b05793dce28c84aa9ee33e2c20588429edf1e0c71987768e131c242b74e8f9d1e1baa49fc93f125608944bd445f80920b1c22f9076905f20044174f63a63e05fc0ba8e4a987730ec0bf81751c8130ee61d817719593d860888150888b49ac15a41fb888a07ea7acd26b1fbd3d4684b831e9e9f00fc0404f4b86920f5a7a4c7f10ff9206e10082c110353d1e0b78cf89e8718cc0ff825c9e7721943e44f378f0e18026f6c11f1bd93cd602a813e9e6705a40b380cb1e4b00840454f218a3a11ac2564f1f80263c7600c8fda9d571a747554f1b8a2a1b1278cc06b00da0e1a78bd2ef05293c563f287990a923762789c1851e23045c0b34d2b83d205a256ecd2b0e022b72695cd2b0e993c3e03282509e17329401d813306e93c1e6e385869de31c7c38c85829dbf26e42cd8a129db7251c50e4ed78bba06a43f888a09dab1a7c6264ed18dc64ad43134ec987fa3b22765c3a711213b261d391549d8f171473847bd85da1ef2158c2b1054a0072761c06921493af6020810d01de06a470f80809d7307842b18dd89d6f142c22e84929d6304340e881a885730ae415a82170d2530162f481d718093abe0f091069d5b115c258847c9d57184c34a4ea78d8e1a52751ceff06fe3d1a74dc0f10105)))) (q (q (ReplayFast.packedGroup 6 0x195e08f8ced011e02ec0ed80c319e601b48f487d3114a00dc68386570c7612a467f465781763c6c33c86568cb31cf432c4657823e33b40ed8409018633cc09080bb006a195a32cc6331a12047c67681db0812030c6798123024202ec01a8b470e42186432bc64919ea47a471c4649857a4be415b40c3a33a048c0908035168e09bc0618cff04f7196433087208187048c090803504de047c67680bb04f62fe48fc83dd01851326269832987a2472a061cb47018609ec5fc8d090a2601bc0478329240240c21eec1d119dd0ca65a3800902da05a43a186490e4102ee17483291a1200d405d83dd0c9e09ba1eec0bb241a33dc177918a8653484c05d42cf8d3e46020cbc4b7242d030e32b865c817702d41748109006e0084014802f006a002467982fb05f20bb41798d0919f633dc67a81971a0602ec0388cef17f20b3c1e88dc107d20f746768799056e13241948cf10dba010c68385eb0186048c2ad8ceb09c605d468090931c3e2fca061c0c3168e195467f84b7185d1e666838cf305e633d417d8d090d22340433c82f919f60b3c1f48ced07a2030c08485c517e61fe444084d0859f33cc1768cf7001200bc17480bb00e22fe417c8cfb005233bc07181971a060bcc67a82fb1a12030c05a8037006a2d1c15e8fdf0d1e0cdc218835918de21b43698d070246482c6758e8919fd02ee67982fb1a12147c680852119fe117468382f319ea0bb467b82f919f602f405d82e9021200d436a82b7057a0b3c1e883e919e233b40ff8bf30fe61e640219216832f0bec68480090a36065a436c7710d1e1c821f1c50700122d1c16d839120d233b40b481210aae157c2bb857919fe1c8425b83e31a02171475b886d1853228c2f143e3a0d200dc004839102d20b6c1f18cf71836342417d827719e5306e28f868d24bd0f8e17882eb1a120f8c67a47b185f6159c31d91ec83ef0c14835419381de05fc0404009a42e064c0fb8d032136002467f913f19e6037c26084bd1a0a33f47d991890c6619342af85771a0e342467591031b6e0bec00a8e5919f6079c676419383ee340c8f081f71a06426c6148cef0f622fe48638cfb03d2079c675921d1a0e48640c98c1b1a09064e3d88bf903261ec45fc81f71a06426c614922d227e33cc0e780cb00ae33c49a2919ea43348b40fb8d03213644fc67981cf019605b47a38057051a33c49a28cf6a18f07dc681909b18521ec45fc922d19de002467f913f19e601b40e780df01960be40628801218e33ac68385eb247207e40b692190aee129491fc025011548e621a919ea18f44fc67981f71a06426c91681cf05f2431a916c1f71a06426c0048cff227e33cc06f8093011e02ec6808ced08d607940f38ceb19f600548b7c55f09491ec667781f71a06426c89f8cf3245a023c001800f19da07940f38ceb19f605d43d8916ea45b33bc0fb8d03213630a489f8cf3039e1f2c68382f919f607a40f3923919d633b490e8085211a1ee284dc0f3242d30a6319800919fe07dc06f84a723ba48b24eccfb319f900260fb8d03001233ac67780f70a0a0794676808f039e44fc679806d03d233ec17c88771106341c2f589d921362fe24ecd13f19e601b40fb8d03001233ac67780f70a0a0794676808f039e07a467d82f9209e418c82680cb13b2062c614808b06f601647998cfd0abe2b6e257913093b307dc681800919d633bc68385eb1a0a17ec90c84b50ac227640ae8ada80130024914c5671a0d30a689f8cf30196015c614400983ee340c677850501ee002490b47d18fa2150a881c511245233fa614c4c519e107de90b913f19e601b40e781f719f607a40f3923919de33ac676921d1a0e03bc0478c2919fe48a48818fc711b633e42af828f091233dc67e82ed008a40c2881c1f719f6341c91c81e719de03bc6148cff245233b4047913f19e601b40e787b9212633c488180c4a45314542868d0920923402881d13f19e60bb491f4c2983ee33ec0f38ced011e33bc0778d0703d233ac90e9239227e33cc0e785110ace26c46148fc719ee1ee4849924283ef07dc887504988d611820fbc1f7248233ac67780ef03ca33b40478d07039e037c0658435209207e42f28543227e33cc17c806d039e1b7c37788e71a12440c414504983ee49046758cef01de0794676808f1a0e44fc67982f900da073c3fd880110ee204c2888633245233fa0fbd24119d633bc07781e519da023c683913f19e60be403681cf01be032c0b68db72092342467c86ef0a861d642f2921519fe14440628801051e33dc21a81f6a4834904923c17519dd490689f8cf306fe0be467780ef10fe455c9205243850a33c2920ccf1247f0a1467b523b8dee150a91cc1e9246f33bc0ba8ceaa46349ac15e513b857a138c1e8913a901b203467752298a1a489e8ee8d00a44b03c490b518ba31633ea334c66919f948668249217a22a2fe26dbcdb7209334140bf8cee9b6f33bc67c8db7207709f46794db781be05b48f4817519d633e43ac921519fe03bc0e7806903d233ec17e81e519da023c8279063209a41246db903b093548562bb85b0a09318cc31d904919fd47e607891f8a4270bc48fc520d84ee33e2905c521095948260f4816aa403010c8e751f984f233da13dc27b19f1443e67b86c3851e33e2131cd090dc2142407c863305d203842af910f19d601ac0ef801519e6) (ReplayFast.packedGroup 6 0xc8e09386510c8e3424092837b006e0084014802f006a00245a386e11a063eb42ab8c710862474c7ac4011a44a45941918011197a20b232fc303061233dc67a92251c7102de90b80c319d6491c05b80c10a02049c31980c319d602ec0848037094a157c362815084f745bc0a8426199f6488467a4127806e129c0618ceb0176042401080cf0a02147428c8d071a02340c0f080932136049c435816d011605569238bf8824f00dc2af84a8824b030c67580bb021200dc09285010a3a14646838d011a060784049909b20ba157c25481251a0e030c675850103c21464681909b01761474680809300d61f4c80c86330ca609846794125a42e049c67b8037094a155c2af84a7018633ac0848d0703c205547e39247244a18cc0618ceb01762d1c4098cf304f6197c0928d0919da145472c46c59f8e204c35ec65319e5049e35e8d03005200bc0048127020a07dc8f546bd9a0e426c01b84a70c6612942ab855f018633ac05d8109168e0784283905d011e47d46768cf3024a09ea347c083000e096a330d15d1f89049e0618ceb021200dc093830106060bfc6798cfb19ea1294253855f0c664b6c32bc7e70ad1049e0618ceb0176042401b8029005e00245a380e300e203945fc8cef02ea074c732808f19da049409388f8892b33ac197c1d319dd0c1e9068cf2850f1fcc831820706fe096a061c0c3050e34241858cf5060a33dc1878cfb19f2047c67683d3244a0a24678881b086a33ba143c0c3050e33dc17f830119ea33cc183880f065e18cc6d2432f860e203c061828719ee0c0467982ff19ea081c88b80c301c200dc2534307823e33b4061828719ee0c0c67d82ff19ea0f4c1808cf3040e0cbc07080bb021200dc82887f1054606b433c867b0b6e138c6804287850e33cc88a8bf900d2047c67680c3061a33ec1838cf5244a04248f48c16850f489419780c301c2047c676808f006e341c28a849517f212b467f912f244a0a1a256d2250c760a1e9a28286892b0cbc036811f19da023c05d904f209a1f4c80c8009092a33fc31d807b1f8a0064003837b093640c42af816d02d1125606180e10246048401b8b4711f10f763e58ec30c6601144ec432f823e0ca61ee8cec818733bc1978d0923d2047c67681d1095a0ca4680832f1a1200bc0148009092a038c07280c319e601b404780bb021200dc01a80c50fa61fd44528e390d8a33d433c913a895b12b467f8495006e44ba256c3291a020cbc684802f0052002424a80e301ca030c679806d023e33b40478123017600dc31d851319de07443e988a505aa19e43624329865e342401780290012125407180e5018633cc036811f19da023c05d8109006a143c2568cff0c7633bc0e880c50fa638e43fa88a51a0e33d45f983290d8912b624a8123024200dc5a386571f8612b232bc32f1a12143c01780290012125407180e5018633cc036811f19da023c05d855f1a0e07742e28c2901890cbe01780290012125407180e50cae33ec0618cf300da047c676808f0246048405d8109006e00d45a387710e42341c0ee865d1a02143492e85c5018a1f4c3ea88290fea228c80c888117e6178c1e8855f0cc20af467a8e39217a18cc1bd86dd08621b7c219832f064633da330c6790c32134c905845d19fd197634682d489930e4467c4495818633cc264849519ea1404036811f19da023c05d866119fe14742908d071a0234240ee85c50cf61f54440865c8cc3030c67984c9092a33d4280806d023e33b404780bb0cc2342428f8d071a0207742e287cc8cc3140408f8ced0176341c31d81dd1c71132688a8bf901e2443a24ad1350a02030c679806d023e33b404780bb004203143e9904f0faa1fd480c904d1102132468486610a3a145c67f8d030c7645dc28080cf092a233425a8bf92362022a330c11f19da023c05d8501018633cc03680c50fea042401a8d010cc20af41e88bf31a0d19866808501011e02ec03687d5110219e432e85c51a0d197628084d08993140408480350a42147c67f8d071a0217145f9845d0991195e0618cf300da047c676808f024202ec08480350812076c32b86590cc21fd434785010a42147c3ea8cff1a0e340444085c517e611741e9865d09a51a3e33087f50cae196408f8ced03b610240618cf3011e048c09080bb006a2d1c34786330caa33fc3a18cf50c9219e43488d071a0214442e286bc8e87076c05d8109006e081c1e98e391b4a06b4285880f0b6e340482884e30cf20a8a347c6570cb2047c676808f0176076c0618cf300da00dc09081230e861f5444086610fea10240848035168e341c3cc8d010b8a2fcc1e98cf50c921a3c33c872109a6117467f857d24151e6667682d500da19e4348899b19e91d0e5a38d070a22143467f8d012416306c40546618cae196408f8ced03b6030c679806d011e048c09080bb006e03146838b470a2233fc32a92ec8cb300a4017800901ca426c071851b1a05195e08f8ced03b610240618cf3024202ec0848029005e00d40048d090cae039484d80e31a06146428b8cff1a0e340431d85c50cb2231c43e8f1b11ca197633c864919e9196684d8d031a0e145c68085c50fea06a232bcd09023e33b40ed80c319e601b404780bb0cb247a4062904f1146413432b855f0cba33fc31d8f1d093519762af811f19da076c01b85771a0e3414601915b1a05)) (q (ReplayFast.packedGroup 6 0x2489a8877209e42cc3d990630abe021412d816d06fe192e0b28cea8bc712dc8d24535a3b633ba256c16d02c511be28284af21d1065e67f8cf3032e33c42378d0922ea485a0cbc2ed00de426c2808011001245e4684851f1a02341c049845d032e11843e98877209e40643d9904d092646bc1bd868f22c111be176851f1a02341c0cb8093213614048198bf900863b0c230c1d719dd0e3e0ba91b4871709cc67887bb10621ecc40c838f19f60e2c675839308c10e560ea8cee87171ecc40c838f19f609cc67887bb106240d40678b4703be11841bd83950716054c2af8565231911867c48cf50c7a33ba1c7c0cd04e633c40728009071e09bc7c481fd1ea233d2191c0e501050a3623192250a6a1b842308d08850f12e425f8cff1f6a33f2140c6130c6106b628d86ef0d8633dc9128cf919de06b4066810317f201a413e8cf305da0a24678828d1a0a05fc1408287010a1b743d986791032481c67a90ad1a020424683428d82062fe4678804305da033467792250dde146c0088009168e1d640fb843d19fe0a34191863301061b7433b87b30cf2184c40c82d3240e33ac67a88f7215a024c680443d8c9a3ecc23086dd0cee11bc34e863086471d641769225002200245a3828d0c66124436e86770c260b4c675817511ee424c00789b485a706340b281630ae615e4649428d83fe0bb491280110012097481787b3212605b40ba91db19d60e440b28cfb0abe075401742878c9a33fc31981ad02062fe43618cf70a3633e413e8cf305021ef40fbd1031a0d06b667c903b0d8633dc67c8cef244a1bbc004806d05da0a4c1448bf919e207fc0d68d0502fe455c849837b0f661ee440c902f1002097414682870c6633ec7a88d0719ea04243168d00835b010c1768cef244a1bbc28d85430bca341c0eb81ad126633aa0d6c6ef0a3601b40088009168e01cc0c6816302ca07dc1c6857319ea192c18581ac850f05fc143428da44a0c3c67d828783aa10d42f781f8850312fc25c8cfd19fe19347d9427b8c66139433441f78122004400481631a0e0dec88181d720c906e62318460835b1b7494f80e2824b3fcc676410983ae4972061c43503f100a608281f68023004467f91ad0052341a05dd1fb016f1e0c9644029805201c689f8cf2805301c467b801119fe02dc684863b0212030c6758009005202ec092837b06fe450c67d4109802233fc0618ceb02120bfc1818cf519f60dfc32b8eae805300a40d98cec8177004467f80b71a1218ec0618ceb03c2159c05d802e816f01c467b8305016e06b467740b7805233b401b80350122024c67a80b71a0106b60388cf7060a19640618ceb03c2004467f85670176042443581751e8e0a345fc407180e2485a094c6911ee9049e31d802e80e348940618ceb03c2004467f8567005233b405d8037006a00bc31d8d0900e202440498cf51a020c2c05bc51f0d220af40dc84e280e3030c67580bb03c2004467f85670212491c435402f90de3c7c24d4029816e049c68480c319d6023c0088cff017600a40178009060a196409480e300e204145fc8cef1a0605d42828db11a0d04a60938d09018633ac0ec808f002233fc03580bb0a02147c28d87d51a02341c6818871025102de0938d09018633ac0ec808f002233fc03580bb19ee48940d687d510e202dc28f851b1a02341c681812988ba159c0cb8492816f33dc91280c319d6076405d808f00d606b43ea88a72112414489f8cf3025233e41bf8cfb06f602dc683827b19ea44fc6798207002233fc0618ceb0ace049c68481d9017600dc0048b470ede178c2db85c51a02138c33c868905460f44218843d0ed109ee0088cff018633ac0938d0919ee341c2b3922503b202ec047806b035a1f5445380370bc616dc2e28d010d22138a0d6c011235a33fa094c01119fe46b467b9225018633ac0ec808f002233fc05d81092452417205bd225024e342489f8cf3018633ac0ec801119fe02ec084803701c20c3c1858cfb19ea0f4c14380b7035a142c2db8d010dae138a093d13f19e6030c67581d9002233fc05d863b0a26049c13d8cf7244a04a41bf865f19f509ee093801119fe44fc67980c319d60bfc1818cf519f6081c1bf87b11a0d049e0088cff227e33cc31d80c319d60424014802f0012049c13d80e52136489409280e31a0633dc1bf851719f633e46838d01088243e4471427b802233fc289913f19e618ec0618ceb03b2023c03580bb0fa61f5480c8871025209ec67b84ad00f62fe400c80070936052c818427b818633ac89f8cf319f2004467f851303b202ec047806b0fa6406431d828125e633c2094c01119fe144c0618ceb03b202ec047913f19e618ec7e24127802233fc289913f19e618ec0618ceb03b2023c05d837b1f8a04960088cff018633ac0848029005e0024072909b01c6340c28b8d0717fa340205bc0c319d6023c0ec8109017601ac3cf4011824e1af40618ceb065e00dc01780290042030c675812506fe33ec05d81270c6602dc32f837b001233e40088cf7088210c46e088df1a06426c0358e3919ea47ec6768129011e155c7ed87d303fe229467882d3094900460618ceb222a2fe409386330176042401b922500221484677817510263f1c13d40118176489405b81270c6638e467a80c319d604941bf8cfb0cbe0dec684832322ca0044047843322f9) (q (ReplayFast.packedGroup 6 0x157c8c48cfe802344545fc8045000e039488a8bf90022002429a807e803301c40018ceb19f6077c00380e5222a20345fc4013800633ac88a81548007001c072911517f201a4008800900ee157c00981051a0633bc0018867024a00648ed817f071e33e46828cf3072215dc67d8cff03aa0be425b882a824b001c8f38012819317ac2f0401980260c1c001889f000e004c67781051a0601dc2af801919fe15dc6828d0703ae300a00cc00310ce001c0098cef020a340c03b855f01ca44545fc84b70a0a26bc75b84991a1234043198f8119ea0bcc89387ce8007004c18387b3000e004c67781051a0601dc2af80e5222a2fe400c8d050aee33fc68384b70a0a075c042800302da0be467c83e319f5006626091d8802701dc88a8bf919ee004c67f85770af615f46828d0700321ecc44180c91a06141c26085e7028e0a3467e40c9800e039406480c7222a2fe40088b4719de05fc042909300fe0a1c678803d09423fea00cc89f00ee004c67f8d070aee341467b812519e60bb488a8bf90abe001c072806919de075c2f481091a0217842ef85150b6e34248ee86d31fa5004e67b812519e60bb403b855f024e1ecc433902f0026055c197825d0032125a0abd115020e001a009c1270f6633dc0928cf305da01dc2af911517f212dc681832f0026341a093ccf7024a33cc03b855f1a0e0bb428884610007001c072911517f201a4017832f1a0612dc001412580220024092919d02c5000e85980030bc5049603b8007019a2d1c0af812519fe15ec2be82110ca609ba092c16d000e039488a8bf9024a1ecc84991ce824b01dc0b68cf70abe001c072911517f2219c67c8189031a09cc0838eb71a0a33c4680909304f60e2a009c51110ce001c072911517f201a424d801308c221da03bc011001205ac8de812500ee33fc0039115024e0cbc0834127824a33dc176911517f201dc67f8011001205ac0b28157000e039489b85f4824b0044004816b024a132467d4125800e0044004816b02ca05b41bd80e5222a2fe40928cf305f2455c9214125802200248ce816a80ef0044004816520460044004816b02ca055c0b6837b000e0394067911517f22d1c03b8d03020a33bc0cf8cf707260e441cb838d19e633ec4bb82ed03aa18cc35c40779a0a0044004816b02ca055c1bd800701ca033c88a8bf9168e130403b8cf719de067c13b8391072e0e346798cfb12ee0be40ea86330cc101de88a8525000e0c440834007a26a049468181f7024e33fc887913f19e60bb488a8bf9244a001c67e8045097a3b0c8ae80930c66489a003c12719fe118c0d68cf501320494681812719fe01dc8878009000e129c91080e3094a33ec1858262800f049468181f7024e33fc887913f19e64894290851d1a1234043708093040e12a4319800722ca33ea103c55f221e44fc67982ed244a44545fc806903ee049c67f851d1a02024c3ea88c9114e049468185211a121b8480882bf1a0e03840d68cf5168e300c3608d050cf215c42ba8fc8835b049468181f7024e33fc887913f19e60bb488a8bf9244a01a40488e3924d2413c31988a50f6e051c67e846323ba4bb46808d090cf61b843604147808a12f48d24125835a049c67f851900ee44545fc910f227e33cc912800904c20e549108cf5024a18cc7da8cfd008a081c43d87b720c601fc0a390bc840f049c67f8519024a18cc253845506523404684800900ee09841ca922119ea19ec0fb84ce824b0ca46808d09024e33fc28c800900ee09841ca922119ea19ec89f8cf3040e07dc88782ed00223694407905110f20a8c1e884d10b6e068c092426186523404049812719fe14640fb8077221e44fc67982ed244a00241ee8e39000e09821eed10f227e33cc176922506523404049911517f201a40fb812719fe14641ee86331f6a3dcc1438cfd1a0a01142bb92372061001e0fb910f227e33cc176911517f24894034801100123f6c7e2800706f60dfc81884ad19d50e561ca8cfa8653049c67f91dd0c6634241948cfb024e33fc7df81f7221e489489f8cf305da157c00a8ceb0af611ac28c911517f22d1c47c84871026228c4964487802200240b68163071a33e2194c12719fe11ac28c81f700ee44545fc910f227e33cc9128009244233d47d691dd0c6613946d291f319fa40bc02287b31d3612fc68285770929065e326924e824f0044004819701820ca4093855f02ca055c0b5414786f60044004816d028e437a0cbd135227e33cc0cb8d03065e443c176911517f2489400880090652049c2af816b02ca0dec0b686b8865f18ec1974127824e142c2438d00824f065c681910f227e33cc1769225024e0cba243c1971a0644545fc8487096645c2243c1971a06443c89f8cf305da44545fc9225123e0cba194c1971a060ca4197c1ad1a110ca6887913f19e633ac17692250a2648a40934197890e443c89f8cf305da44545fc9225001245d40cb84b70a0a34241948cf501320c2c071807319d60cbc481806910ee413c76190b30f66418c00380850296096a194d13f19e644545fc910f22ea342424381970cae33ec187864b065e33ac8a780970651192e89f8cf3040e0244282911517f212dc88782ed244a01a4008800910ee413c85987b320c6157c042825b02da052c3254657a27e33cc10380910a0a44545fc84b7221e0bb491280690022) (ReplayFast.packedGroup 6 0x23043fa82c10cfd33e63958d8899ef1cac3fa46959d62387c64e46218d421884154869499eb0fe415590cc99e705c43de4cf1936a461c8b54cef811e42d2676c0f100d20bc4289903099d7039c48f4cc58196037c2a14cbda012464c6eb4c9d808203bc0bd807e99270244175904e98e304142a1407b9eca3b4c7af8f5700f63bfa1d3c41d074e053a637c3a923f930be05886ad198530a6292879a983b1d048a54c1b8da6460260ac065223d304604785c50a1a35e2417c0f5063e20bc0fc4c0b908a0f6a601c40b1e952ff61a392b285eb0be417a8eea97f30bac8514bf38e321c4c38f9230968f04849044adb8da6487a41bcdcf106d09860e8826090531b0c414465783a2195a4ecc50b268109660828258936b141456d438b8efe0e2a4d7c18f1c99004e082801293370f0485b499981a240822fec5a50bf925de0738f4e92bf00fc7bb417382e63ae2499c69b1d4d24b63c0863c922f1cfc8ac41bb83ca06ea481c3fb1ba123961ac8d1091c71a6c66248e18e5a351a46dc02118211e7e3938da68cfb1e7c33e48d786ae3602466c78f23411a667df848909f5178e34986990a42245a237c0611ff5098607481f483b307647b041ef87f6101c6f7407380e60264104811700c200ec1848fdf03d2465c1f290e504c2059203dc07b03de353203dc1ff00f640bc3d980490bc632ec7bf82911e6107be0ff807b102e21c431d846f1e9a07bc2758f5c83df07fc03d88170c76235c831882d11160bec289845d119a3cc407c8c0b22163f6c0f78ea491af07fc03d881710e218ec04680931a9a3d742748f5f08de13ac7a648cd8c764bcc40b8871119a0a4465d48c9991a31ec60990a11959110e0f39220887f10fc2218768918f0c2c3489196914f03ac90148a383c64a4244ad33b1ea921be18b86b70dc921b618885250dd520c62e781c109f520ae205880c9053433c00e481b875e053a183c14b060d2066200867a902708247ba426d84da0862406c3491fd905ae0b283b902d5202e134826b0db91fd6922874c8fd305b42ef47e7895e1f3a0a4c149028a1e5a3eac725265115362ca854c8fa70e0c4628f8a8f171e2c8d947cf8c0a18fa137c26f1f120fb23e6c48500be13ea3e5c6a909b2120427e47bd811a01a40738d7684b3146c91d415381ce00fc03f87b3206a219c046806903c214444d885672062005c0a9825909351eee26e875f0d321c6c2e447b18e8237123cfc79f0b22257a3cfc9d50b2a2b2a3ccc06309091d0e1598218861b3a2c7148175190109be186826e8d970eb48aa4271883a09c2364c34d1b791b163d58d8e8d871a7c97246c18832053a35ec4090ef50a0634e828088fb012c23e8f3b01411ae611288af106a41e4314468f824e1c6c8df467b8676114a334c17502ee304a330c1d303e9197e0ba89988cb305f4911465782f63af22b6c3470ad9192e3c483fd1b4518f639e85f58db21dca003c50f000d17862028c9e8bbf018c65484848bbb458c252457d827a04d4245457580c644922b8c5110bd2158424988950b3d14d639e877689a343ac3bb44c98a1a17a42ee44ad8a1a48d2253d1831d6d126614c8dd6823b047464e44978cfe4a1c1ea449587863922243d1b70496055a230c69f26a1112e01c82b505760c2c16b43e389ba45021eec04b01d248aa1e8c18f21dd0e561e08a6e871f1a8415583f905c9092609e824887171b1c3ba437f8d961b22197c403194a0dda194c3fd23990c1e3a881810f5a23ca151c6ad03590a36201823d1ef909c61fe834d1d920e9c138844a8493092437c42878ebe1d9c225427b86aa385a13bc78f24ed09ce30c86130ced098e3c490611aad098630f8d908423023417582c32021081e3028ed083ef0bcc71c41799ec605e20d6c7271c7d062635886e282af1aac31841558d5e3aaa093c4dd2289049634f86ad003903063568c148173141c0f1887680ef0dfc47087e71ef101c63548c9e8033079c0e24013860a1bdc1a0401181ee454a004c3fd1d95001e22c922e800701c467c800305da0a3c67b4003802644540088d0119de46b467f800319d62fe40048cf3000e1ecc81a902f1f7e47742af86332392236a008c50d1a0d001e677800919e6000c675911517f205d405c8007020e01dc00991ad19fe039403f8011000a33f47da84890c66157c4098fc711b500268e7800319d644545fc8175017233dc03b800701ca033400490930f661eec40c8831018233d431e801919f5030603b8013235a33fc3298f888173004c8f3800680ef004c1bd807719e647840018ceb000e44545fc8d03020a33bc46b8cf680ef0dec8d68cff0182000c675800701ca44545fc914919e247846818cef02ea424c3d9903502a6157c81e4013802601c200cc2011ea1004e0018ceb222a2fe409387b91002004c2198cef03a6417a009d11517f200240928cf103fe001c07280cd0032049c3d9902f04b60dec009881900ee33dc7a88cf504ba000c67580b923f639ac0ec8cec824f0494678911517f2010c0018ceb000e0394923807e824b0a2467c40b9800633ac00380e5222a2fe4048808f017233d46768c1d0fd101de00c800319d6001c072911517f233bc0e987e919f20dec22080770122023c8c24077800633ac0038cef03a6041468180e5019e44545fc806910ee40c43d98005008a02144358cfd096e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191410d8a6f0b590eb61d68c2e8c5338ec50584dd23aa1a7c8718c1b159649cc5698a370c0a0d1c11289110c521514457883111a214947c6479f8baa1cdc0d6914b081234543578c3915a21df4541896b0e4638ec505879f15aa181c14c8497068e234c51b479f92d21e7c36a8b1887971cdc3be855325b20f2c85491e50dba1934783492784364a0a48ad28f122919163be87230aa6475496c90a91d4e30e465586dd0c9a19144ee49118c0a1cc46c348fd8342235e26e85cc91a7452c93988d312d2452c947893691a713440f385ff09ce17322eac5d515b122463568fca8f3f137476591bb0b9a049c38b91fb229517562ea8ad68ef310dc32ac29706220b8a2eacad1150606b42ea865512d21e0c3bc85270b323d1c39f927d25b247943bb8f6f034210240558e0111fa24423bcd28b0f06296c397874b11d6211446084010ef228dc68f8c89199d1de639382a321c6282c56a8299197a3a6c56946558baa06b45418655041a149c7a391e506921cbc20581a120d919564b485d5035a2a0c56889270ebe066c3b0875d15522b3c3bc8a5b13b6234c395872d15a62b2c2a98a0711ae128401d80af0caa28dc890812b0165195650384a111ae1d041a683ab0f3e330432a85b51f7622441c8877a91a71de452d874b11ea217c46983ab13aa07c416c828d14151af621b86af0d79249e49385890a4e16642a9873f1a363a8a493caa9159e1de452d87410eee102461389d50756234e51b8347224231f4112812b23e2282a3bcc3491f22102c47588f111ea468c42287ab10be17c41ea84371f1a0a5c18882e3141517564b48ad1035a1e0494785d5119a1e6c29b8d911ede38cc46888d30e2e1ca439f8779118223b48dd85c90d5e1d2c2658031124d36464b488cd0f02149429b86e31c664a8a2eac1ad15062aa46c887c70ba93646394872b0e5a48448a58ad315961abc20486d30aa64b5456a45d592d24a3c2f285b70e9623ac42285d51b22296a2eac3491806102c3d78e63022206a43f785d49e9f154c6cb4f4b92d24a3c6c8c7411b213d1e2c485270b32346c6e14ed592d21cf44968f6e922b25a461c89151955311610d8c449b2348448a5830f126f10bc61e48b38802478a411c839116647ba0d6c8230cea06b2411c1ad0d4a1dfc5688ad91046244e5058f9d24e628da411c1ad0e171dfc71d870d066a369c17182090e161ea615e8f7506121dd2385c77f1c761c34363877287731dfc6c843a78c3224da164c53b0efe1ea20d6c1ad07722a0c56883a7146e32fc50590e1044a0d1c2008c9f0e6a2b5414c92af1046211c16491190622244a1d3cacd077e0ff41d3814f14b6102465f8a0b21c20d244ad8ed515962b542a3870a8e6b100476a470b8e6a181c14c870a997f1ab465f43b9835a1df43918a8315ae2b441dc8a37068e38ec5058225264e06921dccaa90efa2a0c56682a314160c6c505877d0ba62b3c2f084050d3e2b5414c8f7114b60d348fb83ad077247f48aa85a3026a3cee13a87b09e3f1a7c60d4e3f8e461df471d48278d3e49ca3cbc827250506b60d68acd15a22b643cb8a371f3a2b74644ca0b04360cc46d347978f062a0c56c8ad10546282c3cb840919111e5e1fe83a714b61e0c3cb8e3f15a91e5e1a486070532125c1ea85d30d5e211c56790ab0f2e151c5654f1d907222fc506481b883a206a644c3fd191124562108af31cf509c63a0827086c7086c1ca41ad959a2a0c56b8ad115b22aa42e98acf0f020d8c56a81ad14160c6c14c8143122a28dc10d84051efa30be7b88a5a835b2b545418ad10d5a06b40588407146e0d1c959821b1b4e0b9419282bd004600e42428c2e86c71e0434f9273146e2b74112821b1416369c058840706220b9414b8f7114b63c7485592e9159610241b14f1d8d5e1b4c3fa872b15a53c6e35680b105c922ee9a38e7f1b4e04146634827904e22d23cbc3490e5e22ea0d2c66d15a5068e0d181a50f2d323e3c08c910d5e323c2ff47cd8f9a3f5a768c8d11b353b2e38d87150b921a349084cdf884e337a764c7210cb725a432d4ec38da63a021aec96906b9019e4b4823300ce187c67f4ebd9c0a366a0aac29702a93ae62d8873f23ca371c9614eaf8d3e3e8c8dd41a7883a069a753c7370efa3a8e6cb84d09d371cf429a877308121abc1ea87070cfd3a2630c8ada9cd71d7c964429f80920b14100809f20f60a7a660c969027a3302732c11702c9334e66981649cb316b47db48cf8c16233a675c2fb19d50c1e2ca83069c9b086c69d4e3f8d3e470a71cc78f0802114a3c6c6a50f19388e3588d9a9b7f0fec6df4e1f8a0a124a70bc2890df1383e27385c89bf70a3c6d34df98816383c7c54def8efe1a949394dbd8e5636f26e8c3351b4d36f635887f49b6f1d3447588351b63393c7f84dad8622369e20380b10d5a0b9a6d2c7811bf5326e07780f11935368e7518e4a94af0d3c52b4d918d4e06b26c7c71f0ab60acc1f94d8980c636b26c0c72107d611126bcce33029d35de1e3867a9aaf09d48434d1186122fca684cdf9086d341e6958caa9a0b1acc29486e293bb0e748e3484d93ba284a2fcc75d0bf1209e41382c88863322c21847f191f62ae2003c879000d10566c88e228357076c20a83d3109a1fc40d54d038a8e2ab2680c7811c8d33fe390855b8ab6156401d4cfda08a21a267dc74d11d6) (ReplayFast.packedGroup 6 0x2a5c2e98a94a0a31cbc3a588f10f56323a2e0c349132a0a641ed85c11559411653189c514a629744fb4ac195822c5c4158a988e0b1d2461a872f0e9623d442f88e9107a23c43d590410e0a2bf455a89e515ce20345475041940a27f4507882b13711c1614c8a810e0a2a22819cd6b1ac60a647f6ca870ba62a22384c14b0e123fb249bc42b085224da7ffc42b0a69340e6818aaa96330f045698b189ec3099c8194e0994d228bc4fb9001149d183e1a48ffe825b278c1a2897f0e5e3d846678c410e9e013447588e9107a3c64572812d02963fb41c381ff05f2097440787950c1e152446e4b19963200d41ae4a518f0638224fcca7d003a27e414c8a50a07b1e041dd8fc5925a3f12454c19d1152482281dca1b132a2a42194c24302760ca2819c2a7043126264c48ae8a063298c2cd89c4a047298c2c68a5e9c87390c22750218a3610c2808d14d234e42aa539c72d0e5e29ca454c19f022e0672158c755115206bc15880e294f31cbc3958a788d2b171434a50099e9e13427fdca8b1feb29945828a15132a2ac2538c72b14e13f2e88389e091472c7c121823311453f262aa857e823b10145918377027a04742bf4b238e3e15fa58fc40522be0de409e8ad2958b33041bb48a3880a330456983748a2b14544514aa18ce20692538c72d0e5e29c253dc2411b4d28b65918a7b145a2a846b88ac4958709141ca4a9b87f629de39286a921a9289600e8b1f158629dc5128d7115353f1633d8cfe9f8716445714d7185323faa0d6c781249606b2245c3c10e4e0d3c7e08ddb0466090c099848b1ae11ebe0b787ae9c4f37b471347d5880e1f527ddc05d00c20732368c42d0da23a127d5c5891bd63e8e57f859715ad3e863c78fa09f1f09147be4f8195fe166c4f34247848e08d401d4f798b2e2bfa7bbccc118dd3dd6542858d1511245e65d8dd302f63a92364c9170c2a1b227b7c53f0a72038a7b2c741085e1dda78fcf1f15c53d86572859513c527be3578e848d2f0fd420b89ee85730ae434b44259eaa0e8a211c423084a038a7aac34d0722059408b83749ea3118c6c94f47937e165451c43b18762069a78fc59513c13c6e2138dbe9e1710246df4f0791ca3712032c53b1b4e03049a3806521f535c608e8d7094eb155453a4da182de3682761c23d1b4d3a9e10d8dac8b0347942a9858122d93a8e09c83c1033116062da8dc70b0a160425091dc9cd3068420391689c9b071c0dd819883d707ac07147d980861f621e5c3cb230117062e091909c6722b445b8a0c9c1335dc67f4333864a0ccc0714e01868e30da083c107184d107620e927b184d37466cc914a8beb1cfc2fa4dc19b323e3a436c86d268d326614c86b11bae32646cd42c98e6e1df468a8c39059213426d4cc3b1d3934062168d00901b102c0f88ff51019364626e8f1e9b1f3e7c80a877a841f083c5214d87880e3c6a6bdc0b309a200643bb4d7986361fd268fcdc7038d275e50385fe9223079c2ff868189e649d21c5c1e7038d0b2606f86dc834b0694164838b07e30f246dc438b87160694164878310521c346cf438b834a0b246d4841904ee0f1c2d88ee485930fc433a868107e20694164838b0a4d1a063408ad115b206941f88911146e275c52d8d1f199e282c489c21b1ba11a0634083f10e46244a68ec77f23bd25a64b48d8e99ff25a46bc4ca592d233fa2adc9690ab510564b4841488df25a423745e392d2178a221c96908850cbe4b4832e890f25a4243411d92d20472245c969091529d64b48a748afb25a42be437f92d20dfa644c969208131ce4b491b8805325a40144c4992d246da61ec9691edd30be4b48c48864f25a41934c2792d238ca58cc9691e151b3e4b486ce920725a44814af392d235ea127c969049d1b264b486c895a725a46524a0792d22bca4eec96918e502a64b480a892d725a46e0493792d24922499c9691cd1245e4b48faa81c725a4071403b92d200ea1c5c9690d4a1cfc68e89170efe0fec414924b0e261c3c7048d3501c614fc055900b09f611942718485071624cc1f48d88922706943bf8828922337bc1f848bb850a1bfa340c78b07e32aa434081a507e220c6391877d10510fc60d283fb159e2b4456c8831117628dc7ce8a0b07e2234e05881b7039122ee6fa81a490632b5c56c8acf0b3227540f8875111d623d4457885f05b2282c058883115aa3b0c1c78e4d15a520c6962928308ee086c45d46819062069456887810d0120c64b48ad715a22b640d283fb0f0225ac4188a371f3a2b74505821b219e02c43568da70e260e3c172831105fe0ccc69a8ad51b7a038c4968ad290632b443c081a50e4e0f8a3cfc6ad21a91a0639183e28c8b10ac65546298c3e37da1d0cd951bda0e822eac96918790f8e86786c3113506960d28675034a2b4456c86a50efe1c2c48943098d4a1b1c26e83e308c20ae438a830907150f2e7df8662875b10043bf86c723be1c34645436f8d0248420d6c553229a365c87641a5950606b42ea8ad1075a245465f8a0b15ae1cd456a829906de28dc1a38225255e230c6eb81a486df32fc505873515aa0a64200877d077e09c47db814f14b6102420f834907960f542d6884706de29ba1d6cad10baa2a0c0d6879f15ae2aa43be87231c76282c18d862915aa0eb451b82250f2d0eb63be87231c76282c14c8aa915ae0c6c1d68fb70f2e)) (q (ReplayFast.packedGroup 6 0x1d2433b412d94fa3e4447a885f11d220f447887ab0e5e1d242d8812d023a052442889e302961534415828905260a3c13e8a970cee05a41158b0d142e2a3416c831b0df23c4461d422b941629dc245416986c20afc35590af052e08ac0b3816923fe34ac090803501ba1922115ce251c8238c462381ff05da08ac0788805101240bc416825d19f20c82515ca0f0922285a0a4c671025a052408e872714fa3e444748fe9107a23ac422872f0d4a2a847089041132a2a2c5468a851456272a0a4c3b9025b29f43a483cf168e30cc7c888f10f561cbc61781490cce04b4505c60b1c461ac45058d47141d052661987490cee06945638633005a41440a44c2f8e920f3c5a38c331f2223c445e872f185e199c1208253025b04b45204c338e9216c44f3854d15d130be3a483cf1f2223ac46088af0d822b1a5a3ca7d0ce21d241e78ac71f2223a441e88eb118221143978ac5113641044ca8f9d14612b1e3a485b113c215345714ac5957e181c3048d7288e31d4447588c1157e181c6b98f9d043611dc23889f690a32ba45728e2319f236f44288a0e93c7278c4f38e2319f236f44dc8851852e0c444284ac19c2e376a52bca9114ae2bd254bc40307ee27f45488e23151929f652987490b6229f408e83cf13a215345554a7d9556274452a874b11e222f453e8a9595662adc3988aa894fb19c43a588e91fd220f45588ab3155228ae30384911a8e1c24408c6af081220422a6ca2b1e661532428c23d10a128ae2a68f11122d21ee43d874a944b289451547e788ee11c232accf90caa36f216fc2df05ce3e2478b42dd9b62290a129c60b19f21ac46de82970c820c4416e82531e2d1c6e35887e70311107620c841c8193141c06444738e3611ca528c0f714a1295e1fd8a5684e31e0c1384a738f023d921f2c3e51a2114861cd8b46822b045478a42638766098a108c0eb042110f6290843c94c7044484641fb81de07ea48fc1dd1dad13260eb84c88cbb03d485c401183ae0042064c1d70191005617c801488e711cc32e42fb85f6247a528c1d71f0916562ca8a1c890f259424348cf9b9e30ba398c731119d093e1278b1e944b37e454f4a0d9e22347a4fcc75110f723ac46088af0d83181c96292830c1311dc10d84719b0e11c473f447988f2182431345959416165c50943879e22059c1a991c086d727442ce8aa8860f2bf453489e503e20c1a172c9cb0b2a2a1208ec11d047a0b94194cdfb1f8102b635680ad18650c96133821885cb0474166c23d1bf608f4724835105990af617382bd05c90b366c38da7057b0c9415e41eb8ede07aa08ec6670cd60dac1d5838707fa4a5481e836b070e21ec1b58387023a0e5410d813907fa007494a8329163206947bc82cc870f0dac08e838714e61b043a588eb115e21146fa8a2d080a04e41ca821b038e4a0c0d08a7d154a300c56346c18f8e122e00e8f9313bd0e1e1b5811d09163eac4ef436b86d60d343a283a904d60e7c1d181e90d820d341d48727004e0e1a4f5c2851c710dae08e874906d60ff41dd92951b7240f40a78421202a3e044f388a3006e058c4f585af1e4627e42a68ae893d71cf42aa84a10b0d0dae08e836b13d61d242c149eb931200744efcab714d62c4450d8d7115210dae4ef8405229a1e0439e872721aa0dac48884d093bf1d240d2811d221228942c08dd4924f16744f3488d8c3637da43dc3fd07821d242d5813913d5127e4938394823b127c08e83a904d60eac1a687058e7a10be1cf842f07461b062028f54893f1c9c08e834d004e0ea41c3c4052036228a08ec73d070e0ff41dd92950f0604741948d77163233fc30d86d9093e198c13a8394823b04741c383bb252a0ff43a4903d0b66069488486c1114613642ac85c88d830eec1fe86c1029e405481e90331e450e1e1c3834f1be604741c3801d069e1cf41fb878118d642fc7ff8749140e16c430043878e7a0e1c382878110f6452c26881e70b961c7c6f9487b880a37cc09c81c706a63742382c387023a0f043a486eb8b5604e41ca828b033d0e1e08e8749070e160e2d88dea88f723d442f88f10f563e921c3c1a50c6644240a48a690e5e1d2c47888e90f5620f41c3852b156a3e3482043879582277a0a4c5830b6e0524531852b14a6200c18d89f682931cbc3a588eb11e223a445788c10f5620f46828a51232a2afc962847b08f21c148209191141a087c26686b510f621f4831888d04ba14ac3758f8d063a2aac54089d112ba05241a4838694a32ac450a872f0e9623c43d58d711f1a14ac54b4583a06635b46b5872f0e9623ac47a88451182217c2c18d630b822a044e5867b94ba2a222c1cab11fd62a5208ec11d0782122c2c183fd252a1e0c2fa8a50891742fc2454583823a215c08e83c1034a160c2028139072a4a5c10d88a3059b0b342c7c4d922d90b3681981cd1ada35ac04e872f059a36143a545838e9208346e18e2f0b2e3494205872f14262be463684bb0b1d047608e83fd07761b043c1814f0bea19ec20e411d823a00741b5c3f7069e1e047ff90bf0e7a31ac4eb411d8e4e04743c0914d21da10144888768823b1cf43a485b5080a406c08e88a309423f2208ec40520361cf4144827d06d600e4250811c86d7101480d873d06d61c6c38f83771982363c10c436b880a406c39e8ac506d6347c2c14ac5880a1c9c6bf8ac4952b) (q (ReplayFast.packedGroup 6 0x103e016807502da089c1dcc72f0e9a23ac4608ac511360b765188d7113e5089e3978abf1ae601443a688eb1182465430388e9107a211441a83451fe208844be8f19044e15242a59100829b103c0a6838481a7031c0698340805b00b4555872f0ce223ec3a588f1117a199c54a402d80ea1cbc38482dd080a071c0d091f1156223ec016874b15020ee4475834918150b7603a88fb0e5e1c248f8874b11d620d416e47098e5e04ac09c8caf1469167688e87d686d72b0c03a41778e5e1d2c47588af093d01d60bb897100e9087e521812b195d05de10f81771389087e03a859d14b605de0bb821f00ea16241b58deb0e5e1d3447588450e92441400e8995139505de03a859b043e16241b581771bd61a9a360c11d07151a9e00e8a888a9b1cbc3a688eb106a3fc482b88e9107a0d1478c86ba843f1a9c2a68727043d1a9e62580748a9b153435346bb809a1d3447588c10c0e4654636822111ba043c22d90ff24451a9e35389be8c131d3447588c10c11153635d87250d56101c03a872f0e9a23ac41a90d50b3615320bbc72f0e9a23a441e834908160e140bb901e8d771cbc3a688eb11821a9c51f86098c0e31b43048f9a8d4f1cbc6db454d9b6228f21b5c36b00e90ca6207902a84a716d42bf4145a68e2bcc060412d90da369a03ac12d14d2094c03a81450652047435d4329825a094c353812d028a101403a823d0652097e6b680b10d5a4b640568f4f189d094e6f7814580ea097c0a2854d04a50516096814504be1a9e3a888f510be18468228a6a84bf19c4129c12d06420516203814504a61c9435590d484a704b40b4c9f914c9051609681450ea223ac20382bf0e920f3c0b4862504821aac33382df0b6a0c44769829104f232ec77f804303fe08b4402902f04be13143958ccc82d3230445786c114c90516529812d84a605a40a28075025a184408e86bb0e5e1d2c47a885f13ca28645888a5d15f91846096825302d20514397874b11ea217c4758845106a01d45218d0b143234346fc8b0508e2153633386ba88e30074547412d825a047403a825302d2051435d823d080e1cbc3a588f510be23ac42286ad1b4e33641888329139a184454c4329847a0ca2096c16902590d967f38cca84a705a455a41459bde051439781690e9623d442f88eb108a20d4521834506ca2ad450c8d0d1bf22c1439286a31c222a3a0a2c3351d86101c39781690e9623ac41a87491486342c10d866b028905a603a816908e2094c353811d0a9a1cbc3a588eb108a1c22353c1690cce1a9c129872f08e21d2c475884500ea1c2635d801d0716277c40a8cbd099645b481946a784a605a43a483cf080e1aac120866705be0c44397874b11ea217c47582bf106a1c9431290d50b6a3b4c148827919763bfc02181ff045a201c3da87490b6a3b4c021872f0876326c64e807f1fe207c451e42538e5e11c43a588eb02d201d4129811d0a9a1a9c35dd0ab2022146c3cd46a791820074321ca05156e2acc24c8a808a9b1d2435590d7048a1014392873f21aa16d42a6828f23ae093c1b98463164515361228da6831314ac0c4425384a61cbc238874b11e21eac475883500ea15348558a05156e28d4357834506ca33ec647860b15651536129872f08e21d2c47588c102d2007450289df1502126423cc6671565094e3a483cf0e5e11c43a588f1117a05a412086670e5e2adc1298ab288e319c40b443b995020a645024307823a052210fc7811c7505161e7814482d301d410f8727023a05a41838f9111d623c442287ab077228547fa8b031516388c1fb9139160d0ee603a821f023a05a4183872f1ae63e4447588f10f5622f44228727080a00b41c581a50e3644e44ef438b942e2654546430795621cbc3a588eb005a096e4608845140a2a0414c919104b617020b4c21f047a100c39383071f2223d442f816913c20e2c3cf8af8871707c46d6843a860f08f43978ab10c0e1d2c47588af11821f9c962421f8e5e01d43a588eb106a211410f82dd060e28fc50a8ff51fe22a2c09583fb003a25ec39f90ab0f02453423d838b12662c1a183c72f0e9623a441e88eb1182211441a88af0abe4b14941822713e626540168a30844f343411342dd956228146868a3484b7132c8b6421f8e5e1d2c475883502d2087a113c051232a181c39783451fe208844be8f1908b6043c3d0879d103e1e942de85bf0062464460182f72101087e6d88a3e82d31cbc43d4145866a1a9c16f4075828a01d45344145828a047453880750e9623d442f8169043e089c50f89ed157610143388b1b05b207c453b8b16844f05140b4811d14e201d43a588e9107a09144f28ab510562a3c1fb86f9025629dc183421f828a05a4122811d14e201d43a588e9107a1aac201872713ca2ad4573882b151e1be409590d5060d05a60a2811d00ea1d24538874b11d23fa441e88f1117a2c144f28ae715aa2c2c24887cf0e12204433b414580ea29a403a8749079e1d242d889e50a9a2b9a096c75111d620d416e4075825a05a408e847102d20474096807507720694538874b11d23fa447888bd11d622bc4e289451292297c5328a6713ee2afc303847911c21244113821f0d76190c12d880f0f2a152c0a2856e82d304b40b4866708e319c403aca5b14be299c03a8a6a864328bc5328f9d13ed05a60968a5f145e299439684708293) (ReplayFast.packedGroup 6 0x475a150c0f105da0c7c41687b720c6396a12fc51918e1096e1fe834d0e8a0e7c20d834d0e8a1092125c3750a420652115c041007e000a0b4c89502d2360c65c421f83fe3dfc81f41cb9a56452a0a1c1431e9906d614c8a1c82ef31c42294169a66612bc6594143997612cc7ab413b9aa61d3208ac8af11824b146f1803081b745b48f284d9036a00ea03ac9d10b362aba016c02d14d2036c03a8857022a036c01686b30276294c52f8a6b13ee1cb418d8dbd0fea333453386af0812369209dc671022b01d406d81150e4e04e420281cd0f3613cc86a4115822a00b4532411580ea036c42b802d064200b4304872d14bd036e06d8075158600b43a48dc301b600b403a875111d620d409d801d022a28bc8388a4e822b00b406d8075027600746b685b70ea223ac422883502da27dc5298a2f149e3824111834720ea0a641ea810d022904ee6b6816d0ce2101c05890c50f9604ec1268239039600ea09dc67114d61d4447a885f11e21eac6d3831110061b9452d85290a5e1ad42958a59129a252c21d84370267075481540db805a1d246e18075005a036c532860706c601f206dc0db005a0c8208ac12f081a167206dc02d02d229945178d6d2046101c56e924b0436097a016c075022a2b0c0a1811501b600b4521813b0c4a04cc397874d11e21eac3388a9b14022a946148f8c8287050c1b581148287050c0168a43022a189455a8a8f02671cbc3a688eb106a342c47a885f108a37e4099414381b6007208ac1150e5e04ec3a688eb108a00b403a8139080a071c0d08c03028637d454f414382761cbc3a688eb108a045403a8139080a071c0d08c03115e036c016889b023a0e547488aa2822b04ec06d802d00ea290c0b6811511362c1208ad0570e5e1d3447a885f11d62114512872f0e9a23ac42288e9107a0d148029057009a3c647ce8221126a28042058c031f160e0c66683851cc60bac15088c5103a181408a8e8c827700b455a41338e5e1d3447a885f11d6211482b8345200a01342058f8b17f210da06dc02d0e5e01d44cd821f23e100b6016854b005a04ec06d825b02660074397874d11d62304422817720760cbc8b684cb2576153209dc02d00ea050c09c84051bea092c2d281cd045604ea125c075005a04cc12d80db028637d4125872f0e9a23ac460884502ee0cbc8b684cb25761b02125c72f0e9a23ac422903a828701d401680db0266215c00e872f0e9a23ac4228177065e47940d08c0313fa2a2c0a18a3081b7092c203807501b604cc016824b080e121c925872f0e9a23ac41a8db1108a47940d08c031461121e53b872f0e9a23ac41a8db118e90cbe6b585d3132a2a1a12dc67100ea00b424581330496096c397874d11d6230442281770ba61dfc2a48a8714221704577425b89160072125c0750e5e1d3447588351b6218244cd8a3e826704cc1b5825a82770f04726413380ea096c397874d11d622bc24f8ab081b7259406d813b0266121c2408b1881b7092c3568377065e1c7406d432f849625941bb832f0e3a30fa12dc02d04b6152e42b807484b701d412d858d02da00742a5872f0e9a23ac46086670c85163612d858d156e195423c458d80ea05b42a5ca35068a1cbc3a688e9107a3c644758835146a2ac480286bb1a15096e338825a8a931cfc804425b8a9200b43978075091600743a688eb04b62ac22a4c671005a01d4397848b0e9a23ac55888c10e920834562448b8b4a4b3a115c5a522da13a42fd417794262654353414d9ebe1bf4798402d80ea05340168589027210140e391ff1d4500b60a68075158608ac0a6840500ea04e40e38def23e200b4397874d11d621140d08c0311e21eac6fa8177145a27fc7118c8f153908ae0a68075158608aa1c5c71d06a60d443188481090600ea115c075005a05344cd801d0e5e1d3447887ab11d621146f7848b02ee04741c58e23142905360a6822b0a910ca65418591150908ae397802d0e9a23ac41a814d00ea05b42a58db105ba179411542dd8e92149a115c22b065224e2115cae90b222b5a0a6c2dd029a00b411586710b191ace2038a768b1b1c94397874d11e222f451c8a37148a1cc452087810e7a38ec1dcc47b13e508ae2a582dd029a1794333872f005a1d3447588351b6223c43d5807502da08ac5058329142d08ae3a688f10f56277c58683fb04550ca6397874d11d220f41a28f1911ea217c47887ab11d620848e882d91b360c6c7c680f70d6a1acc1948ccc85bb152c0a6802d0772163400e82dc8b1b291432a866714810ee60a6854b0c4a1cbc016874d11d6211441a807502da36c400e848b07721536333838a87731cbc3a688f10f56388c1dc454b8ce205321dcc9fd20ae1cbc3a688eb106a3fc4026834511d220f44228d710816300c7f583850222080411687dd025d053603a814d0772152651c8591146d103e51c858d14790ee60b6854d044f3f0c568414d829a089c207872f005a1d3447887ab077227d43c58a4d1c46152a1dcc065149a19546478a4a80cb0cd40324227829a0ee4016414d80ea103c397802d0e9a23ac41a816d044e0d142f28549034a36c40a6454b8f3614946478f8d14510536397874d11d220f478c88f510be23c43d5897915c62854583814d05b2366c7c68d0501ee1ad481545498f16103e2078a3f081e1cbc3a688eb108a20d46d8801d1ff5)))) (q (q (ReplayFast.packedGroup 6 0x304c6b08d5d22ea34e206cc4671239019e6f7806680fb1d043d88fe71e0d01d632d815880cf03641a680750e4e019c3a2826b1a42047430c872107563c1c2bd86d30cc5019e1fe80d900ea019c1fb820480cf01d4033801f004a228a033c07d07fa019c06c834d00ea00248af821b05ca10544c08d3b12f5105606c8067069a01d48af82330e82162439388a3082a458c63f42e58e920b9449d8f1f13063b6c7f789888c371d042168269073d0ff606c807507fa3f043a0842704ea24121fec0750a9501f61d580d880e7196c039872100723ef2039c65b007633a41fe406781b20d3403a8727075631bc8af80670e8a09ac690811d073e18640398ada80cf03641a6807522be08cc20283ab0e4e019c85f8f770e8208146ca84270c52389a033c06701b20d3403a915f043600242a5874100fa315c5588781142a1d4423d8b0680fb186c380807c8c371d2c55f88eb115e47bc585406781b21d041a6807522be08cc637813d026a0eac39380671e7637fc66a916c81b749f406d4067a2be1014393901b00cd09be3218ab481b309bc00480d88c231b4c648426f80ea0024016874904de152e202901b0a95121e601861b1f150e9e14b868e83e31a7c39e86d3059e3efc1d340759bde0ea4004807501b31e04413802c80eb00241d4802d0d3e0f043a4864b24e601d47e58c570f760a5c243407580121d241d4802d0c960f040f880751f0240c476f872f06360364747840b0bda2a220f8c009075200b434f83c10e92192c939864714d6279c3978f9111d623d442f8a910c2232c40f88afe8c8f00b43a888eb11ea217c33d8a810c221cbc52a91d51ad91846422869f155e18442e98349155a13743dd8c1b052e2acc1ed86050342191c46e467b8ea223d442f802d0cf618443978feb08160a5c06c87bb1ad519ee4e5867b13f9192e39383f7077e09ba31bd0bf027a04d432d8371069e1c9c39e86d30b3a458c13e8636877f1a7c86a426f87ee1c9c68e834f07ee42fc3938d351be6192c7e088a304660efc3148c350b5e09ba359c61f0e7a1b4c8b182750c6d09be2708d6d0d860b5c369876f04de368a325c64b1c2d1a9e6ef8afa8c971c9c85f83f7069e04f409a865b0cd235b4397864b0cab375457f464b8e4e42fc1fb834f027a04d432d86691ad60dc432a831b0c961fd466086af05ad19a674b81b712d21c8232ad0bf027a04d432d8371069e37cc004872700ea1d4447887ab0c96330434f86c305ae1abc36a876f0ed61b8c15884670a4a402a325c27d0e85191e2a291be8c5f280c4dd880d1441186e14b81a10d1d0eee48783ba8877274c2c68a088433184c10c843a8c1323d442f88eb108a295c55b8a6b1bf2286a2f0c61d1ec1167685f8cc10c3216722e0d1dd21e61a4a2cec2670e85163e70789008b1b148474382c71b510dd601c837482b3056401d42d5806e0b522c3ccc709f91566947855b0b950de662e83791d3d13860db855909c2173a2a6c5551acd06d658981b5152511a61228280889300e401b8469089208f40a282591b4d152e451844b8c3e0566225815886eb187c1ba44a7860a0d0224ecad1201a2c22243ca8b15623fac53242438486495a224c69f07fb451420d8692877f236c0b143bd8f0e1d6a1ddcf6d199212dc7b4437989663a82129c34f15a6112c12943758d36238c349431f81ba032c1a042718e4e438a129c71d02b22b4a125c61f02b3136c8a241399e9e121c8b640098776002409c828b14dd04e694a88a3004a00241fe824a801309c400483bb04ee1e3c3938fa112220eec0048e3904ee0c0c94a8a071cf5002694a83bb0012093c1fe8245063d00263c683fd077604e41ba813d026a0de494a8009077a1c9c33b8a75114504e61bc9295077600241fe834f04a604e45378453016601740e38ad30b1e0562129c7190e3e0de494a83bb0012228c1de825286f30a1419e83bb07fa002494a8b1f06760de424e8cfe86f30eec8af871907fa002494a8a6f163e0de41df871f0c96439c2c343bf8e321c7c129c253094219da1c3c65305290dce7668f3f1e7a152402184a686a713c46628e06860f191c706425b8c261a742f1417792ea2872004c17700120a441de4009877605dc0048ee51c720a0c53785b080130eec0bb83fd0b56002409c813d0497022c19d878308a500261dd817707fa00241bc837505060d4c2298449016648240cc92ee82ef05dc12d878904960efc2d689eb077e09dc3c48fc122be1784183927909e617fa183c1e7122a486a12dc1770b561e3c12585b082ef05dc1df8fb682f3399c9198c4682ef05dc3c683bb1dca05e43178481218a2c7a0bcc78d07760dcc33b825b070e0dcc0bc8fd10d3e0c1c4f44549995a3d0425b8f3c8a43345c3348d2888eb1aa4939417782ee0eec35483fd048a475a1b9c13912dd05de3c18ee5049619f4939878d07764a540d288a318be19dc30d83bb07fa05dc23a85190a361c5c38f8d5706e5092e09c824a89bf309c721449f8c9e0a52245cfbf249e259a243c4df01c510962128c8084b709ac12d447582ee139c28c847488770a045799122884b3be425b8efc88370c2c15a43bd87fa0efc3c4845286d731ec77184b71db9092e1de83fd04961132162cec11a620b147754321864232321b1cf2f1e5a12cc650432f91521132190cf0509663c3218fc6a90902) (ReplayFast.packedGroup 6 0xe561488c5e8717422c16d81c686ef08243d4436b8d3e00ac84c435d8566233a1a8c78106a10c16216826925d20c1414a435194e61d040158772864b1a6c93740d98e821b4c13580d885f728d47ce8a0485f31b4c85542cd86760cac94a80e28593251c78f8f9d1e8d04e6019813884b742c412d42438c3a090a15dc51f08e5068e04781a2855b1e0c7e242a3801243da146c2fd0a2909c60e883dc84db1abc576425385e2153a122c78123521dca121c35704d908f63638eaa8467102488c422f85de10d4417421985e6428a0f8cb0d15d2124456b41eb858e352a0c0c18d180104f64938ad6826b060415d411da16200aa083ca07085a452a06cc619079502ee719928280eb1cf464586d9200630f2036c45d247a2762033ce891fca1b4c05d402b8dae1b5407140278f06041c227400980120d3c85f806d0e4e009c446802b047a178466086f880571c9c0368009069e009c44690bf1a6a00ac37c859d0afa330400e8325055a1752015c009217e0a24451402780da1cf4004834f07ee42fc39380270afa04f469a80671d2a19a465284290466178401540678e4e0024036873d069e009c85f857d0e4204d406c855d19d239fc03a800900ce007203ac009069e01b439386370d663f02033c72700120d3c036873d19d200e469a83f7217e1e0463580750d66019a03ac009069e0fdc036873d0f0231ac85f8d351f8218dc033c2431ae9009e560800980da19b40368009069a1c9c08e83a9004e019c4c988a28013047403a927d0aa600241e085c909b2228a004c009023a01d42c0914d0f0247940f390ec80eb01d40338c6080eb04743c0800900da42ac36986cd00ce0a8c03a411d80da19b40f5834d1be604740f5834d00da09ac38241eb823a07c43758067001207ac0f8c1f1075601b40f88745069a0474135842e83e301b43c082a303e20024335806700e904760048067023a0ea41e081ea823b0f042c1406d8e4e01b41e1821912b6101480d88a3023a0d3c2a684950729047603683c30432101480d88a3023a0a342a586cb069a1ce433a86730e4e069430d846722c60a2c68a86dd0a3605a210cc06d078608646ed8fc104660d3c24a83f7217e1c9c5ff877d0e6e19141178fd502320d746398ce91052090e50381bd09f108be03682190efa0fdc138421980da0f0c202811d069a1cec1d58c6f0d9604d41b5411d880a01b400487270cea1df487182c880fb12147164073940e13ea036c06d07ee1c9c89c867700da09147e083f714ee01cc6fd801c80e701b41228fc107ee42fc039834f08d2184c240827d0e863302036cdef080a01b47c7867680db019c6f7807d001201b4202822f04320f044cb8243023908660048def00da01f40338218823b0d4408e4219845e1604630411d81b6318203ec06d080a019c39383bf23aa3182036c06d059a1c9c08e834d080a3df41d5806d1f1e0ea413a807c823b019c0368def001201d65498a6d1572287458a81b521b501ce12286a907160dda036c4050e4e0efc036854b075201ca036c405203608f4058806d1b0d01ce2028727077e406c033854b00e6047409e813500ea00e463084dd0b9a06f4102c7991cd907ae55c82fb13d1047620285b9080a348c12940738012101439383bf0a960f04506806705f230d46f781eb0b5e406c871869f0c4a0914234861309161204241828f04fa0a4c5698377026a330410c81fd052e047403984dd0b9a06f42c6843b139e436c4e4411d8d3e1dac10284eb02390be617c8a08872b187c00e437398721b721b5c2751b890d965758b0f09222b621b0d1670fd908be3c0822e86a7155c1b242fb94da2bac549880d16010be64fd862f144d0b967cf90150ee90abe2da8599185508be808914d01be43b2102c7150ed61a4a0f5caa713e22b2453f8b1d101a2c820c0c2b51fbe1b5c3bd41599836135c4db415384fe05a2033c72700ce0024146802d0d42100c86a823d21ae02c46c3838f00db0aa40e6813d19820b5c26d84491cfd019e033866700ce091403683a91fb901b6033824500121c9c01690b108d21a74309848109062b4c03683f71f821be413e87430076046408d83ef0eda1da2036c067001200b485884690902120c56982450c261a742e086710c4a1d243938361080a093c23a839521aa0ddc147827d052616642da8cc1026a1d4410c81fd11e223cc15787ab0f5a054c2af91d502b202ac27881bd09d6259c35786d50ede038c2c281cf028206040368ee11dce0dac73785c51599060674e8cad01de0dca036cc67030232346718c5519ce332466e8c6900da0be42f58c10830304ac021822f1012201c41687b51f2a020c0c083bb086a239c63b8aae82b347542e0811d0c5a0d4c27d415380ce00240168469090242c4122848315a610141bb8cc1026a093c13e8219055e0e5423a8f1102a602ac0de84eb12ce1b540f5415380ce09141ca8009005a42c4234848109062b4c20283771e2233040fe8135049e09f410c87490e4e1a7486a85990ce21d442da847505260a3c30985c10c4a0474357862d0ede1dac27d80d90a4a16dc0ac82051d8a3b9c7128c7b1dba3a1c0a9420591e21eac004845f0dd218220accd291a8a304c69c8d1710fe355208ec69309ca04740ac845f1dd23b1463d836b19d63b720accf45195a3cf42a48ef31a860bea08ecd651a8a)) (q (ReplayFast.packedGroup 6 0x125603780930a16413a245c2ed185911d62bb816688e713ec27b80af0909083e56e820e87831e3c75783c0850f102414344678dde33121f3c0eb19250ef628188ee86cb0f9c90d4353a06a219c2b3851121ea26c2134ca230415099625584a9019e48fa0dac73b0779057e6a58c09096635220a6cdcd184212cc6e5414380420d6489240b3829a1d040d2807b02be036433685b3186a02cc1a985df19523cd40a18fad18bd02ce5eb80e10e82099497780b30f5238ec0da8f2284cb245c4f4415f8e8216b47db8c350cee1dfc23483651ead0536233815f0e1619d4135826904ca09fc2d98c350e821dfc2348f57034a1b7c65d815f056a3c8c0a184b71e1e05347af8ed305820bac2788043114e3532234d24f0ee5119e1358e590ced117e20090d288a70cc453d444b8fb22dd2224c8df0cc5110601a802104a110ee77c85111e010dce1b98d14857b1aac14082bc885f1aac30b82390c6102b605886ad00a2386c9a380ad0b0d10865728acb15c20624573441f9e4212a423685c8882f01f43cd4415881227ba201c613024d036606c86d31cd50ff6225803b048e120c14043f98d5e0fde30984608797319418d8d6a8743120424189dc835f1d140d7439d87f236521cac4771cd90e2e2b9839c81771ac405d437f8b5a3ff21bbccd31fce0592131c355082e0fd41314375a016038a1b5c4db1cfd0d4e1ac8117039907ce22581f2865f100420142f385e6062203ace6d00ea36cc7eb43259f7e1a6427e42f390aa1cc2070c74101c1092e1aa84271d0507361358d20835f348408b8dc482bf1d041aa83fb084e0e82083c15f1de2307a03eca730e82041a00fc01f006601f2070c427120901ee01a835704ca3712033c07b0162019c013802d066a33d4385407b80ce01ec29f8539004e00b43bf80e107f6162c4278713126d0386033807b0a76009c01683090012038203dc07b18b2019a044c059090901ee044800907ee009c3a4808900ce00b42da807a811302240338027005a1d2419785268113009c0168067011201ee34f877f064a1b1c19782d7117619ac1478279095201ea044c027005a0024312824b0112021c0c781af07f6112c2428352835f019c013802d0c4a07340e3929706d613ac242837505ae06bc1bf424b804e00b4004869f0c4a092c1fd844b06d6121405782f28497100c033866b004e00b43a485ab00121a7c312836b090a432c01c82d70496155412886f10dda3e24628818105290dae013802d06a73f5c070432f8efe1b1c85442f389f6137407042a9815e310a028c0b1080e47c402881c885430aa46c34067804e1d2401680670c220a82164c3fb21a90a8631286768413094410490fc83e7137434f87cc8337138422540678012019a0acc4db007504c6105803a80cf04c401381f3005a1d243128407016219dc70d869f1836136c0588407015a05640338d89090904c6013802d0d3e1d24312819b03e6101c05886770da6188416b81cd026204dc01d41f38c4a009c3a4802d0d3e038426e8c1b0ced03866b58f9d18e9009e004802680eb1a7c07084d705721a7c26b851b09ed009e2008783004e1ab46288d9f00ea052635684010f0631446cf8fa7016247c493c811918a646ec6cc411585c60ddc6d3407588021e0c35680b123e249e408c841506620eaa028c1191c31009e21784210f060eec2008625004e110419e82cd00a201d408a8291065d04563a485aa80eb17d40a44051822a1a7c3b18421059a110420c8783080210cc3a4807505e613d427984ed06a60d6c01a92fb07fa0a842d782c91e9a39d475283951da60a440e88f6300a207cc65d43538e9206f41a985af0592374c7a68ea51c96013c148865f19750d4e8b685f51b82486c1a942f38832108420f8401039a49e408c8e1907963fca08ac421059a140419d8441083249ec3c1840108661da47f08c51170a0dac172827905220a145dc8ba7166a2e4c04882f3008623dc5ba807502da42140eb8bd880eb439c68f4027885e10642108783077610043a4862508a60eac08a87630d3e1a9401380ab09e613b420e80750b3218941c581c706b632a401a8f9725f60a8431e86250c461c843b884a90a450e2e1c58625037a366490d82a10c7a1d242d7875111d610ec1498c2a887735ac46086b9148626f44e1849913810a862fa835280eb02ac20e841924f610046e481bd00ea0522013c4190d3e405435284010f060eac229838b24f6108420f84330e92073493c8e1b1952046479a8e19027e3fcc01e83cb004e139c0d285b5189645b469784a504fa19dc46483210c6645ec17682a1181e14821e5c4d509f2172438b9020822b0eec3a48599085e106493d87831fc20f2c2008c510842107c1dd845307161da421d80ab083a40843a888eb19161abc08a8a430d72286221dc40108661d240e6927902323cd409f803d0b6a312c5a08b7d0cbe2e321e5c41908420f2c055836b08390f2e20083cb039910be2008783131d10a66548e191985105670d813f00460af2201c1371a45081605582051c390ff64978e1a87ef1d248828f9d07df26fc2cd8a3c87bb13740d885cc879749e408c8e191cda3fca1e1c11706b50eee1dd83c1a52a1e3c2008e7b119a3b5429b84de87771e3c20090e30e1a4a5473d88cd0a6e30f21d5c401078e114a1d4d07519063a4a1aec35d1205) (q (ReplayFast.packedGroup 6 0x318203ac0750112006c10380b1001202b405f891315ba03046f040bf92262b7424640ad840e02c405680bf04362b7424680c18ea23e6411440bf840e019c0568da7062202fc55b820d0ea2200c4758525115e4d1c060847709ba4b1455a40bf9b4e0c4408780db148a3e8c11086fb1e162a42056cc6518ea195456e8ea7031101d6044801b040e02b40338ab914da01d4630840711a502b60448b010112006c05680bf155d02b61038355028a00240ce82970556101c78d86551ac633e457d8cdf015905161aa8fcd0d5a05140ce82a5054e0e7469a833503663dbc1208da6833b101c6c383f3043606dc56e8c74828b3f340588d3f049206740a282370a46361a0cec5390a7e108c15840bf8112006c10380bf0339083e0048a30833b25547f684070e1600245488a3315ba086c6d38311033a0ccc0d89168833b3fb496c84d51eea328c06040bf8112006c1038009033a31d456e821b017d0676044801b0e820024103819d1c56365c71a8231045a086c69d8a491b22083c2c483ef1a36103a116ce351b2e38ac116423195ba086c116c3331b4d0676044801b040e1c7c2a98a3d0a42088456e8409186a086c0ce90a6845318ac1ca820e8443393c890420780a22c245588c57040e00b4532891b151600240188a3e840f01445848ab118ae081c6d38311093a1bec2048dbf23e22a2c0959121001228fa103c0511612315c10d8009147e1274028836918fa04ac1a389a51515062606d810f8be217b443a40db900617bc45540a7948e029c54980db017f393c05f40db868e086c118823f20e2156c4198d971c6a416c19982e3052e39a41ed40bfa0ea20cc82d8347080e361c14b83db034245a2053cf1b18c101d6549803100db002452340318816148200dc089143a28146b582a113fa16543a888eb108a081c0448d6b05422874502801b142a00244f989fd068e165463e821b0cce285c3a888f1117a23ac460884511d2448402686a90e4a16dc3a0867114364314018863109060e8465281fd1c4208b414b880507aa0f6c3f7840d25d500c63958d6b054227f42db86030c26223c50c810f19f24aec3588925053a01b431f401b943a00244f98d6b054227f41a3862500ce1d0411c8a1b00ea285c6c88a190b2a1d4447588f1115e20d442287ab258a006c3af87671426069429586e30d5e1dd420483a8803700244f98a1d00ce0dec56e8229044235ac15089fd068e08e403a8a1704d6364450c8607017e006c265821b0b2a1d4489088eb0256230446e80310d061cb43578297141e090c85480db0ec2348a00dc4771ad6136426a84cb054227f41a38a1d0b6e1c0c22d874d200a284c494892511d6043c460801b0f221e547ec86830aa21efc3eb880f0b2e15a42af80a7025e16ac25283211a7205b497740bf9ad60a844fe8347047201d450b8d911432181c8b6884d0ea223ac47488af258a11dc27e84f7141e02ac396888f0a8a38d42a1407594362b7411082291ad60a844fe83471a1e1cac30280bf11e223a4802888f08ee116c3d5810f142624a44928fd9031201d450c423980ce1d046b582a10d4a0c248ac86d1143219ac50b80a3017e151423b8e2b1b2e3dbc1ba420793ee121c01640898cea08e471f8a050cda285c10389f701121df414d40898e6600244f982a113fa102c1a3819b090e211c422833f107e21647f88385087204ac0b7814113720f343398195011201d214dc66d0cea0a6c15c42bd894e0d8215cc2391c7e0a8433a866d040e1cdc268429b81be0dca103ca17054227f400489f3068e286c1db877d05523edc33985ad142a4c9c10d829b010f0a840cd84dd00ea11dc2428087060a1a7c2398525040e1abc15c429b854227f400489f3068e285c50d877d0ce6285499382290c0a06941db92a50552107c50c8f6519561ac4204842d092e0a6c15e81a107ae211c42488b10f561cc421042bd9b921b740718e771eb63aa4055806f091e18d46a842a9a3aa4b641b942a192360072120c2a9028908e671f8d6a833b09e46d34157886e3814373411d9b4e204c171406d812601b2039c11d0db901463928e3b0a3e09048f8840722d20464150809701621c94028823909021f2c73f8ce907d6321490d40518ce247c4203916902320a8404b8da700a2271c624815709020a4401d82a7033901466d382ff080e45a404b91f10232090415080b10d560afc39281b7036248c42a985c7052201cc14780090ce601442d5852702da2b7a120c40722d2025c38b82411b4e0af40d885c909aa0cca15ec6710a3e101c8b4809723e2046438a8c3f0482055c240803b054e369c14882a1033b3fcc0dd80cb01be3214004828f018214dc02885f703390a8615e8613187e42c411c82a100750af6240836a80a347c42039169023202c43558051085210bc0db82bc8a6f150c0604523854e0acc44d4521a3e204ac83a8833106a416c42c87792231147e1208d8680cb19c4032451581de40aa254c0091485099622c84ad11b202820bcc37b02da052c3ac81790a2a0a4c7898cd71d6a05ec6f4417984ca0b842548f73006e059c0bc45158eb2397a27cc679099d13b608685c5123d0fd61fa881a89c3382c666445f8e4a1e0c22f44df89060a044e343b38766069a26dc225104641c226bc6b91da109364968a731a02038a11cc24d047200ea115c22b00fd) (ReplayFast.packedGroup 6 0xac52940bb801a299a056c00d0ce22994033867514d9021e0158ab2806300ac55a400d801a00c4043867300d9021e01886730062021c3338b0e810f3184056801b00562ae40188671162a021c42480bb19322c4a05dc67109ba02ec14b80db824a466a043cc61015a00ac55c801b117e1eac24c8d9b07f22c4a018c01b0062021c06d8c611612136c05640db8cea1c8c3be88290056006c0598ab1160e0c6c06d885d086e102465540db9516315c0158ab100360afc45f87ab09323e34582852503e502ce391877d105200ac00d822523de22d441d907115023fdc5484087801228f451f807518ea01b43be80310c66006c15f8675076e0aa452280b3034a107c51c831b05e612445218f2f050a021a018c031011219b4036408980122902018c01b0062089404486a7161e1c8c3be80c1068e41c42b6883908ee209406d8c371615036e8718e6d013a07041d3890c8183006c15f86a705422a32044c01b057e0224060801d0542109c36987ed18c103063368a928113006c1a38c370cda31846c88b1280630224584400d80620304335801b001a3e743388b02818300c400d82bf01b60a84184800d1f3a0024015872b0e9a23ac41a8845021e2ac4545907101821054270410f8ce200c206dc01b001a3e743388c568063006c0068f9d01b61d343a8872b05ba00c40878c5680631d2401840db803600347ce802b057e23ac41a884501b619e400e81270b6e051408a8a81053204720a2c5b700360afc33c801d0e922a441a3907120ea0a6480083d5025606840ed810d081237248f281a91f4616ac3f99063098a05147cf880b1dd905169748761038d045600d87410229049e015801b057e315c32a83cb1b7a043e33386a681b723d442f88f10f56006c3a0802b057e036c63286550796043a06dc8eb108a006c0068741057e16dc15080db023a04545488b1111fa466a092c1a10b99047647887ab11d6211441a802b15022adc83a919b2232076c08681a90fee114420982fd05de1b9206dc01b057e0a8447887ab11d6230441a8f9d00560a5c08e80db15022ac483882c10cce1b9435783f704dd047658384031621036e14b801b0636062423d87bb15f90036004874100360afc63a807505420034521830923aa291420781150ea100363a48009003631d403a8741001a291408a80db0ea1045618d88f111ea1eac42f810f8d7a366a006c009021e23ac47a88c10019043e004874d0e5619ac520400d9096217c00d82bf18ea0a8451882990b6e01d40878409086e10e41ea83d906260744383834b0cfe1a0c28783190019043e00d82bf18ea0a84518829910823a141368a4081b700c42074075946a00ae087807500360afc150802b08be036c945802715162994582872f05324a643c1884511823a6a087c07500360afc150802b0802117c06d810f0e2244e408a928b004d045600d8a8b160a2c1c14c8cf91605043e015807500364a2c0138a8b14ca29e458283490e9a0a64475884511820f6c0d085cf09961a0c3058b0281b71e0c75740c180361cac3a688eb1182384c00d8b051a82290a05fc009145d00ae015806d07924a2c05f88b30e6a00ac0048a43148a28bc1a480c1017e006c14c83d5109222fc0158dd70cda2902060c7890802102422640bf805601d400d82bf0542083a056c01b057e0a84549402b88be00ac58483c900ea006c15f82a115161cd45828299080202b4119814e815b006c03a82bf05422a2c4598b070e6a212445f8b050532375c044c66d160500ae20080750112313400d82bf05422a4c0158e01162500ae056807500360afc044819b040a01d42008c4d017600ac1398460817709cc093402b80ea02641ee802a815b100403a8089189a006c15f82a1152638041d68b128113006c1128075057e0224150869f15262ff458940898e6a006c1128089251602b494188b51076342c3368a66815b19b458540a780360afc2384089803608948f788ad0c0a1a9415f801d0ebe01d420083c91032022495283b319fe29a471a85451a6502261e4801b044a47bc456905b01122a441a382990f2e0f54188828681131d7c00d822523de22bc46888b5107622b445b80750d62126495d86e509960c441d58d0d149e45b41bf407580360afc0048c7500ea1a7c35286a9024a358c819865518ae08940448c610cda02ec35340899f3a006a03ac00918ea006c03a8c6101121a9c3338f9d18ad02260048c7500ea318400d8d4108be315a03ac4011899006e0048075014e318400d808908a6315c05886ad18ea311456e40a7814e022400d8ce1015a002444883b111961c4408e80b10d5a100419b91691c3606c42e484d5189d02b600d81490111029e044801b015a052405340ad80360224229807518c2009c62b40a781121ab400d88910f064a14388870d1c6a365c6cf83270229022603a801b143a0224013845f1429022600d83af034e006a03ac01b25161c8c00d8789105201d44fe800913e60d1c1e48819080235ac8698a150cda285c4fb92950e66022482985451c6a33fa044c72300361e244148075252a0f2440c866d080235ac899873504361cdc17282a91f6e33fc2d68e35065e0eac2ad827925f901d665f801a8063162468d85988037022400d840700ea318455c80a714da0024523803111a62a4a053c08900ea006c0048993014e))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c5698ec108aa119414f84931df63bac43485c517e621e433c84d28077115c8608492805701e40bf8eff1e02075c0bd8dab061a045c077806902da00ac0f481e51ce20294788847508763be42af808f1dea037402d809500022e9c0e180c7042a00ec22a80c10926413482782ef05fa3bbc78182d10dea0adc39a82770b69031e77c8eeb182e056c00b904d0926030621284f1256d029602d811704ad01b61e9808f0bb206aa015c05b061a045c0b68257003500060608f011d1601b477e85eb0a0e00ac072808d0a62221444188890f82200452880a10002012401f80111d8232041418eef06260292060c0ab1a6102b632b8e70810f3bec049865c80bf157c4da402b80da3bf40678ba700563bfc26084bb096a320477b8ef9020203ec23181b91dde34c474584a51e061b842f982f11e02021c0eb88f900be15ec0358e28810f01b477e802b1dfe12ec77b84c11902016425a8ef908c6033c2528fb30ca206e4063918e80bf01b477e8507011a03943d1402b810e01b477e80cf00be065c326855f00563c0408080fb1dde34c474580ad0f7e227c064405f810e01b477e80e5019e2e9c78185091e02030477b8fb308c6462431983070ca2157c2bb8e2900d6078406d8c8100be3bbc07e8d311d160c3404685eb019636ac03180c71dea0bf428a40cb8fc23982063c0cb019a031c4b589dd0861017e06580cd018e040c698805f12d62774218918e820701b477e8f030dc20bc478081e100d61424072808d25c20a344528ef50d7e19e41f282111dd5036e0368efd0a12039408080fb1dde34c4178808d0f4e02b2060cf0100da3bf428480e5097a320408080fb1dde34c474586e1015a17ac68c408780da3bf42128ef9020203ec03784af1dde34c47458ef7011a02b43df80871e060bc40088f00810f021c78040bf8dbe3ee2059c18b1c51021e0808eef01f634c40368efd1d1602b43e4888b0a0a03942f581d70a661b7c04340ada0ee0a2c760408780da3bf4282806f015a3bec02c80fb1a62023474581011dde03941458ec100920b1c04387bf013d021e0728ba70cba21dc77a82eb1dd61a44043862c815b016407d8d31011a3a2c0808eef00da3bf4282806f01ca033c0668ba708ba0a2c760804920ee0b1c3df901710c2197417584cf1dea3bac33c86dd010f0f943b88667224901b607f81031a623204043806c814f061c73240878206320403480ff1a6200fc0468e8b020a3bbc06580c7174e05b40bf830d02f6006c77f8dab1cca045c2af85771df210ec78081d7010e0c8c3d987b710ce19741f3913109263bd47758ef708aa0e2c10b80630075021e0818c811d1605fc77f830d019605b40bd8dab1cca15dc08b8075a56e002470c406da27a1ed43e08103190203fc698803f01ca0282018c3e91dd500ae6408efd084a12f47d98ef680373a2c640830d02f643946d5400d803601d40068675003b0024522400d801a0dec01580ad005a01b200dc075001a0dec01580ad005a006c0598b10803700c4043801d00ea006c056800d06f600ac0168995108e0cfc68680a7160d00c6043800d003a0d2401580ad003600c461b8ab0816719d458940a78cea2c22043c67100ea00341bd802b015a00b43398b14803b01d400d82bf015a0074006837b005600b45488a93010e19bc5454087801a006c15f80ad003a01d454886a506f600ac0168a9318b610145188345186e029a03ac01b057e02b400e8075041e006c01582bf015a007403a800d06f600b45498673001a0d1400d82bf015a007403a80a7186e2a2a03ac00d06f600ac056802d00360d2403a80b300622ae414c808707aa10243f686af017e2ac478e8d0c817f00ac006837b015a00b405980bb8ce62ae2043c01b015a02cc0188299005600341bd802d157201d44238849067e22fc6868dd71562199404340b380ea006c056800d06f600ac016831b08163dc46c58299160a19cc58940758166002403a40b3801a02b400d831b1ee20a6425440ad816619cc05f80bb23aa006c15f82a10612003429380c1162a02b454940c1817e02cc05d801b057e0a8426e9123052e0fdc3578309001a1cbc7f58d79152102fe05980bb00360afc15084dd22460a5c015800923aa00341bd8a8100ea19cc55c85271b7623ac42280da816702ec6c8869f001a0dec015801b017e02cc1a480ad010e2ac40339067157201d43be9272816702ec6c8801b057e0a84184869f001a0dec0608a8b00ce2a4c3be80b324e628c205fc01b057e02ec15083090d3e00341bd802b15222adc583848700ce211c58a833f0efa34349398a4481771a7c006837b0056006c63280bf1fda102c05d8c5700ce31843be927318ea362c33a8654817700340158c65017e3fb4205801b057e02ec11e8eab0caa1abc1e58ebd086d02ee05f8fed00563194006801b052e02ea05fc02b001a0dec4188c6100ce315c08780bf1d55043e015801b057e0fec006837b106231840338c571b3a19541e5872f0d5e1fd205fc2b31b1a184c858872507f60b5c05f835d007647ec3b6811b038d02fe7dd84de81773dc418d86710ca902b618d840b1086121a006c00d017e006c087800d015a29ac18d8d6d00560454536802d00ce137453289670cce1abc67b80ba822b045433680ba822b00346b6801b057e0a84527834720ce19cc532410f801a) (ReplayFast.packedGroup 6 0xa4477740db8bce3bec00d851d1df215842cf40ad800a36ac0f280ad1d1502760028dab0082006c28b85191df63be425c856100bf41cc040401781b60a2c06d8ec1000a36ac02f810b1c52005c77e80470036000414881131dde062c1638eff1d1617cc04e8c2481b732040028dab1dfa03b4023801b2235017e77e80ed000a36ac023801b196d005e77e80051b56011c00d8ef7133e26a464087c3209a1f6c00b84bb1dfe017c09740179dfa3bdc00d8005002e36aa02fc0051b56042c0868e291ce2062c4b98ded00be3be200bc9a90f861f6c0769223002e11f206bc0051b56006c2af8577210638a204fc09f1d1503260028dab003638a40e980b30abe254410187bf0bca21842e989d91df23ec43358f72816700146d58e61206e1f8a050c0051b56139427480751dee34c43e187c50f82023407487e5100202cc73880a112e64714714855f1cc102ce0028dab0036043413085d304e102967308e2881433be403780051b56006c0008f010876075c03690891bb20ba471481e51911027e00d85e503ea02760eb8f00810f001464e8daa80eb00146d584e912a234c2036c55f0ace01546f68e2880c7000478080051b56006c28d8e8b088603d40eb8e710b8a07d47a48eb080af006c7c184351a6207e427580870ff501562b0856701663bfa025c18b225900ee72e909f077900ae0228192800b00ec0068ddd003600ac77b803b1dfa00146988e8b037a39c40e8800d0bca03dc0fa87ff0f6e39746408001135d00ee0158ef7000a34c474581bd1ce207440e1800d0bca006c5d3803b1902011407781f50ffe1edc04084bf12123bfa01dc0051a6206f4738805b001a00041e88eff0116060c71481110bca13a477d8f010b8a158c286891e8057001469884f1000a34c474581bd1ce2074400685e500363bf407b81f50ffe1edc01d802b1902109484a402b9dfa00ec77c85051d1600342f2801b01ee000403a8eff096a00aa01dc00d000200ec64080750bf500ee0028d311d1606f473881d1001a179400d8efd01ee07d44008c1500d90016006809d00963bdc0028c811d1600ec73880970232015477e809f0bfe1094260875f08c63bfc3cc824f1c32169434c4055807639c40df8e8b000a32040258ef7001a2e9c02a8eff09de240202ac03f01ce02843e28f011002301201dce8b000a320401f80e7001a179400d912904c1001674580051dfa00340258ef70192000403a8eff013a179400d86010ec207240318ef9096a1414015c02b00aa38a2015c1d30cc2159405287fa800b00340258ef70192000403a8eff0bca006c01d8e291d1619843ff87e5000a3be40318057005500160258ef7007638a400d800d0bca032474586610ffa1f043ff87e503a6000403a8eff0aca054400280a081973c0c1788eee8097012c064c0e91d15012e025800d0bca006c78080d71d15031e4bb80e720dd030617480e2814b219c81a8493002e054204fc0f7003600fc8a34055822e01540c180c080eb063c089406d8f7203bc00d90931d81018e03190cb08c61aa40de86672175015e2b18f008077060c7d7402b83b239c200dce8b005638a40b6816f1b56006c64080550002022a015c01b190205b401d811f00ae3bf4015800102263bdc6f6855f12e60a2c1488ef925de3b047778d31058e33c202bc03b012e006c640816d00020a2c87792ef05223b046d58d311dde05f404680e91f0641dc77f8ef50f7e25cc82a8ef91e0210ec781806f03ae308a015ceff02fa00ac6d5403b803632040b68001007636ac0be80571dfd018600080579e4a3c046d5800102263bdc0278e71174e015c9778ec11a6203a41328efb05223bbc7c190771dea1efc0f4816302ca4bd41c58ef908760aec0378cef05e23c0a01dc01b190205b408b802b80123cd200dc16d00f205ec0bf830d1b563bfc08b801b005615dc23a8165035e037c255402b803601e40bf8eff02f636ac186816d0056018400481e901ba034478081d7022e03bc70c803b02ce0e7c39d85b0807701e495b8ef71dea39c421d8ef9022e01a45d3855f0ae615e401d8d3100b6031c764926b0c91018603c843b1df205ec6d5830d022e03bc0b681650abe002470c8ef7256e01148c19130805701e40bf8eff0876006c78081d702f636ac18680ef02da06f46988ded0ae6157c6e38ef9022e01e401f802b1df60184064902680c3157c3a380971df22e9c8af820b00c21b2463982a31dee4adc15f8cfd226100ae6f685731b8e1d1c04b8117174e33a4237915f011a37b42af81e5022e01a40008e1901923bdc8988869209a1f0482789a905d2322477e401b80f205fc77f8f0103ae05ec6d5830d022e03bc034816d00022e9c38f87190e3a00ac698808d007e006c1bd839b06aa0d5c1a68ef51c323bdc06480751df210ec052806d1ce2025c0dd81e51bda45b409c8c890abe027c2378efd058a33c2036c03f1e02075c077826500da3bea052c0dd05d2334c827855f209a44c2036c09b03423bd401f8f0100d2029404f8eeb05ea01b204fc08d056a04a415f8f03013e0bf43d340c9822e386477b803f00f24adc03ac5771f7e37b477d82651ce1006e0158d3100f205fc77f817b1b560c3408b80ef02da006c8738dc71e2211d406880dd0abe3be421d807501490306004813e814b39c477a8f0100763bdc031813f06da)) (q (ReplayFast.packedGroup 6 0xac25d84af1dfe3be40c58291051638a4777806b0216094c78181970abe035c2d3886b0fd60ba444580bf087900ae07b853100234434444400f802200c478081d700163bec0028dab0036011c030800f1a6203a44a882030f861efc3e085d70fca042402b8e6100d23be47148c810a32035c0f2804a801f011c0088031001e3c040eb800b1df600146d5804f1df200ac24a80630fca00cc95b404f808e0044018800b1df6003c77b8459000a36ac0278f010a1a075c049801b00022e9c28c805f0abe15dc06b8e290fc63f1c035810b10f203143ce85c301de3bbc640805900a60cb43e84063806200146d5800f1dee013c78081d700163bec00d802b092a41343db806c80c3011c008800b1df6003c77b8459000a36ac780850d00c234c40318ef92186015a036c0811d6e0154640406380163bec2868001174e017c06b90c30fc5018622c895111b2133202fc51909e6070448087690a861e142d540578062002c77d8f010a1a075c049806f00564222023c00b1df6003c77b84591e0200146d58e710b8a3ac43fc8881095900ce263806d014900ae07780f501d90046018800b1df6003c77b84591e0214340eb8093000a36ac5d38eff002232040198e7100ae16dc01581e5008e06ec1fd805f09623be403091111f61018677f800f1dee002c77d80051b563c040198e71012614340eb80310022320401580570b6e06ec1fd85e900362e9c772911105223bbc73f80f52056261c4ae831b1249017e7808eff0bd2002c00d8001159627542b88acf1bce3be44ad8ee515b200b412d81a480af3bfc0028dab00163bec780800f1dee00cc73880930a1a075c018801119021164015804711421322023c1e500162e9c2af856123fe3be428c8fad095611b490785c904f500ce08685c50cb20df475840319e02002c77d800105d2011c2af80311902015477c85191f5a12ac019846d01c6015c77f802b0cda079473885d10b8a235457b40578062320402380010abe015477c8fad004a022c17485190066038c01c800b1df62e9c0c580571ce203240f38d311dea0bbc17a82fd1dde07bc781890904b1015e0188c811e02011c000855f00aa3be47d680250116062c71480b500163bec0078ef708b2006c531887d0959015678080050ac201b42b3805500c23bfa018c079008e157c007800b174e00c495b8519095619343288f03059e177417e82f71dea0f947754031801e01e404380470abe02d417480051b563bdc0278f010036000404087b9100200c477c85191f5a00cc071805f032a027c2d64031803600146d5804f016a02043d982e900163bec286800122fe0d4c3198e2900ae3bbc02f80310a361bdc03981a480633c0c35b803115ad017e0058efb03ca3b1c0564047816a00146d5800f1dee013c0058efb0036011c71480631902021c04e8ef9256e017a04ec2e9000214642bb8fad095600cc8a78ef50c9a0bf4781408799023bdc002801b1dfe067c25f89d480eb062c77f4063808e38a4073805780020bbc17582f11dea3bac781809920a9011e05e82e900163bec0078ef708b200146d5804f1e0214340eb80930036042c73091130fc621e40238c81016634c402c8eef0062015a02cc1fd00163bec1418ec104023bac16884f9056d015e0058efb00020bbc17582f11dea3bac78180630a3617942a140479f8e1ee404340318dfa1bbc065400f806238a478080470166003a023c55f0ace011a018c00b1df63c0428681d7012600146d5801b00ae320402080ef00b239c404b81e5013a3bfc03a85b70376411c04b800105d2038c28d8f0305fa0bdc0188ef4813b03bc034800b1df63c0428681d70126006c00085e9013a030428a407580ea3be402b8c81000a36ac0058efb193a1ecc43089d880eb15dc2444059990200146d5800b1df61a54780405780163bec780850d000a36ac7d7818b1dfe17a403a805709da39c202bc059012e015c77c84631a5a3ed202bcf011f5e062c77f85e900163bec28681d70126006c000806f05160a447608eef01ea015c8158ef505e2415478140758abe1584023c4891df100ae0028dab003638a40cc810b25de21cc698401180d212fc077900f0055003e2788d308017002c03a8f008017011c6988e8b000a36ac00b800f1dee013c005801b0142004464040759d16011c698801700163efc06b87e30f8201d2023ce8b1e02075c2748efd1d1603dc00d8f01008e17ac0fa40478ff6011c06387fb008e036c00d800f1dee1ffc3db8e5d190241347808e8b001600144da806d00aa0d4c030c0611c51036e0078ef7095e031e7df8ef8808f157c0078ef70016219c81a89b51df2035c7804011a56e031a007c4eb01f634c2005c0471a62003c008800b1ce23c040ee80051b5604340238d311dfe006c02792230fae1f7c3f78865113206a42db8fd309d23bf425d85e70b3e11fc2d0855f00ce03647904011808e34c47808eff000a36ac77c856109d213ac77e8ef7136a218c756400b9e02040477e80471a623bfc0028dab0036179c74581d701ee07d43ff87e502e638a40f2800b001f13ac77b400b81ee179c00d81d703ea1ffc44b87db0ff6026c26580051b56000425d86590016003c06d80c10021040602384e91a61011e74580471e0103ee2728016808f00146d580471dfe006c07481d70bd244aa076cc8101cf) (q (ReplayFast.packedGroup 6 0xe4c78490d908223794793813f0eaa106a02dc18d0aee023c01b8c190e4616c2005c50d013e3d7479f805b011a357c04a80ff001641546f88f6b0f263aea005c2bf011a357c84581bd0386002c77082c11e560c2c41b8f9e811b0afc16382c31dc24664795405b8a1a1444046809f1eba3cfc15f80a100b6357c1638ee11d76002402a8df1022e0614847405b8d16250c04c80ff0bc6079475d8e7d133a37c40c2805b00124342050c2bf22463cac16182c11abe3b8402e869f0012082204fc5110a1a412404640938c9a19da048d09106e22af2047c5771b25002e08b800a811b0afc7bd8f3d09d2357416382c31dba231c794408b831a43c4050407188d6454202ad039193900c60c68dc6804f2bbc0138af707920d1c3368af120ce2844018833107fe4c9c10d86ad05bd00c604f85a90019006e038801b11d601543a6872b12fe00c406c8071003623ac3a6872b12fe00c417c800c80ab006c4758071192e252200dc01b006202340488009011e0aac05882e3051e34f200dc01b10420234048805512f1006e49488210036023404891ab0ce2262a02ac929121a02f2018c055130a465446188ed00610156045805512fe00c447588c1104201c400d808d0122024c8d58cf900a224d2049c671012602444d9860b0d05022e02a897f006223ac4608845001201c400d8433005a024c04889ab016e33e43058427135a27bc3424055806223ac4228071003610cc01680090cce26ac05b842711820ce43578fe280630074038401b80e2006c00ec08b0ea1006e4b088eb108a00c400d801d11d6002402a808e816f248c4a0408f908a254c48c893c80ab01c44bc8697004d007603889ad00aa256448c801c8037023c00d898a811f023c00488eb108a24643388a44811f19c44ac403191d621144b080710182009c04780b708a61e0c00482bf12160ffc4d589411232255c20c82ab006102de46080911bae0ce44bf86af016d023e038802711d62304422808f012203146eb833912fe1abc05f894f1262183c3c1873d11fe255a05fc8c10122375c05f40c5930a01c4013869f12f21c947d0800c81834a2c4b040bf8cce25fa05ec009127901c64c8800d0e461e1c71d8009127a02fc3c38723017a01c41f18978817f0fec05ec08f012224a44a98213044a19cc4bc40b3801228d2057c69f09ee13fc05780b2816b16d42cc8bd68167026c0ac40ad8c2a3852052cb690ed102866fe804b0e41027e772800c813b0a3c0b4408b8f8e0032031c0631955021e01c82d71b5d020600483ce80eb1cbc48340739caa26e2036c72f186101ae0078dd080970484025406383ce0d92030c1810b69017e0b682ae80b3010c82340579a0e391201dcf8702aa366a007c03b001e1cf494793110f360f0402b807d09d235ea02bc00f251e1e6c64886db0f02016429a403b801e199c02b8f4b007637ac1e081ad0b61015e0078c910db61e0429a928f0f36015c02cc0610b99015e0078deb0f3606940c8818f251e215c0b683c119221b6c31985e51f7e13a427280590b8e281c0e78057026e004c2ac81fd04ce0de41b1800512da0bb40fa902904b901660078c910db61e0429a928f00c2172a01dc66d001f1e2c007879b00d60dcc9478c391956281c0f388d6801f01643cd806b001e03743c583dd0db9003e02c879b251e00ec3cd806d10ae017c031800f0e2e1d042e485cb23fe19dc03a828b00e501d60ca828900e713942738630801f4a3c3cd800f140d018e3cd806b0e2a3b2c031406da51e105c75c8dea80b3484438b85c90e2a1e6c94789db00da139426c84e700b101b668a878b0ced01ae28b851b06dd018e00786dd2421017e6f5879b00be1c5c38685cb037e163a02fc79b001e1e043bb928f00be01860f38a0680bf003c2e6878b09ba091202cc2470c61015e3c084070d5a3e9c6288d97001e275a02ac3f5004d014e2c28ef10c9a214a027c04f18c603d4653404f81e203bc74c404b871a059a023c49102f100ee2a086ce8067061c86e40318ed21c4c1f6402b8a76003200dc6a30e4a2db200bc72b02761902008c039004a0942007d211061e452a005c18521210006745800f002e34c40158ef71e023bf42f5800100d601a40378e2919023be4977818b0bf60a440dc8eef1e061b844d186750cd619c44d382e1020e019c4d040019e02003c77e85eb01ee002c77d850d03ae024c00d902b001e00ac77b8f011dfa17ac07b800b1df614340eb801b006238a4019803b03723c0c1788eef00021b7c008403b801e005c6988efd1df200ec21284b500ea4bba01dc00b1df611743db904d001e3bf407b80051b56006c70f80551a4e3202019c00f1e023bf42f580f703ae006c12a4031801e3c0477e85eb01ee075c00d80311dde00ec36f80011e061f840028dab021600ac77b8f01003600ca000c2e9001e005c698802b1dee00045d382fd05ee3bd477582d109ea10fc1a0403b801e3c0477e85eb01ee002c77d850d03ae006c008c0110a6500c60028dab021600ac77b8f01001e3bf42f580f700163bec28681d70126006c1298f03006214cc44387e5006739844d8855f1ea23be2018c0051b56042c0158ef71e02003c77e85eb01ee075c00d831703f206e43ff8ef90fca26c2015c00f002e34c47808efd0bd603dc0058efb0a1a075c04980051b56006c01d8c8125de) (ReplayFast.packedGroup 6 0x14400b8b0708f62852050c01d0f161e0404d8009148a027e01080090772005a028c78b003a23ac47887ab11d2003c01086b913fa286c50880511432181c04f914d085a323c122409f941e33943968e8c80a324ac1a8853d0f3500b604d802c8043003400780090e6e1d0439e873f0e5202843388021161e321c5238aeb14da2c541a280511626182c46e88b90e622b62028c00d014219c439b8021162a014450e874114da1c54386869d1f42005c164831b15263dc42058297086e487c362885c80771d3447588f1104220d43d5803a80430024028809b001a02843388741015a00b43c0800f0bca1cf439f87290e1a1d3447588f1104220d43d586c3004200ee01d9071013d00863a688f510be23ac42286790c4a086c1408477015200845358a1b1bf22a42010c74d11ea217c4748fe911e21eac4758835009a25145278a5f145e29844fb8a5b20ea1644248854700420e040b8856e809b1d34474883d11d620d405b89f3127227f47f88feb0706013410c40b78e9a23d442f88e91fd223c43d588eb108a37e416c8f8d065228c45438a85150614bc62082230a8e12446d0856e8153299c5468df9142d00ee4f9803b1489014602880a1801a1e043868e3b0e6e1cf40508b0f001a003c57b874114da1cfc5758009148e2c2430290c91066344a050c7410e7e019c113800d0e82026c033870d005a0efc0048a3f14ca02b4394874f199e23ac47a884510be02841fd8a8a8143102c6fc85211429026e1dd800c80cb24b439e853d1879005e004801701362ac200bca3500ca2adc0598ab9003a23c43d588eb106a02a40508477025a005c10d90711501028605480b101662ae400e88eb108a22bc31592c504362ad46c3838f052e2a04734919a802f019455b80b31572007447887ab11d622bc054801715664d1c096852504361b8c94180a08167005c3368ab28153005c559866d01362ac45028ab91f3a02ca04dc479002f019455b80b7140a02e4357801715621ac455a8eab0c261a7405487410e4a258c04d828107ee0e84390800d0f0242ac9728a23026902e605d80b9157102ee00b8673156102e60328ab7003a23c43d586e30a4a1e6c00640b7802e0144558401781520dec0328ab70c0a002451a80b71572007469d8f9d11e21eac05c80170dca1b8c07c848b05da3f3a05cc009146a019455b80a9016e2ae47ce8a05003a23a439586050d5e1ac455a824b15023a34006800f2156340a05bc0a91a9e002451a8a81068e419c71f8a048153294c05b8ab1015a2ae400687870e460f8c540834901522acc0048e3f146a419c50240b7817602b60338ab100a202cc016874900ce2ac40328a5315522adc0548ab320ae086c1408477140a1ccc3a688eb106a3fc430988e91fd220840568e8f0fea14a435786b7001a3aac23090ab052e2ab455587f11a060b2c24883810ad615bc2ed8cf2815b00b40338ab100ca294c5548ab701522acc82b821b0502281410e87330e9a23ac41a8ff1009a0d1447887ab108a23a44ae8315063a0b1c16080ad0a5200343c0800f155a363454083db0b7e068c3068e8c815b184c34f85c10dc61abc4b38eab09d613947c48d370c76356a054c66d1572199c0338ab081431abc7408ab480cb00340328671014219d455c40a180120bec55840478abe011a04fcd0b149d026e15f87410c2642c43928235051209d407088e507f901663878725210d006e00d80588133006c6764095803635ba047c01b0cb9023600d80b88103006c9a2407180364b8202ec01b180d016e00d8fda80a7006c47b40278cea009a025c7370e46256c8a685a321560e440298f36804f2bd40138e3f001228ec01c8a10804f38fc5568625001228ec50880270cda098c57884db150d009e0048a3b004e0fc4543403986361ae426b88591a1100d63c08cd08063033406780a8804b0fec64f402180360c6c6da8f8d05b221bc37d80f70a5204ca005c50d0a22140415f800b004a01c40258039004213a402d40218a221434005802500e2012c018838d031a00843468c79076e16c2018c5110a02143401280710096063415f803900421a34018803520d2058c02e8761011a1d64040408d831a41a4729405d806e1a24480805d0de6331202ec769006f1d743b2844f21e100d6090812309d2016c3904031831a1d4c2bc85b080431444280850d004a01c4025818d00421c5c1cb857900620b540b340218a021444286802500e2012c15f803909d2016c0c6875900420aec01882db183a16d2010c09b00ba00d4010803702423294271405d831a41a4169914b08cd016e5ac8bbb05862f0a01cc18d06161a4415b8035007241a4271800f195616d2025c2bf1e5e012c46384e903d63b3a025c4e9124100960128f530aee065a012c05b004a047c08b8e791bca2674759402580b63ce45f5818d057e41a47b3802500ba37b402581671cf23acc1bd8393072e3c2486c84111bca3c9c4a187210b9a3ef202ec05b1e722fac15f85730af2023479382c30582356476c809500ba04c2046c5790ae60634834805b17d6250c185844518f236043aa83e106b5009601c805b17d6063415f808d0ae615e40128f2712860c2c15b841b18f21a2c1f089010b6a1d5c8714025804a2fac15f82c30582356476c84f1015a0a8a046c025007206348348f671bda059c73c8eb306f6)))) (q (q (ReplayFast.packedGroup 6 0xb40228b9909662e5c27284f117362d34285804916e200cc5b1805516fd01260038b9105de1c9439381df19e61ef43f48b62808b001c5c880f10ca60e1c5c7803f16e214b40ba8b7e807f1c8c0c69214806b00d402686330022001c016803f008a2d045e38bef09662f942788b5d17ae087c13e8bb0808b00b40088007008a2ccc59b8b3b05de01bc2588b3909ca13c459e8b250a16012407582c7202e07545954045805a001c3b287230ec612fc25c8be1178613c41738b59058e0f7c0b68176807f2cb45cc84b9173d00ee5d5821f16ad00d6026870d0eba19343ba402982da001c0c8818d164e2d9c5b28b6b0c722d82008c28904ea00a45e78b3500d2001c5de80f10e4a1c9c00082ed182a35a45e884e5007200445e9803f057e142c1ef9017170a07b46074029a03a005459a8bd1096600b200ac7250e46024a003c035000e00543b18325200e3efc73f8007002a1d8c7df8325200e13dc7d687250e4e00440224007851e2f44147802d096e2f5401684b3051e01e4003802907be00e65e784f116a500a600a816d0051001e14282bf002a00e4148803b1f5a3efc2448f730c6601145968b39167a09e40cb8b2f168a021c9798b31000e203a022c0150076122402280150e460a3c37e819704be012c0b6867d1ca1012e2f28b85020a1c343ae81fb0866459c3ba4045808a010c5cb403b803e1c943b28723051e1bf433b90a50096004a01cc039051e2f5201cc291007605b401687250e460a3c13c8057007219da025c2ad04b1007e3928763003d011e5ec856716e900ee00a8723051e0a4400e89e9005300a401d4035851e00d2014cb35170a1d943ae87630e4e00a40bd81e50786029201dcb850eca1d743b18b35005205ec73280a4806b0a4459a402980962dd200ac27905220054195803b005a011c06a80df094600a41478034808f0054166803b005a0a44028801500da05b41e38047198a019c5ea406d81a20a4400a833b06561d943ae806d0bca0a141478b93166a11345c2914f089501b6391828f0169014619e8015807619ac01d875d00a2034c18f8279002a041401491671c8d00561478bd5002a05b401d802d052209e41478067850a015e3198b3500022e4c07984b721262f443d9864d205e4bcc5ed4015807600b41488279051e0144319855f0e462f5405a8b35000203cc25b84c100ae2f445eb8bcd0c9a15dc5ed8b750a12005202bd167020a1e6a028c0570eba00ec028899900ce07a4142828f052201b439180b516ea2e4c59a8b850bca1f62036c02d0e4a17f4662815d032a111c5ea84a1166a12f43cc8bce80cf17d4199405780761d7429a405180ae058401d871300a1015e386871300ae0c0c1808ff880af00ec1358057001a018e3ae85fe80af1c943b1801f00531c3c38680290891014614781cc807700ec026c7250e4619da025cb3502ea2e12023c5a51dc900ee1488039851e1d8c59a86fd17aa00b425e84b7179e2f448ee900709f500d659a803197aa12dc5e8402d834a19cc00e8ad8804f38fc0048675034a168c3c0802d004219b42348031007224fc0238225005a19b450b8605001e009c2d18ce5141e1e0401084690b5216243918073009627dc539807d006a05ac1bb814306a21a7c8054035834a1c8c01a8e4500760d0c03188930b7639ca025c37b0296015a023c66d001210cc52289f301120c6c3028e031e5e189c14882bd020a11dc04e4031801200c451c8491011100e63c080210b4619b423481a50b521c8c00780091d9e0a2c00884411ad2423c134814d196a24bc0af805506f100c60f88039145500b6006801d161238f43368675160e2c0c00e8b090efa0084016804b08d200c400e8b09034a012c5718491076e00244f08e45004201ec4bd8723251602cc3be800f0dbe01f401a803b06aa018c5458e3b142a0c6c64c8f2f160a0af407e80af0bbe071201dc1a500421ec413f8cb502d205c42ba8dcc806b069401083590286054c1d14031803a2c24016804b12f61c8c01083b7036a29cc6f68377014e0d4405581c4805b007458483c514ca06944f08b03003a2c243be802115c611a40e584910b26052c0238e44803b0034018801d0f021f543c58749005a184433b4031806a1e2c3c0801d0faa1d24203901b001e29cc018824d0ced0076026803b229a102400e802d05f21e0404d8021015a336c71b874d11d623a404f847b10ae20d441e89f713723fc40b7806c809b00ec8a68409003a1e2c04d8009131a29140568a6b068a215c802813d13ce1ebc71b403b80a201343c5809b0012263400e802d015a2a440338a6b143601d4423885b1bf200ea026c0510142019c312801d013602b4004802d0cf21e2c3c0800f0bca00843a6803b11d623a423d80b7108a20f44fb804d0fa5028600e872d0e5e297a028c01d005a0144033c01d0f161e0404d8021001202b4050872d00ce28547d48b0680cf007403340a1941e28e47ce8ae280a31c9434e82c8803b00d43c5800f00a2028405480b914362bd400e88eb108a2a445888347200216fc33380a3161902e600e800f013602e4508809b003a014405080a9016e02e41a38a190176199c50b40bb803a23ac46080a30b7a4aea05cc781004211ec00b40b78f0200844fe847b150102a60288a7321620d4406687812162275a028c01d0f161e0404d80210142) (ReplayFast.packedGroup 6 0x4400187250e4619dc13f828b0c6619340008b9317a20bb410f81ff0a0a12d45a9805b17ae4bbc0c58b8503a62dd200ac0030022001c5de87250e4600b414580150cee2e4c5e8827f0c66000410f904316a600e440b92ef09d2115c258887117a62f5c285818b008e126a008c53b00c5000e001802b00222cd400d80111682007c594818d006d0046017801f0036000c003875d0ec61bfc36f87250e1a1c8c388806920fa00d4008803b154212dc25e8029113a06e42bf803117e22f0c2da90690a0e17945ef80330a6500ee5fb80378eba1c8c2614011800e000c3ae87630dfe007c0178035003600dc5fb8577031a004201bc0031542001c001875d0ec61bfc00f802f006a006c3868711097a00a40dc857f031a00c2014cbe50aee00a201acb7b088e00b40dc84bd16ed00ce44182ef011900be00d8003000e1d743b186ff0e46065c019802f0059007e00d8003000e1d743b186ff005a007c0cb8035005f41fc3ae8723005d00d600f801b0eba1c8c019cb41005f17fc2d5402997c22f8c25b8b38803f1d8c00380030cd6050422391dd0eba1bfc0dc84f68037162400d4003800600b200dc5f90019002e00e8b14800700bc00f800b0e4a1c8c0018b3f165e03e4176801b167200a4596867703fe18cc81f821f101e205c8318b2510f221c480384eb16762cf4282845d092a276424d85db168500a6001902c8037000c816800b00062cfc2578b3b0e4a1c8c33b864d168a142431984bb168200bc07c801f165e001c14a8b2d007e00a40404003805e007c00580070e4a1c8c83e8003175e006c5f1905909662fdc5f686770c662f54144803f173a2dec821902f0f66424c0ba8b8a8037002c001801b17da12e45fb803305122f52019c7250e46002c33b863300362fb400f8baf000e41f40178b9d2086087c40b902f16b621c43d984eb21262fd40b6845d0a1616c42af849a80371c94005801f175e00bc3b18463200e35a485d8b5b173a18cc10f4003805e007c25e84b700062eac5d69007182a06e45a78b8f176a0bc49024003896e12f40018289179e30545e84003805e0bb426084bd003e002c00387250e460a5433b800300362e5c5cf8463200e06e401f8799169a2e8c5d08b7116c614240f08cf2800718cc17684b7098212f4003907d2086203c831902f20321f043d9909300063afc5f2864d007e2fa45bb850900e22f9a001c16d0e4a1c9c44e85df20ee000c5b78b5902e213ac5bc8beb20d2140c5f8805d17bd000e0b687270e4a177c3b19007064a000c5ae857702e22d22017c01f0016001c3928723178a2ccc5d2907d005e1ecc817802d097a12dc5e08bc3182a06e433b8b9120963d0a017c0070e4a00bc809895f010602145c88b51008205b45b38bbd01620242017c007028e2f043928763098212dc5e38bc308c6401c3cc832516ce08ac2bb817116e500a659481d31655007e02680290016194c13e8010803742745ce4011806200b2005c00b1bd60032005c00b0022001c392870d0eba1c8c3b9801f0cee005424f83b50722006a00fc0350e1a1d743b9851b006600b40058011000e1c9438987650e461d8c3888677002a193c31986d3093e018400f8bc317062e94259851101de075c5e081f7176e14f4278893705ce405200fc7110e1a1c8c030801f0c661c3c078803716fe2e645c781d70a220bb4017855f0ace01940458b70806f03c4386875d0ee6146c00e802d006e03fc61e84f121e205b47ca87b3205e011482184b3175500de00387650ec60b9c01b82c7169e2d2c5ac82ed03fe075c288805a806f1c8c50e40358066004401680070e4a1c343ae872317421dcc5e48677002a193c3198bf1176612cc10f8be709e22d7a019cb2b168600a40eb87250e4619dc3198011165a001c5998b2f043e0254592850d09d22cf2005c00b00222cb459b8007166601343198b2b03aa00a4597821f012a2c942748b3d0a1a2d0a014c27d1669002e0198035009a18cc0088007001600dc01d85e5005206541c3801a8053001c3b2875d089e1c34389827d074a43c40b68029008603c47ca87b30f7240bc400904317662e045d481e30185010e0038bbf17062e9403b8b7280771c8c2da85ab00be06542af827d0052010c01d85428087010c00380e501fe01fc3d987b5206a40bc3e08049177e40945b94049a08641dc5a74045800e2f0c8218bac8077146422340378256001c38687130076194c1c383a5005200da01dc007005a006c0b68191093e00ec2598bd08077001c0228bc300762f82022c007008a2efc5c18bcb16e6144c17e8052808b01a47ca87b300762f745c38be90a26023a01dc4f11f2a1ed43e0804320ee2d548b98b4a80371c8c22385b080171c94391802d006600d40268633000e1d9439380490b6215dc00585df022e08ec0e48e57212e006c259803b1781006e0038bc317be2e247c18b58801700d439180490b6215dc2da85e5005a00cc2c480070e1a01142598bc317be2f440278b8916de2fc4177827d03aa10d40bd822f00b2002c00d4045806a1c8c02485b10aee157c0268633000e012c13e804517c22f745e08b8717ce2eac17780f103aa1444017404b808a2f3a024c02d0066010c01a804d0022001c0b6818d030e0e1c24f804517a212cc5ee8bc117d22e1c0ea8098808b1d946be4033806a01340088727172a)) (q (ReplayFast.packedGroup 3 0x30e439b914b08560fec80d8a068003007c00780191bd6168c2d4800919523ef468a851b0e6e452c72a801b00461c74012800109ca19948918372804b009408c82bb0d02001e00381c309f90096004806b047649d415d84fc80470044001813f00460d7a00fc6ef1a2900666f587371a2a146c013914b18721e2c00c84f109d213cc00380250eb2007c332837317f60a0200fc01f1bd500660e28019012e281a013d295187a03fc70e40138a36041420e8012803f009c00b4001800215d200dc0011eb100560008e3a8023000408d400780022402001c72100034074000829300050006006802d000e2ef400a8bd501f2) (q (ReplayFast.packedGroup 2 0x1e1c2ff40019bd600b42d185a91caa003c39b800922963454009801907a232a47d68fbd0046006c000837b000e00440018e19047604fc1c48399007a057c1b18c95181a0012003c66d1bd600642d480091952345428d800f0b463ef400f8023000200943cc83730d0e1a3400340258e3a0d9c30983728047) (ReplayFast.packedGroup 1 0xd000200341dd8781002a000c002800b002e0c6c0108c290ee61ddc357840902ad00163c5800c8007007450e40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35892 : (runProg 6 (evenMask 217) (s35892,get4 s35892 0) p35892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h80 h84 h100 h102 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z5231,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6717,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2506 u80 80) u110 110),Z7183,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩⟩,⟨⟨Z163,Z3670,Z163,Z163⟩,⟨(R u84 Z1007 84),(R (R Z5511 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1744 102),(R Z6808 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7400 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z3923,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R (R Z5772 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z6895,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R (R Z7594 u28 28) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4572 u42 42) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1361,(R Z6298 u80 80),Z1361,Z1361⟩,⟨(R Z2237 u111 111),(R Z7058 u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7829,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z5283,Z873,Z873⟩,⟨(R u127 Z1589 127),(R Z6738 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2551 121),Z7208,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3752,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1046,Z5574,Z1046,Z1046⟩,⟨Z1805,(R Z6829 u28 28),Z1805,Z1805⟩,⟨(R u126 Z2807 126),(R (R Z7446 u28 28) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4038,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5850,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),(R Z6935 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7645 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,Z4649,Z599,Z599⟩,⟨Z1390,(R Z6390 u111 111),Z1390,Z1390⟩,⟨(R Z2268 u42 42),Z7084,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R (R Z5377 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1637,Z6757,Z1637,Z1637⟩,⟨(R Z2635 u52 52),Z7244,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3803,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5634,Z1077,Z1077⟩,⟨Z1836,Z6848,Z1836,Z1836⟩,⟨(R Z2849 u63 63),(R Z7491 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z493,Z4291,Z493,Z493⟩,⟨Z1232,Z6014,Z1232,Z1232⟩,⟨Z2076,Z6985,Z2076,Z2076⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7723,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u78 Z686 78),Z4794,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1434 84),Z6502,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2304 46),Z7120,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R (R Z5465 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1675 1),(R Z6785 u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2659,(R Z7275 u111 111),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z332 71),Z3839,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R (R Z5754 u42 42) u106 106),Z1125,Z1125⟩,⟨Z1914,Z6873,Z1914,Z1914⟩,⟨Z2888,Z7553,Z2888,Z2888⟩⟩,⟨⟨Z538,(R (R Z4431 u42 42) u106 106),Z538,Z538⟩,⟨Z1288,Z6102,Z1288,Z1288⟩,⟨Z2194,Z7027,Z2194,Z2194⟩,⟨(R u126 Z3203 126),(R (R Z7760 u28 28) u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4862 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1478,Z6602,Z1478,Z1478⟩,⟨(R Z2426 u63 63),(R Z7149 u111 111),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,(R Z6721 u28 28),Z1553,Z1553⟩,⟨(R u57 Z2515 57),(R Z7189 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u84 Z184 84),Z3692,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5544 u42 42) u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1767,Z6812,Z1767,Z1767⟩,⟨Z2748,(R Z7412 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z387,Z3951,Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R Z5777 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6900,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z7612,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z580,(R (R Z4578 u42 42) u106 106),Z580,Z580⟩,⟨Z1368,(R Z6322 u80 80),Z1368,Z1368⟩,⟨Z2242,(R Z7069 u80 80),Z2242,Z2242⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z5298,Z884,Z884⟩,⟨(R u127 Z1594 127),Z6743,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7217 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z287 78),Z3762,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1056,(R (R (R Z5588 u42 42) u100 100) u106 106),Z1056,Z1056⟩,⟨(R Z1815 u100 100),Z6833,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7452 u28 28) u80 80),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z436,(R (R Z4215 u42 42) u106 106),Z436,Z436⟩,⟨Z1212,Z5962,Z1212,Z1212⟩,⟨Z2036,(R Z6942 u80 80),Z2036,Z2036⟩,⟨Z3018,Z7669,Z3018,Z3018⟩⟩,⟨⟨(R Z621 u14 14),Z4666,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1422 84),Z6414,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2287,Z7096,Z2287,Z2287⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z5398,Z907,Z907⟩,⟨(R Z1653 u80 80),(R Z6761 u111 111),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2643 116),(R Z7252 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3823,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5650,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1844 u52 52),Z6852,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2854,Z7508,Z2854,Z2854⟩⟩,⟨⟨Z500,(R (R Z4331 u42 42) u106 106),Z500,Z500⟩,⟨(R u57 Z1248 57),Z6034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),(R Z6993 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,(R Z7741 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4811,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u84 Z1438 84),(R Z6522 u111 111),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7127,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5469 u42 42) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1695 65),(R Z6789 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2697 116),(R Z7284 u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3858,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R (R Z5758 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u102 Z1954 102),Z6880,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7563,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z544,(R (R (R Z4474 u42 42) u100 100) u106 106),Z544,Z544⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6130 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2209,Z7039,Z2209,Z2209⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7778,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4866 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1487,Z6626,Z1487,Z1487⟩,⟨Z2461,Z7154,Z2461,Z2461⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5269 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1574,Z6726,Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z7194 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5548 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1773,Z6817,Z1773,Z1773⟩,⟨Z2761,(R Z7418 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),Z3982,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5783 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z6909,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z7619,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z588,(R (R Z4583 u42 42) u106 106),Z588,Z588⟩,⟨Z1373,Z6358,Z1373,Z1373⟩,⟨Z2250,(R Z7074 u80 80),Z2250,Z2250⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R (R Z5330 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1600,Z6748,Z1600,Z1600⟩,⟨Z2611,Z7223,Z2611,Z2611⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3778,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1064,(R (R Z5611 u42 42) u106 106),Z1064,Z1064⟩,⟨Z1820,(R Z6839 u28 28),Z1820,Z1820⟩,⟨Z2826,(R (R Z7465 u80 80) u111 111),Z2826,Z2826⟩⟩,⟨⟨(R u78 Z467 78),Z4231,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1219 84),Z5982,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2052 u38 38),(R Z6961 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3032 57),(R Z7693 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4702,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1426,Z6434,Z1426,Z1426⟩,⟨(R (R Z2292 u100 100) u106 106),Z7101,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z5428,Z915,Z915⟩,⟨(R Z1657 u80 80),Z6773,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2647 116),(R Z7262 u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3827,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R (R (R Z5666 u42 42) u100 100) u106 106),Z1105,Z1105⟩,⟨(R Z1895 u38 38),(R Z6860 u111 111),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u127 Z2860 127),(R Z7526 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z515,Z4362,Z515,Z515⟩,⟨(R u121 Z1270 121),Z6058,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2105 u42 42),(R Z7000 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7747 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4828 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R Z6542 u28 28),Z1447,Z1447⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7132 u28 28),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z5476,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1703 65),Z6795,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7322 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3862,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R Z5763 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1963 102),Z6887,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u116 Z2911 116),Z7581,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z548,(R Z4506 u100 100),Z548,Z548⟩,⟨Z1328,Z6178,Z1328,Z1328⟩,⟨Z2217,(R Z7043 u28 28),Z2217,Z2217⟩,⟨(R u127 Z3255 127),Z7799,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z777,Z4901,Z777,Z777⟩,⟨(R Z1497 u125 125),(R Z6642 u111 111),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u46 Z2469 46),Z7159,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z5273 u42 42) u106 106),Z859,Z859⟩,⟨(R u127 Z1583 127),Z6731,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2544 121),(R (R Z7199 u80 80) u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3732,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5568,Z1032,Z1032⟩,⟨Z1790,Z6822,Z1790,Z1790⟩,⟨(R Z2770 u125 125),(R Z7437 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4014,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,Z5808,Z1196,Z1196⟩,⟨(R u71 Z2010 71),Z6916,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z7636,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4610,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1378,Z6374,Z1378,Z1378⟩,⟨Z2260,(R Z7078 u80 80),Z2260,Z2260⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5373 u42 42) u106 106),Z897,Z897⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6752,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2630,Z7234,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z308 7),Z3786,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1073,(R (R Z5615 u42 42) u106 106),Z1073,Z1073⟩,⟨Z1827,(R Z6843 u28 28),Z1827,Z1827⟩,⟨Z2837,(R Z7474 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4273 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1224,Z5998,Z1224,Z1224⟩,⟨(R u102 Z2059 102),Z6967,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z3047 121),Z7712,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z644,(R (R Z4774 u42 42) u106 106),Z644,Z644⟩,⟨Z1430,(R Z6454 u28 28),Z1430,Z1430⟩,⟨(R u46 Z2297 46),(R Z7108 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,Z5436,Z935,Z935⟩,⟨(R u1 Z1666 1),(R Z6780 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,(R Z7269 u111 111),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z3832,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,(R (R (R Z5670 u42 42) u100 100) u106 106),Z1116,Z1116⟩,⟨(R u102 Z1902 102),(R Z6866 u111 111),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2868 127),Z7546,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z523,Z4411,Z523,Z523⟩,⟨(R u121 Z1277 121),Z6074,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z7016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3117 116),(R (R Z7751 u28 28) u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4842 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6558 u28 28) u111 111),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2412,Z7140,Z2412,Z2412⟩,Z3413⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5494,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1715,Z6800,Z1715,Z1715⟩,⟨Z2719,Z7377,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R (R Z5768 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6891 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u116 Z2916 116),(R Z7590 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z555,(R (R Z4567 u42 42) u106 106),Z555,Z555⟩,⟨Z1340,Z6206,Z1340,Z1340⟩,⟨Z2225,Z7048,Z2225,Z2225⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7814,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z783,Z5219,Z783,Z783⟩,⟨(R u126 Z1535 126),Z6713,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7167 u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3475,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z819 1),Z5233,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u126 Z1544 126),Z6718,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z7184,Z2507,Z2507⟩⟩,⟨⟨(R Z164 u20 20),Z3689,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),(R (R (R Z5522 u42 42) u100 100) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1757 102),Z6809,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7403 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3927 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R (R Z5774 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z6896,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z7596 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z574,(R (R Z4574 u42 42) u106 106),Z574,Z574⟩,⟨(R Z1363 u28 28),(R Z6306 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2238 u111 111),Z7061,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7837 u111 111),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3530,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,Z5286,Z881,Z881⟩,⟨Z1590,Z6740,Z1590,Z1590⟩,⟨Z2556,Z7210,Z2556,Z2556⟩⟩,⟨⟨(R Z270 u38 38),Z3754,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1049,Z5577,Z1049,Z1049⟩,⟨Z1808,Z6830,Z1808,Z1808⟩,⟨(R u126 Z2809 126),(R (R Z7448 u28 28) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4042,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z5857,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2024 u111 111),(R Z6938 u80 80),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7648 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,Z4661,Z615,Z615⟩,⟨Z1391,Z6398,Z1391,Z1391⟩,⟨Z2274,Z7088,Z2274,Z2274⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R (R Z5378 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1641,Z6758,Z1641,Z1641⟩,⟨(R Z2637 u52 52),(R Z7249 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3805,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5635,Z1079,Z1079⟩,⟨(R Z1839 u52 52),Z6849,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2850 u63 63),Z7494,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z496,Z4306,Z496,Z496⟩,⟨Z1235,(R Z6018 u111 111),Z1235,Z1235⟩,⟨(R Z2081 u100 100),Z6987,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3058 121),(R Z7727 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4796,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1435 84),Z6506,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2306,Z7121,Z2306,Z2306⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R (R Z5466 u42 42) u106 106),Z943,Z943⟩,⟨(R u65 Z1689 65),(R Z6786 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7278,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),Z3840,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R (R Z5755 u42 42) u106 106),Z1126,Z1126⟩,⟨Z1923,Z6874,Z1923,Z1923⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7557,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z540,(R (R Z4432 u42 42) u106 106),Z540,Z540⟩,⟨Z1296,Z6114,Z1296,Z1296⟩,⟨Z2196,(R Z7031 u111 111),Z2196,Z2196⟩,⟨(R u126 Z3204 126),(R (R Z7763 u28 28) u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4863 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1481,Z6610,Z1481,Z1481⟩,⟨(R Z2427 u63 63),Z7151,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5248 u42 42) u100 100) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1554,Z6723,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z7191 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z189 u100 100),Z3696,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5545 u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1768,Z6813,Z1768,Z1768⟩,⟨Z2749,(R (R Z7413 u28 28) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z389 1),Z3955,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R Z5779 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z6902 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7613,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z581,(R (R Z4579 u42 42) u106 106),Z581,Z581⟩,⟨Z1369,(R Z6330 u80 80),Z1369,Z1369⟩,⟨Z2247,(R Z7070 u80 80),Z2247,Z2247⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z5299,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1595 127),Z6744,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7219,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3763,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1058,(R (R Z5608 u42 42) u106 106),Z1058,Z1058⟩,⟨(R Z1816 u100 100),Z6834,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2816 126),(R Z7461 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,(R (R Z4216 u42 42) u106 106),Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z5970 u80 80),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2047,Z6946,Z2047,Z2047⟩,⟨(R u57 Z3020 57),Z7674,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4679,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1423,Z6418,Z1423,Z1423⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z7097 u28 28),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z5403,Z908,Z908⟩,⟨Z1654,Z6763,Z1654,Z1654⟩,⟨(R u116 Z2644 116),(R Z7253 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3824,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5663 u42 42) u100 100) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1871,Z6856,Z1871,Z1871⟩,⟨Z2855,Z7515,Z2855,Z2855⟩⟩,⟨⟨Z503,Z4341,Z503,Z503⟩,⟨(R u57 Z1254 57),(R Z6042 u80 80),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2099 57),(R Z6994 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7743 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4816 u42 42) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1439,Z6530,Z1439,Z1439⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7129 u28 28),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5470 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1698 65),(R (R Z6790 u80 80) u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7289,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3859,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R Z5759 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1957 102),Z6884,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7568 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z545,(R (R (R Z4476 u42 42) u100 100) u106 106),Z545,Z545⟩,⟨Z1317,Z6134,Z1317,Z1317⟩,⟨Z2210,Z7040,Z2210,Z2210⟩,⟨(R u127 Z3242 127),Z7783,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4869,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1490,Z6630,Z1490,Z1490⟩,⟨Z2463,(R Z7155 u111 111),Z2463,Z2463⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z5270 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1578 u63 63),Z6727,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2538 121),(R Z7195 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5549 u42 42) u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1787,Z6818,Z1787,Z1787⟩,⟨(R Z2766 u125 125),(R Z7419 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z3986,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1184,(R (R Z5784 u42 42) u106 106),Z1184,Z1184⟩,⟨(R u7 Z1996 7),Z6910,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z7623,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z592,(R (R Z4584 u42 42) u106 106),Z592,Z592⟩,⟨Z1375,(R Z6362 u28 28),Z1375,Z1375⟩,⟨Z2251,(R Z7075 u80 80),Z2251,Z2251⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5333,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1606,(R Z6749 u80 80),Z1606,Z1606⟩,⟨Z2613,(R Z7224 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3780,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R (R Z5612 u42 42) u106 106),Z1067,Z1067⟩,⟨Z1822,(R Z6840 u28 28),Z1822,Z1822⟩,⟨Z2828,(R Z7468 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z469,Z4238,Z469,Z469⟩,⟨(R u84 Z1220 84),Z5986,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2054 u38 38),Z6964,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z3033 57),Z7705,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4711,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1427,(R Z6438 u111 111),Z1427,Z1427⟩,⟨(R Z2293 u100 100),Z7102,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3611,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R Z5433 u42 42) u106 106),Z917,Z917⟩,⟨(R Z1658 u80 80),Z6774,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2649 116),Z7265,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3828,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,(R (R (R Z5667 u42 42) u100 100) u106 106),Z1107,Z1107⟩,⟨Z1897,Z6863,Z1897,Z1897⟩,⟨(R u127 Z2862 127),(R Z7527 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z518,(R (R Z4383 u42 42) u106 106),Z518,Z518⟩,⟨(R u121 Z1271 121),(R Z6062 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z7002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3107,(R Z7748 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z710 7),Z4836,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,(R Z6546 u28 28),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7133 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z5478,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1704 65),Z6797,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7355 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3863,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R (R Z5764 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1966 102),Z6888,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2912,Z7584,Z2912,Z2912⟩⟩,⟨⟨Z550,(R (R Z4554 u42 42) u106 106),Z550,Z550⟩,⟨Z1336,Z6190,Z1336,Z1336⟩,⟨Z2219,Z7045,Z2219,Z2219⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7808,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5198 u42 42) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1498 u125 125),Z6650,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2472,Z7162,Z2472,Z2472⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z5274 u42 42) u106 106),Z864,Z864⟩,⟨Z1585,(R Z6733 u80 80),Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z7202,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3742,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,Z5569,Z1038,Z1038⟩,⟨Z1791,Z6823,Z1791,Z1791⟩,⟨(R u126 Z2800 126),(R Z7439 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4018,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,Z5811,Z1197,Z1197⟩,⟨(R u71 Z2013 71),Z6925,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z7639,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z596,Z4612,Z596,Z596⟩,⟨Z1379,Z6378,Z1379,Z1379⟩,⟨Z2261,(R (R Z7079 u80 80) u111 111),Z2261,Z2261⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(R (R Z5374 u42 42) u106 106),Z899,Z899⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6753,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7240,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z309 7),Z3787,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,Z5621,Z1074,Z1074⟩,⟨Z1829,(R Z6844 u28 28),Z1829,Z1829⟩,⟨Z2838,(R Z7475 u80 80),Z2838,Z2838⟩⟩,⟨⟨Z480,(R (R Z4274 u42 42) u106 106),Z480,Z480⟩,⟨(R u84 Z1225 84),Z6002,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2070 102),(R Z6968 u111 111),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3048 121),Z7713,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z651,Z4782,Z651,Z651⟩,⟨(R u84 Z1431 84),Z6466,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2299 46),Z7110,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5444 u42 42) u100 100) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1668 1),(R Z6782 u80 80),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2656,Z7271,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z3833,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,(R Z5673 u100 100),Z1119,Z1119⟩,⟨(R u102 Z1903 102),Z6869,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2869 127),Z7547,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z525,(R Z4422 u100 100),Z525,Z525⟩,⟨(R u121 Z1279 121),Z6082,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z7017,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3120,(R Z7753 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4859 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6566 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2414,Z7145,Z2414,Z2414⟩,Z3415⟩⟩,⟨⟨⟨Z156,Z3665,Z156,Z156⟩,⟨(R u84 Z1004 84),Z5496,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1728,Z6802,Z1728,Z1728⟩,⟨Z2735,Z7379,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),Z3875,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R (R Z5769 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6892,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u116 Z2921 116),(R Z7591 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z557,(R (R Z4568 u42 42) u106 106),Z557,Z557⟩,⟨Z1341,Z6214,Z1341,Z1341⟩,⟨Z2230,Z7049,Z2230,Z2230⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7819,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z784 u14 14),Z5220,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6714,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R (R Z2502 u80 80) u110 110) u111 111),(R Z7173 u80 80),(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R (R Z2502 u80 80) u110 110) u111 111)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R (R Z5237 u42 42) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6719,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u57 Z2509 57),(R Z7185 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z166 u20 20),Z3690,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5542 u42 42) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6810,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2745 u61 61),(R Z7406 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z3939,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R (R Z5775 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6897,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z7608,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z575,(R (R Z4575 u42 42) u106 106),Z575,Z575⟩,⟨(R Z1364 u28 28),(R (R Z6310 u28 28) u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2240 u111 111),Z7063,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u126 Z3301 126),(R Z7843 u111 111),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5295,Z882,Z882⟩,⟨Z1591,Z6741,Z1591,Z1591⟩,⟨Z2560,Z7211,Z2560,Z2560⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3756,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1051,Z5581,Z1051,Z1051⟩,⟨(R Z1813 u100 100),Z6831,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7449 u28 28) u80 80),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4213 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z5954,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,(R Z6940 u80 80),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7653,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z618,Z4662,Z618,Z618⟩,⟨Z1393,Z6406,Z1393,Z1393⟩,⟨Z2275,Z7090,Z2275,Z2275⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R (R Z5379 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1643,Z6759,Z1643,Z1643⟩,⟨(R u116 Z2640 116),(R Z7250 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3806,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5640,Z1082,Z1082⟩,⟨(R Z1842 u52 52),Z6850,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2851 u63 63),Z7497,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z497,(R (R Z4329 u42 42) u106 106),Z497,Z497⟩,⟨(R u57 Z1239 57),Z6026,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6988,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z7729,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z4803 u42 42) u106 106),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1436,Z6514,Z1436,Z1436⟩,⟨Z2310,Z7122,Z2310,Z2310⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R (R Z5467 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1692 65),(R Z6787 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2694 116),Z7279,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,⟨Z1127,(R (R Z5756 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u102 Z1951 102),(R Z6875 u111 111),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7558 u111 111),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z541,Z4442,Z541,Z541⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6118,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z7033,Z2198,Z2198⟩,⟨(R u126 Z3206 126),(R Z7765 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4864 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1484,Z6614,Z1484,Z1484⟩,⟨Z2454,Z7152,Z2454,Z2454⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z5250 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1556,Z6724,Z1556,Z1556⟩,⟨(R u57 Z2521 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3703,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5546 u42 42) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1770,Z6814,Z1770,Z1770⟩,⟨Z2757,(R Z7415 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z392 1),Z3959,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R (R Z5780 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6903,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z7614,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z582,(R (R Z4580 u42 42) u106 106),Z582,Z582⟩,⟨Z1370,(R Z6334 u80 80),Z1370,Z1370⟩,⟨Z2248,(R Z7071 u80 80),Z2248,Z2248⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z5300,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1597 127),(R Z6745 u111 111),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u116 Z2598 116),Z7220,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3775,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1060,(R (R Z5609 u42 42) u106 106),Z1060,Z1060⟩,⟨Z1817,Z6835,Z1817,Z1817⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7462 u80 80),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z443,Z4218,Z443,Z443⟩,⟨(R u84 Z1215 84),Z5974,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2048,(R Z6949 u28 28),Z2048,Z2048⟩,⟨(R u57 Z3021 57),(R Z7689 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z625,Z4683,Z625,Z625⟩,⟨Z1424,Z6422,Z1424,Z1424⟩,⟨(R (R Z2290 u100 100) u106 106),Z7099,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z5405,Z909,Z909⟩,⟨(R Z1655 u80 80),(R Z6769 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2645 116),Z7257,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3825,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5664 u42 42) u100 100) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1893 u38 38),Z6857,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2856 127),Z7518,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z512,Z4343,Z512,Z512⟩,⟨(R u121 Z1265 121),Z6046,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),(R Z6997 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7744 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4822,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u84 Z1440 84),(R Z6534 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7130 u28 28),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R Z5471 u42 42) u106 106),Z958,Z958⟩,⟨(R u65 Z1700 65),Z6793,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7313,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3860,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R (R Z5761 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1960 102),Z6885,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u116 Z2909 116),Z7574,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z546,(R Z4478 u100 100),Z546,Z546⟩,⟨Z1322,Z6138,Z1322,Z1322⟩,⟨Z2212,Z7041,Z2212,Z2212⟩,⟨(R u127 Z3244 127),Z7787,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z764,Z4872,Z764,Z764⟩,⟨(R Z1495 u125 125),Z6634,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u46 Z2465 46),Z7157,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z5271 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1579 u63 63),(R Z6728 u111 111),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),(R Z7197 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3725,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z5560,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,(R Z6819 u28 28),Z1788,Z1788⟩,⟨(R Z2767 u125 125),(R Z7430 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4002 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1186,(R (R Z5786 u42 42) u106 106),Z1186,Z1186⟩,⟨(R u7 Z1997 7),Z6912,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z7627 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z593 u80 80),Z4594,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1376,Z6366,Z1376,Z1376⟩,⟨Z2252,(R Z7076 u80 80),Z2252,Z2252⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R (R Z5342 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1614,Z6750,Z1614,Z1614⟩,⟨Z2625,Z7230,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z305 7),Z3783,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,(R (R Z5613 u42 42) u106 106),Z1070,Z1070⟩,⟨Z1823,(R Z6841 u28 28),Z1823,Z1823⟩,⟨Z2829,(R Z7470 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u78 Z472 78),Z4239,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1221 84),(R Z5990 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2055,Z6965,Z2055,Z2055⟩,⟨(R u57 Z3034 57),Z7708,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4714,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1428 84),Z6446,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2294 u100 100) u106 106),Z7106,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z928,Z5434,Z928,Z928⟩,⟨Z1659,Z6775,Z1659,Z1659⟩,⟨Z2651,Z7267,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),Z3829,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R (R (R Z5668 u42 42) u100 100) u106 106),Z1108,Z1108⟩,⟨(R u102 Z1899 102),Z6864,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2865 127),Z7541,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z519,Z4396,Z519,Z519⟩,⟨(R u121 Z1274 121),Z6066,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z7005,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z3114 116),(R Z7749 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4839 u42 42) u100 100) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6550 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R Z7136 u28 28),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5484,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1706,Z6798,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7358 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3864,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R (R Z5765 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1969 102),Z6889,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2913,(R Z7588 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z551,(R (R Z4558 u42 42) u106 106),Z551,Z551⟩,⟨Z1337,(R Z6194 u28 28),Z1337,Z1337⟩,⟨Z2223,Z7046,Z2223,Z2223⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7809 u111 111),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z780 u14 14),Z5202,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 Z1530 126),Z6654,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2479 u64 64),Z7163,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,(R (R Z5275 u42 42) u106 106),Z869,Z869⟩,⟨(R u127 Z1586 127),Z6735,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2548 121),Z7204,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,Z3746,Z247,Z247⟩,⟨Z1041,Z5572,Z1041,Z1041⟩,⟨Z1802,Z6824,Z1802,Z1802⟩,⟨(R u126 Z2803 126),(R Z7440 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4022,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1198,Z5814,Z1198,Z1198⟩,⟨(R u71 Z2016 71),(R Z6932 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7640 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z597 u80 80),Z4614,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1386,Z6382,Z1386,Z1386⟩,⟨Z2262,(R Z7081 u80 80),Z2262,Z2262⟩,Z3323⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨(R u84 Z901 84),(R (R Z5375 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1633,(R Z6754 u28 28),Z1633,Z1633⟩,⟨Z2633,Z7241,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z312 7),Z3789,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1075,Z5626,Z1075,Z1075⟩,⟨Z1831,(R (R Z6845 u28 28) u111 111),Z1831,Z1831⟩,⟨(R Z2847 u63 63),(R Z7479 u80 80),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4275 u42 42) u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1226 84),Z6006,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2071 102),(R Z6972 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7714,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u78 Z683 78),Z4785,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1432,(R Z6494 u28 28),Z1432,Z1432⟩,⟨(R u46 Z2300 46),Z7111,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z5446 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1672 1),(R (R Z6783 u28 28) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z7273,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z3835,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R Z5681 u100 100),Z1123,Z1123⟩,⟨(R u102 Z1905 102),Z6870,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2874,Z7548,Z2874,Z2874⟩⟩,⟨⟨Z526,(R (R Z4429 u42 42) u106 106),Z526,Z526⟩,⟨(R u121 Z1280 121),Z6086,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z7018,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3200 126),(R Z7755 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4860 u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1475,Z6570,Z1475,Z1475⟩,⟨Z2423,Z7146,Z2423,Z2423⟩,Z3417⟩⟩,⟨⟨⟨Z159,Z3666,Z159,Z159⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5503,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6806,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7384,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z3881,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R (R Z5770 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6893,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u116 Z2923 116),(R Z7592 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z559,(R (R Z4570 u42 42) u106 106),Z559,Z559⟩,⟨Z1355,Z6218,Z1355,Z1355⟩,⟨Z2235,(R Z7050 u111 111),Z2235,Z2235⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7823,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z811,(R (R Z5225 u42 42) u106 106),Z811,Z811⟩,⟨(R u126 Z1539 126),Z6715,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R Z7178 u28 28),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5239,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6720,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2512 57),(R Z7188 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u84 Z181 84),Z3691,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1010 84),(R (R Z5543 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1765,Z6811,Z1765,Z1765⟩,⟨Z2746,(R Z7407 u80 80),Z2746,Z2746⟩⟩,⟨⟨(R Z386 u80 80),Z3947,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1167 71),(R (R Z5776 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R Z6898 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z7609 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z576,(R (R Z4577 u42 42) u106 106),Z576,Z576⟩,⟨(R Z1365 u28 28),(R Z6318 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2241 u111 111),(R Z7068 u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3534,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z5296,Z883,Z883⟩,⟨(R u127 Z1592 127),Z6742,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7212 u111 111),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3757,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1054,Z5584,Z1054,Z1054⟩,⟨(R Z1814 u100 100),Z6832,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2813 126),(R (R (R Z7450 u28 28) u80 80) u111 111),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4214 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,Z5958,Z1210,Z1210⟩,⟨Z2035,(R Z6941 u80 80),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7667,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4665,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1421,(R Z6410 u28 28),Z1421,Z1421⟩,⟨Z2278,Z7095,Z2278,Z2278⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R (R Z5380 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1650,Z6760,Z1650,Z1650⟩,⟨(R u116 Z2642 116),(R Z7251 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3822,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z5647,Z1088,Z1088⟩,⟨(R Z1843 u52 52),Z6851,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u127 Z2853 127),Z7505,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z499,(R (R Z4330 u42 42) u106 106),Z499,Z499⟩,⟨(R u57 Z1242 57),Z6030,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z6989 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R Z7737 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4806,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u84 Z1437 84),Z6518,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2339,Z7123,Z2339,Z2339⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R u84 Z947 84),(R (R Z5468 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1694 65),(R Z6788 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7283,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3854,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,(R (R Z5757 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u102 Z1953 102),(R Z6878 u111 111),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7561 u111 111),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z543,Z4462,Z543,Z543⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6126,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z7038 u80 80),Z2207,Z2207⟩,⟨(R u126 Z3208 126),Z7776,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4865 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1485,(R Z6618 u111 111),Z1485,Z1485⟩,⟨Z2459,Z7153,Z2459,Z2459⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z5268 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1559,Z6725,Z1559,Z1559⟩,⟨(R u57 Z2524 57),(R Z7193 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3706,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5547 u42 42) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1771,(R Z6815 u111 111),Z1771,Z1771⟩,⟨Z2758,(R Z7416 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z396 1),Z3967,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),(R (R Z5781 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),Z6904,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z7617,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z587,(R (R Z4582 u42 42) u106 106),Z587,Z587⟩,⟨Z1372,Z6350,Z1372,Z1372⟩,⟨Z2249,(R (R Z7072 u28 28) u80 80),Z2249,Z2249⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3548,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R (R Z5317 u42 42) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u127 Z1598 127),Z6747,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 Z2602 116),Z7222,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3776,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1062,(R (R Z5610 u42 42) u106 106),Z1062,Z1062⟩,⟨Z1819,(R Z6836 u111 111),Z1819,Z1819⟩,⟨Z2825,(R Z7463 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4226,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1217,Z5978,Z1217,Z1217⟩,⟨Z2049,Z6955,Z2049,Z2049⟩,⟨(R u57 Z3022 57),(R Z7690 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4686,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1425 84),Z6430,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2291 u106 106),Z7100,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R (R Z5421 u42 42) u106 106),Z910,Z910⟩,⟨(R Z1656 u80 80),Z6771,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2646 116),Z7261,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3826,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1103,Z1103⟩,⟨(R Z1894 u38 38),Z6859,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2859 127),(R Z7524 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z514,Z4347,Z514,Z514⟩,⟨(R u121 Z1268 121),Z6050,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),(R (R Z6998 u28 28) u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7745 u28 28) u111 111),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4824,Z705,Z705⟩,⟨Z1443,(R Z6538 u28 28),Z1443,Z1443⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7131 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5474,Z969,Z969⟩,⟨(R u65 Z1701 65),Z6794,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2703 116),Z7316,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3861,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R (R Z5762 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1962 102),(R Z6886 u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u116 Z2910 116),(R Z7578 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z547,(R Z4486 u100 100),Z547,Z547⟩,⟨Z1326,Z6142,Z1326,Z1326⟩,⟨Z2213,Z7042,Z2213,Z2213⟩,⟨(R u127 Z3246 127),Z7798,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z768,Z4877,Z768,Z768⟩,⟨(R Z1496 u125 125),Z6638,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 Z2467 46),Z7158,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z5272 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1580,Z6730,Z1580,Z1580⟩,⟨(R u121 Z2542 121),(R Z7198 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3727,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5566,Z1023,Z1023⟩,⟨Z1789,Z6821,Z1789,Z1789⟩,⟨(R Z2769 u125 125),(R Z7436 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4010 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,Z5798,Z1191,Z1191⟩,⟨(R u71 Z2007 71),Z6913,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7629,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z594 u80 80),Z4602,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1377,Z6370,Z1377,Z1377⟩,⟨Z2259,(R Z7077 u80 80),Z2259,Z2259⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R (R (R Z5353 u42 42) u100 100) u106 106),Z895,Z895⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6751,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7233,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z306 7),Z3784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,(R (R Z5614 u42 42) u106 106),Z1072,Z1072⟩,⟨Z1825,(R Z6842 u28 28),Z1825,Z1825⟩,⟨Z2832,(R (R Z7471 u80 80) u111 111),Z2832,Z2832⟩⟩,⟨⟨(R u78 Z477 78),Z4246,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1222,Z5994,Z1222,Z1222⟩,⟨(R u102 Z2058 102),Z6966,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7709 u111 111),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u78 Z635 78),Z4722,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1429 84),Z6450,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z7107,Z2295,Z2295⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z5435,Z932,Z932⟩,⟨(R u1 Z1663 1),(R Z6779 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z7268,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,(R (R (R Z5669 u42 42) u100 100) u106 106),Z1110,Z1110⟩,⟨(R u102 Z1900 102),Z6865,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2866 127),(R Z7543 u111 111),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z522,Z4399,Z522,Z522⟩,⟨(R u121 Z1276 121),Z6070,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),(R Z7013 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3116,(R Z7750 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z714 7),(R Z4841 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6554 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z7138,Z2402,Z2402⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),Z5491,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1712,Z6799,Z1712,Z1712⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7361 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3866,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5766 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6890,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2914,(R Z7589 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z553,(R (R Z4562 u42 42) u106 106),Z553,Z553⟩,⟨Z1339,Z6202,Z1339,Z1339⟩,⟨Z2224,Z7047,Z2224,Z2224⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7812 u111 111),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5212 u42 42) u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u126 Z1533 126),Z6674,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2497,(R Z7164 u111 111),Z2497,Z2497⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z871,Z5281,Z871,Z871⟩,⟨(R u127 Z1588 127),Z6737,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2550 121),Z7207,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3750,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1044,Z5573,Z1044,Z1044⟩,⟨Z1803,(R Z6826 u111 111),Z1803,Z1803⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7445 u28 28) u80 80),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4030,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5847,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6933 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7644 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z598 u80 80),Z4630,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1389,Z6386,Z1389,Z1389⟩,⟨(R Z2264 u42 42),Z7082,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R (R Z5376 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1634,Z6756,Z1634,Z1634⟩,⟨(R Z2634 u52 52),Z7243,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3801,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5628,Z1076,Z1076⟩,⟨Z1833,(R Z6847 u28 28),Z1833,Z1833⟩,⟨Z2848,(R (R Z7480 u80 80) u111 111),Z2848,Z2848⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4276 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1228,Z6010,Z1228,Z1228⟩,⟨(R u102 Z2072 102),Z6978,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7719,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4789 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1433,Z6498,Z1433,Z1433⟩,⟨(R u46 Z2302 46),Z7113,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R (R Z5464 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1674 1),(R Z6784 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2658,Z7274,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z3837,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R (R Z5753 u42 42) u106 106),Z1124,Z1124⟩,⟨Z1908,(R Z6871 u111 111),Z1908,Z1908⟩,⟨Z2878,(R Z7549 u111 111),Z2878,Z2878⟩⟩,⟨⟨Z529,(R (R Z4430 u42 42) u106 106),Z529,Z529⟩,⟨Z1282,(R Z6090 u111 111),Z1282,Z1282⟩,⟨Z2189,Z7023,Z2189,Z2189⟩,⟨(R u126 Z3201 126),(R Z7759 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4861 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1476,Z6574,Z1476,Z1476⟩,⟨(R Z2424 u63 63),Z7147,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3420⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3668,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5506,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6807,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7398 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z3895,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R (R Z5771 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6894,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2928,(R Z7593 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z564,(R (R Z4571 u42 42) u106 106),Z564,Z564⟩,⟨Z1358,(R Z6294 u80 80),Z1358,Z1358⟩,⟨(R Z2236 u111 111),Z7052,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7824 u111 111),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u1 Z814 1),Z5229,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1541 126),(R Z6716 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),Z7180,(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35892 ok35892)
