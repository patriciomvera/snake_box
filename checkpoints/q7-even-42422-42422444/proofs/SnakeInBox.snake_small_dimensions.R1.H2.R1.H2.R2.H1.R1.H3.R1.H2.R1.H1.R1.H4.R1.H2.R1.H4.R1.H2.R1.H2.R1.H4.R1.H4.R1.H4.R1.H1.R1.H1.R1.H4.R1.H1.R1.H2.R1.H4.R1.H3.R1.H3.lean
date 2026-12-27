import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s19813 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080962874132037660) (lf 90117) (lf 90117)) (node (lf 15772016811) (lf 1144039658134208608) (lf 15772016811) (lf 15772016811)) (lf 16040714443) (lf 3162391)) (node (node (lf 253963) (lf 6715425585324827770924) (lf 253963) (lf 253963)) (node (lf 1482931) (lf 999900281473581064) (lf 1482931) (lf 1482931)) (lf 6913040483) (lf 3440993)) (node (node (lf 12147925125) (lf 98962489655348) (lf 12147925125) (lf 12147925125)) (node (lf 11946770586) (lf 7969885233938512265236) (lf 11946770586) (lf 11946770586)) (lf 130857656139978) (lf 9328918556)) (node (node (lf 53330676293661) (lf 1035933474257371200) (lf 53330676293661) (lf 53330676293661)) (node (lf 5839118407) (lf 7305766433879904206896) (lf 5839118407) (lf 5839118407)) (lf 135255098540210) (lf 126450682986507))) (node (node (node (lf 1335435) (lf 1035933474257109020) (lf 1335435) (lf 1335435)) (node (lf 96768634470540) (lf 9372026978707803340900) (lf 96768634470540) (lf 96768634470540)) (lf 6107619411) (lf 3162407)) (node (node (lf 1302663) (lf 8412580083304722071596) (lf 1302663) (lf 1302663)) (node (lf 101167217803412) (lf 8191327221019652587528) (lf 101167217803412) (lf 101167217803412)) (lf 1603338648727339044) (lf 3539307)) (node (node (lf 10805747849) (lf 1053941275965521972) (lf 10805747849) (lf 10805747849)) (node (lf 12953575607) (lf 936831192845123606) (lf 12953575607) (lf 12953575607)) (lf 140203907735787) (lf 94563771711499)) (node (node (lf 55528357404707) (lf 128649974775892) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047159879) (lf 936859785516154954) (lf 7047159879) (lf 7047159879)) (lf 17114783927) (lf 125351037190155))) (node (node (node (lf 13221666949) (lf 126450683002908) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 630578721601978376) (lf 16040468655) (lf 16040468655)) (lf 66526963769431) (lf 3162431)) (node (node (lf 5436219409) (lf 8634112148975479734316) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 7674512144379207122956) (lf 135801968320663) (lf 135801968320663)) (lf 108203214782563297027211302) (lf 3424633)) (node (node (lf 10404098780955983101962) (lf 9372026952319524274228) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9371810785588483047582) (lf 765699904562872352) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9372026984762366017710) (lf 98965375418420)) (node (node (lf 125905692565637) (lf 131948912263254) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 7969930296323065118788) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 140204310388959) (lf 1053968763756265483))) (node (node (node (lf 106507) (lf 139646433230876) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 7305604282303086018568) (lf 12953460909) (lf 12953460909)) (lf 69825498701911) (lf 3391829)) (node (node (lf 10134659219) (lf 864790090944610356) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 7305793435686459179020) (lf 12953526453) (lf 12953526453)) (lf 7584161895) (lf 131950455947275)) (node (node (lf 2080595991) (lf 1116992771199860790) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 936838889426518052) (lf 14161584323) (lf 14161584323)) (lf 16175186096) (lf 100064618610742)) (node (node (lf 11879637129) (lf 1144046255204073558) (lf 11879637129) (lf 11879637129)) (lf 5436465227) (lf 3211529) (lf 94564442800156)))) (node (node (node (node (lf 286731) (lf 100061195714588) (lf 286731) (lf 286731)) (node (lf 3288703019) (lf 1080992560946430048) (lf 3288703019) (lf 3288703019)) (lf 1712209) (lf 3293463)) (node (node (lf 385055) (lf 810742496966901804) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 7305793433487435923464) (lf 12282388643) (lf 12282388643)) (lf 7181459491) (lf 3375461)) (node (node (lf 10256777031044682629126) (lf 1080962874132316212) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532509) (lf 7305631311597431685142) (lf 532509) (lf 532509)) (lf 1071985919098699946) (lf 126450682527755)) (node (node (lf 12953329823) (lf 8855464081656258527296) (lf 12953329823) (lf 12953329823)) (node (lf 113263053914246) (lf 936845486496284720) (lf 113263053914246) (lf 113263053914246)) (lf 8121147479) (lf 6040502283))) (node (node (node (lf 1089541) (lf 1144019866924613660) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 9372026979807314968678) (lf 3288719403) (lf 3288719403)) (lf 52232775721031) (lf 3309863)) (node (node (lf 1695903) (lf 9150449846254446313516) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 5534689831825006821388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 125909249589412) (lf 3342703)) (node (node (lf 14564139157) (lf 8486529193584326639668) (lf 14564139157) (lf 14564139157)) (node (lf 106115691372719) (lf 891813891624452122) (lf 106115691372719) (lf 106115691372719)) (lf 132507192058063) (lf 1053936877918584843)) (node (node (lf 10773348927598900822020) (lf 1144039658134208596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047094341) (lf 999917876880851032) (lf 7047094341) (lf 7047094341)) (lf 1693419988264484952) (lf 125351037239307))) (node (node (node (lf 188423) (lf 6443188252) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 7674512142180183867400) (lf 12819226791) (lf 12819226791)) (lf 8120901717) (lf 3547567)) (node (node (lf 14026940557) (lf 9150638997438796218412) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 8781316788803793485836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135805726941351) (lf 3187075)) (node (node (lf 18143888236565) (lf 8855301946572114755638) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 7305766425083811184672) (lf 106115691389105) (lf 106115691389105)) (lf 9372022478413690945710) (lf 1035926877187244043)) (node (node (lf 10846928735012479320070) (lf 128649974775894) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053955576127045770) (lf 936857581124190278) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 140204243271870) (lf 1117019159478976523))) (node (node (node (lf 1155211) (lf 1117018059967332380) (lf 1155211) (lf 1155211)) (node (lf 132504104607917) (lf 720650714149552136) (lf 132504104607917) (lf 132504104607917)) (lf 105785658223678075989245982) (lf 3359063)) (node (node (lf 10403111059) (lf 8855301945472603127860) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 7969885229540465754124) (lf 16711622837) (lf 16711622837)) (lf 8121032805) (lf 98959536390155)) (node (node (lf 6375596055) (lf 9371981917422762115126) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 7674737338654227218470) (lf 15235342531) (lf 15235342531)) (lf 974947) (lf 1035927976698888203)) (node (node (lf 12416491657) (lf 131948912312410) (lf 12416491657) (lf 12416491657)) (lf 5302214727) (lf 3178765) (lf 1080958476085461020)))) (node (node (node (node (lf 548899) (lf 1080963973643681820) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1144050653250650208) (lf 26941055082509) (lf 26941055082509)) (lf 6510223377) (lf 3244315)) (node (node (lf 1187979) (lf 8633886968994110799916) (lf 1187979) (lf 1187979)) (node (lf 1482805) (lf 7453376393276635529224) (lf 1482805) (lf 1482805)) (lf 15369789603) (lf 3506533)) (node (node (lf 12282224791) (lf 1026919677798596660) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 101165136936982) (lf 1564735) (lf 1564735)) (lf 69826572574823) (lf 131948911755275)) (node (node (lf 2617548835) (lf 6040502356) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 936856486981271620) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8523800631) (lf 126452897726550))) (node (node (node (lf 4630585349) (lf 125351037141020) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 9372063010803357253738) (lf 3154468903) (lf 3154468903)) (lf 103367511432038939215151174) (lf 3244331)) (node (node (lf 1140957193) (lf 1035922479140995116) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 6124985642184786214924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 61029942616135) (lf 3457393)) (node (node (lf 14564139145) (lf 8634112153373526245428) (lf 14564139145) (lf 14564139145)) (node (lf 140200686117023) (lf 7674737332057157451802) (lf 140200686117023) (lf 140200686117023)) (lf 140203773485287) (lf 819754091852234763)) (node (node (lf 99517413499043) (lf 1144040757645852756) (lf 99517413499043) (lf 99517413499043)) (node (lf 7046995977) (lf 130854232637544) (lf 7046995977) (lf 7046995977)) (lf 16712122552) (lf 136348502524000))) (node (node (node (lf 1237127) (lf 131948912263196) (lf 1237127) (lf 1237127)) (node (lf 62125695672337) (lf 5903633718300100444168) (lf 62125695672337) (lf 62125695672337)) (lf 1558297154224275530) (lf 3293511)) (node (node (lf 11879587985) (lf 7084369478396991160372) (lf 11879587985) (lf 11879587985)) (node (lf 12416639157) (lf 720652913172807692) (lf 12416639157) (lf 12416639157)) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 1946378261) (lf 1026920777310175286) (lf 1946378261) (lf 1946378261)) (node (lf 106115624272048) (lf 7674737335355692335136) (lf 106115624272048) (lf 106115624272048)) (lf 62129856716849) (lf 1080962874132037643)) (node (node (lf 12282355879) (lf 1053967664244621398) (lf 12282355879) (lf 12282355879)) (node (lf 1663173) (lf 999907975907491910) (lf 1663173) (lf 1663173)) (lf 3195139) (lf 1144042956669141003))) (node (node (node (lf 80999653353768227677749252) (lf 1117019159478976540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686353) (lf 747672311913824264) (lf 16174686353) (lf 16174686353)) (lf 139652943691934) (lf 3391835)) (node (node (lf 14161240211) (lf 98962086985780) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 972854492306014220) (lf 2039993) (lf 2039993)) (lf 1630363545429098570) (lf 105557411463179)) (node (node (lf 14966595743) (lf 1026926274868314176) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 972868785957175334) (lf 55531042021443) (lf 55531042021443)) (lf 811059) (lf 1035933476472012864)) (node (node (lf 101166882275464) (lf 1144039658134208602) (lf 101166882275464) (lf 101166882275464)) (lf 7449731143) (lf 3211535) (lf 864790088797028380)))) (node (node (node (node (lf 1204357) (lf 105558888153116) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 9371981942711529554020) (lf 97318390292621) (lf 97318390292621)) (lf 1728595) (lf 3211553)) (node (node (lf 1695889) (lf 7084369473998944649260) (lf 1695889) (lf 1695889)) (node (lf 101167217918116) (lf 891787499989942280) (lf 101167217918116) (lf 101167217918116)) (lf 15772442819) (lf 3391851)) (node (node (lf 14563942551) (lf 1116991671688183860) (lf 14563942551) (lf 14563942551)) (node (lf 11732417495893667069982) (lf 882787997316579350) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 110621361578709332567834670) (lf 139646432673803)) (node (node (lf 11476967587) (lf 139646433149012) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 936857586492899398) (lf 4765294601) (lf 4765294601)) (lf 17114800375) (lf 139647037456470))) (node (node (node (lf 9463472261) (lf 136347495596060) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 5682227753418909384712) (lf 7449600047) (lf 7449600047)) (lf 53332287348821) (lf 3244337)) (node (node (lf 3288473609) (lf 8486529189186280128556) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 7010429357724455305228) (lf 101717107859607) (lf 101717107859607)) (lf 61029808136231) (lf 3506547)) (node (node (lf 972878684649324680) (lf 8855491096656953032756) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17114325167) (lf 738678306798600224) (lf 17114325167) (lf 17114325167)) (lf 140203773485231) (lf 98961818288135)) (node (node (lf 12148056197) (lf 1144046255204073556) (lf 12148056197) (lf 12148056197)) (node (lf 7047159817) (lf 891817186803892286) (lf 7047159817) (lf 7047159817)) (lf 69826438225983) (lf 1053967664244621323))) (node (node (node (lf 1188959098322862084) (lf 126450683084828) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702701) (lf 7969669054559328321544) (lf 11879702701) (lf 11879702701)) (lf 12765570287405265141786) (lf 3162443)) (node (node (lf 1204243) (lf 9371765743541136310324) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 7969759128750899150860) (lf 136902151184567) (lf 136902151184567)) (lf 62129454243941) (lf 3506559)) (node (node (lf 1302559) (lf 1144014369366655030) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 7969759141945038684196) (lf 1597507) (lf 1597507)) (lf 1657386792661942320) (lf 100064618512438)) (node (node (lf 11879637157) (lf 1080990361923141718) (lf 11879637157) (lf 11879637157)) (node (lf 14027366541) (lf 972891875701358672) (lf 14027366541) (lf 14027366541)) (lf 3482023) (lf 864785690750451740))) (node (node (node (lf 11610988677) (lf 1144042956669141020) (lf 11610988677) (lf 11610988677)) (node (lf 3691421747) (lf 891813890416492552) (lf 3691421747) (lf 3691421747)) (lf 1585320401457315920) (lf 3318163)) (node (node (lf 10182836931262867980292) (lf 1080962874132299828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12013887643) (lf 7305793440084505690132) (lf 12013887643) (lf 12013887643)) (lf 13355938164155175485482) (lf 6040027147)) (node (node (lf 12819095703) (lf 1026926274868330560) (lf 12819095703) (lf 12819095703)) (node (lf 125357547602052) (lf 7969786166841337839658) (lf 125357547602052) (lf 125357547602052)) (lf 2023603) (lf 6040485899)) (node (node (lf 90068884478223274941366282) (lf 1035953265466703968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14966989007) (lf 3326223) (lf 98962489376796))))) (node (node (node (node (node (lf 155653) (lf 1116991671687872540) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 1053968763756265568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14966972615) (lf 3211543)) (node (node (lf 385035) (lf 7084360466799689891884) (lf 385035) (lf 385035)) (node (lf 12148170915) (lf 101164197412872) (lf 12148170915) (lf 12148170915)) (lf 7181475939) (lf 3473761)) (node (node (lf 98966046916740) (lf 1026919677798563892) (lf 98966046916740) (lf 98966046916740)) (node (lf 104465551409306) (lf 891794097059708948) (lf 104465551409306) (lf 104465551409306)) (lf 130857656139946) (lf 125351036682247)) (node (node (lf 10625612834976808796176) (lf 1116998268757999680) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6912925767) (lf 7674737344151785357360) (lf 6912925767) (lf 6912925767)) (lf 2023543) (lf 136348502523988))) (node (node (node (lf 1335443) (lf 1053947873035026460) (lf 1335443) (lf 1335443)) (node (lf 95119165653132) (lf 9372063007504822370404) (lf 95119165653132) (lf 95119165653132)) (lf 1531272257522516036) (lf 3211559)) (node (node (lf 1433735) (lf 8486367059599694495788) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 972852293282758664) (lf 1499191) (lf 1499191)) (lf 1603338648727093284) (lf 3244399)) (node (node (lf 12416458901) (lf 1080962874132398132) (lf 12416458901) (lf 12416458901)) (node (lf 12953575599) (lf 972859989864153110) (lf 12953575599) (lf 12953575599)) (lf 132507192090831) (lf 94564040146955)) (node (node (lf 55528894275619) (lf 136347495694420) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973270537) (lf 111063023288394) (lf 5973270537) (lf 5973270537)) (lf 16577781943) (lf 126450683035659))) (node (node (node (lf 13221798021) (lf 128649974693916) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 828743704423596040) (lf 11745452199) (lf 11745452199)) (lf 8120901719) (lf 3244351)) (node (node (lf 9731940489) (lf 8855473077860397006892) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 7969660049559096819724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131407143526567) (lf 3449251)) (node (node (lf 10404368998033136959498) (lf 864791190456238134) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 7305703374689027883040) (lf 1581121) (lf 1581121)) (lf 8855513644349823500462) (lf 1026919677798285323)) (node (node (lf 8412526040113556504708) (lf 136347495645270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 936856481612562500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140204310388927) (lf 1080990363466727526))) (node (node (node (lf 221195) (lf 1035953265466703900) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 828750301493461000) (lf 11879686289) (lf 11879686289)) (lf 69825498701903) (lf 3424597)) (node (node (lf 10403094675) (lf 8412580087702768582708) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184565) (lf 882782499758440460) (lf 136902151184565) (lf 136902151184565)) (lf 8121032807) (lf 94560953008139)) (node (node (lf 4228112411) (lf 8486529194683838267446) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 999900283486847014) (lf 15235326147) (lf 15235326147)) (lf 132507124760752) (lf 100062001020939)) (node (node (lf 12416508041) (lf 1144050653250650198) (lf 12416508041) (lf 12416508041)) (lf 5436465223) (lf 3227913) (lf 1026915279751708700)))) (node (node (node (node (lf 548875) (lf 100061598367772) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 1117021358502264928) (lf 26941055131661) (lf 26941055131661)) (lf 6510223439) (lf 3326231)) (node (node (lf 647199) (lf 810742497369554988) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 7674728314962298044424) (lf 12282388627) (lf 12282388627)) (lf 15504023779) (lf 3391845)) (node (node (lf 10256777044239291965446) (lf 1116991671688151092) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 434221) (lf 720658410730946582) (lf 434221) (lf 434221)) (lf 1957999) (lf 128649974218759)) (node (node (lf 12953329809) (lf 9371972915721065496640) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 999903583229689918) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147447) (lf 9060483158))) (node (node (node (lf 872488965) (lf 5772050460) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 9372063008604333998182) (lf 3288719399) (lf 3288719399)) (lf 52232775720983) (lf 3326247)) (node (node (lf 1695919) (lf 9371810775139363586092) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 5682263784414951669772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 125909249589412) (lf 3375473)) (node (node (lf 12416458889) (lf 8855464075059188760628) (lf 12416458889) (lf 12416458889)) (node (lf 106115691372703) (lf 909828290133966874) (lf 106115691372703) (lf 106115691372703)) (lf 132507192058031) (lf 1080958477897957420)) (node (node (lf 11611185315) (lf 1053968763756265556) (lf 11611185315) (lf 11611185315)) (node (lf 5436383241) (lf 118759604682840) (lf 5436383241) (lf 5436383241)) (lf 206716307161192) (lf 126452897726560))) (node (node (node (lf 319495) (lf 125351037190172) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 7969660047360073564168) (lf 16040452263) (lf 16040452263)) (lf 8120967257) (lf 3211591)) (node (node (lf 10805715081) (lf 9371999926323713490988) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 7305604284502109274124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407143297191) (lf 3219847)) (node (node (lf 18143888236557) (lf 9150449851752004452406) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 855771897110446112) (lf 106115691389089) (lf 106115691389089)) (lf 1974385) (lf 1053941277911760948)) (node (node (lf 10847144907794593103878) (lf 131948912312406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027415749) (lf 8191327255104513048646) (lf 14027415749) (lf 14027415749)) (lf 140204243140798) (lf 1144040758250029158))) (node (node (node (lf 1269899) (lf 1144039658134208540) (lf 1269899) (lf 1269899)) (node (lf 132503030833297) (lf 7305658325498614562824) (lf 132503030833297) (lf 132503030833297)) (lf 17047478478) (lf 3424599)) (node (node (lf 12013723795) (lf 9150449850652492824628) (lf 12013723795) (lf 12013723795)) (node (lf 1581241) (lf 891789699013197836) (lf 1581241) (lf 1581241)) (lf 8121098345) (lf 98965375057948)) (node (node (lf 6375858207) (lf 9150666024534118629430) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 7969885243834116915238) (lf 14161633475) (lf 14161633475)) (lf 974931) (lf 1116992772206690358)) (node (node (lf 12416589961) (lf 136347495694426) (lf 12416589961) (lf 12416589961)) (lf 6375989323) (lf 3195149) (lf 1116987273641295900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992771199516700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288702989) (lf 8634112179761805312100) (lf 3288702989) (lf 3288702989)) (lf 16174948559) (lf 3277083)) (node (node (lf 1187975) (lf 8855247897879028072492) (lf 1187975) (lf 1187975)) (node (lf 3557187605) (lf 7674737322161552801800) (lf 3557187605) (lf 3557187605)) (lf 15772475619) (lf 3359079)) (node (node (lf 819742003734659206) (lf 1035926877187555380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 7305793441184017317910) (lf 69823350956087) (lf 69823350956087)) (lf 69826572574799) (lf 136347495137291)) (node (node (lf 2885984291) (lf 6443155540) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 972885284000301124) (lf 5436399685) (lf 5436399685)) (lf 7986798679) (lf 126450683002891))) (node (node (node (lf 1409392645) (lf 126450682986524) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 9372063014101892137072) (lf 7449468971) (lf 7449468971)) (lf 103367511432038939215151126) (lf 3391789)) (node (node (lf 2214731789) (lf 1144008871808499756) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 6272559594774731063308) (lf 101717107957911) (lf 101717107957911)) (lf 61029942616103) (lf 3482023)) (node (node (lf 828750302433935496) (lf 8855473082258443518004) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819292335) (lf 7969885237237047148570) (lf 12819292335) (lf 12819292335)) (lf 131407411994831) (lf 864790093561856052)) (node (node (lf 12148121765) (lf 1080992560946430036) (lf 12148121765) (lf 12148121765)) (node (lf 7047159889) (lf 7969876249829001691198) (lf 7047159889) (lf 7047159889)) (lf 136905708208312) (lf 136347495694347))) (node (node (node (lf 1368199) (lf 136347495645212) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681342992) (lf 7231799291609604079624) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1558297154224275482) (lf 3342663)) (node (node (lf 14027071633) (lf 819754093999734836) (lf 14027071633) (lf 14027071633)) (node (lf 12416639157) (lf 7969732107153134878732) (lf 12416639157) (lf 12416639157)) (lf 1071983720075411622) (lf 3408255)) (node (node (lf 18143888187405) (lf 1116992771199762486) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272032) (lf 7969885240535582031904) (lf 106115624272032) (lf 106115624272032)) (lf 62129454063665) (lf 1080962875944468532)) (node (node (lf 15503581351) (lf 1080989262411497558) (lf 15503581351) (lf 15503581351)) (node (lf 13624713357) (lf 936859780147445834) (lf 13624713357) (lf 13624713357)) (lf 3227907) (lf 1144046255204073483))) (node (node (node (lf 9887580933094851559428) (lf 1144040757645852700) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132504104607889) (lf 7305676339897124077576) (lf 132504104607889) (lf 132504104607889)) (lf 139652943691934) (lf 3440987)) (node (node (lf 1220629) (lf 98962489638964) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 8191120062033862934548) (lf 12819259563) (lf 12819259563)) (lf 1630363545429098538) (lf 9060401180)) (node (node (lf 10671579287) (lf 1080969471202066496) (lf 10671579287) (lf 10671579287)) (node (lf 6778691653) (lf 999890383721447462) (lf 6778691653) (lf 6778691653)) (lf 1666396739890462770) (lf 1035933474257109003)) (node (node (lf 101166882259080) (lf 1117024657037197402) (lf 101166882259080) (lf 101166882259080)) (lf 7449862223) (lf 3244303) (lf 98961684070428)))) (node (node (node (node (lf 1204359) (lf 105559156588572) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 8855491123045232099428) (lf 97318390243469) (lf 97318390243469)) (lf 5839167571) (lf 3244321)) (node (node (lf 1302667) (lf 864785692092792876) (lf 1302667) (lf 1302667)) (node (lf 101167217918100) (lf 7674755336560062316552) (lf 101167217918100) (lf 101167217918100)) (lf 15772442787) (lf 3441003)) (node (node (lf 12416376969) (lf 1144013269855060020) (lf 12416376969) (lf 12416376969)) (node (lf 11732696719620923834398) (lf 7674737329858134196246) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 110620845065368920025317422) (lf 810742494416699399)) (node (node (lf 11476983971) (lf 6443188308) (lf 11476983971) (lf 11476983971)) (node (lf 5973352519) (lf 972886383511928902) (lf 5973352519) (lf 5973352519)) (lf 16712130791) (lf 139646433148939))) (node (node (node (lf 11074084997) (lf 139646433132572) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 5903588682303826657288) (lf 11879702699) (lf 11879702699)) (lf 5973401685) (lf 3309873)) (node (node (lf 5435957257) (lf 8634103141776224976940) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669463) (lf 7231790286609372577804) (lf 135802102669463) (lf 135802102669463)) (lf 108203214782563847118798918) (lf 3252619)) (node (node (lf 972878685320429704) (lf 9150639001836842729524) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 17114325151) (lf 7305658338692754096160) (lf 17114325151) (lf 17114325151)) (lf 140203773452495) (lf 98961818288139)) (node (node (lf 15369412773) (lf 1144050653250650196) (lf 15369412773) (lf 15369412773)) (node (lf 12101532535098593296452) (lf 7674737355146901635140) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1720444884563640414) (lf 1080989262411497483))) (node (node (node (lf 1122437) (lf 128649974775836) (lf 1122437) (lf 1122437)) (node (lf 132503030849709) (lf 675614717875765256) (lf 132503030849709) (lf 132503030849709)) (lf 1826911) (lf 3244363)) (node (node (lf 1543675923) (lf 864790090139303988) (lf 1543675923) (lf 1543675923)) (node (lf 1515703) (lf 765688909446594572) (lf 1515703) (lf 1515703)) (lf 66527500755045) (lf 9060401163)) (node (node (lf 2214846491) (lf 1116992771199811638) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 7969786163542802956324) (lf 5033730115) (lf 5033730115)) (lf 1657386792259289136) (lf 100064618528822)) (node (node (lf 12416508069) (lf 1144040757645852758) (lf 12416508069) (lf 12416508069)) (node (lf 1712269) (lf 999917871512141912) (lf 1712269) (lf 1712269)) (lf 3514795) (lf 94563637493788))) (node (node (node (lf 774698310208405636) (lf 1117024657037197340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691405347) (lf 909828288926007304) (lf 3691405347) (lf 3691405347)) (lf 1585320401457315872) (lf 3342687)) (node (node (lf 10182981046450943836164) (lf 1116991671688134708) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12752142506) (lf 7969876226739257507860) (lf 12752142506) (lf 12752142506)) (lf 131407411962059) (lf 6442680327)) (node (node (lf 14966579351) (lf 1080969471202082880) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 101166479114282) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 9060483156)) (node (node (lf 10994736874783047434250) (lf 1053967664244621408) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 16040730831) (lf 3178773) (lf 1026919677798285340))))) (node (node (node (node (node (lf 286725) (lf 1144013269854748700) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1080990361923141728) (lf 1417261) (lf 1417261)) (lf 16040714439) (lf 3227927)) (node (node (lf 647179) (lf 810742496564248620) (lf 647179) (lf 647179)) (node (lf 12148170899) (lf 7969849198544423469064) (lf 12148170899) (lf 12148170899)) (lf 6778806307) (lf 3490145)) (node (node (lf 1237015) (lf 1035926877187522612) (lf 1237015) (lf 1237015)) (node (lf 532533) (lf 7969930269934786052116) (lf 532533) (lf 532533)) (lf 130857655943338) (lf 125351036682251)) (node (node (lf 10625756950164884652048) (lf 1144019866924875840) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 7969885249331675054128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523817079) (lf 139646433132555))) (node (node (node (lf 1597587) (lf 1080969471201902620) (lf 1597587) (lf 1597587)) (node (lf 96768634421388) (lf 9150639029324633423974) (lf 96768634421388) (lf 96768634421388)) (lf 1531272257522515988) (lf 3227943)) (node (node (lf 1695879) (lf 8633941012189639344172) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 999873891047030792) (lf 30239992635415) (lf 30239992635415)) (lf 15369781444) (lf 3285391)) (node (node (lf 14563942549) (lf 1116991671688233012) (lf 14563942549) (lf 14563942549)) (node (lf 12953575583) (lf 7305631313796454940698) (lf 12953575583) (lf 12953575583)) (lf 132507192090799) (lf 1026915282369413164)) (node (node (lf 55528894341157) (lf 1080989262411497556) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047012361) (lf 972891881070067792) (lf 7047012361) (lf 7047012361)) (lf 1144050661371723958) (lf 128649974726667))) (node (node (node (lf 1105927) (lf 131948912230428) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 7231790284410349322248) (lf 12819226795) (lf 12819226795)) (lf 6510288981) (lf 3309887)) (node (node (lf 10805715085) (lf 9371981911925203976236) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 8191020978444014092300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 127008828350631) (lf 3473785)) (node (node (lf 10671579283) (lf 8412580088802280210486) (lf 10671579283) (lf 10671579283)) (node (lf 35738356162593) (lf 792721502327144480) (lf 35738356162593) (lf 35738356162593)) (lf 9372026984762365821102) (lf 1026919680415924276)) (node (node (lf 1368103) (lf 125351037239382) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 972885278631592004) (lf 15772278987) (lf 15772278987)) (lf 140203773386943) (lf 1080990361923141643))) (node (node (node (lf 352267) (lf 1053967664244621340) (lf 352267) (lf 352267)) (node (lf 16174686381) (lf 7305631303900850290696) (lf 16174686381) (lf 16174686381)) (lf 69825498701855) (lf 3473749)) (node (node (lf 12013707411) (lf 8486367063997741006900) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 7453376395475658784780) (lf 1515701) (lf 1515701)) (lf 66528037642341) (lf 98959536390151)) (node (node (lf 6375596059) (lf 8855464076158700388406) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 101166210678822) (lf 13624729795) (lf 13624729795)) (lf 132507124760752) (lf 1026920777309929483)) (node (node (lf 12416589989) (lf 125351037239386) (lf 12416589989) (lf 12416589989)) (lf 6376005711) (lf 3260681) (lf 1035922479140667420)))) (node (node (node (node (lf 286739) (lf 100062001020956) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 1117024657037197408) (lf 24741897609229) (lf 24741897609229)) (lf 7583965263) (lf 3162395)) (node (node (lf 647215) (lf 8412526040109193527340) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 7969876220142187741192) (lf 1466531) (lf 1466531)) (lf 15772459235) (lf 3424613)) (node (node (lf 84023517546408279781031942) (lf 1144013269855027252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434205) (lf 936849887629803542) (lf 434205) (lf 434205)) (lf 62129856929895) (lf 128649974218763)) (node (node (lf 105563922088080) (lf 8855473088855513284672) (lf 105563922088080) (lf 105563922088080)) (node (lf 126457193447558) (lf 104465953521726) (lf 126457193447558) (lf 126457193447558)) (lf 8523800679) (lf 6443155467))) (node (node (node (lf 1409359877) (lf 6040485916) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 9150666053121420951658) (lf 4228259887) (lf 4228259887)) (lf 48934106488855) (lf 3162411)) (node (node (lf 7600842271574581133446) (lf 94563772039212) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 5903624713299868942348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369535652) (lf 3408241)) (node (node (lf 14563942537) (lf 9150611980239078457396) (lf 14563942537) (lf 14563942537)) (node (lf 140200686117047) (lf 936849887898239002) (lf 140200686117047) (lf 140200686117047)) (lf 140203907735759) (lf 1144008871808172043)) (node (node (lf 12148056227) (lf 1080990361923141716) (lf 12148056227) (lf 12148056227)) (node (lf 7047159877) (lf 1071975470918910040) (lf 7047159877) (lf 7047159877)) (lf 206716307161176) (lf 126450683084811))) (node (node (node (lf 581639) (lf 126450683035676) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 666607518621007880) (lf 16040583343) (lf 16040583343)) (lf 2031833) (lf 3227975)) (node (node (lf 11879456905) (lf 9150666019036560490540) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 6493974566855176880140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135805189808295) (lf 3416479)) (node (node (lf 2214830107) (lf 9371810780636921724982) (lf 2214830107) (lf 2214830107)) (node (lf 106115288670369) (lf 7305793446681575456800) (lf 106115288670369) (lf 106115288670369)) (lf 62129856913489) (lf 1053941275965161483)) (node (node (lf 10847144912193109417990) (lf 136347495694422) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712331) (lf 972886378143219782) (lf 1712331) (lf 1712331)) (lf 140203706269886) (lf 1144040757645852683))) (node (node (node (lf 1400971) (lf 1053968763756265500) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 7674593206973476683784) (lf 12953460881) (lf 12953460881)) (lf 14966964382) (lf 3490135)) (node (node (lf 14161207443) (lf 9371810779537410097204) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 909804097522712588) (lf 16711688377) (lf 16711688377)) (lf 1925227) (lf 100064618266652)) (node (node (lf 10805829787) (lf 105558888316992) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 891803992664358950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974899) (lf 105562176667712)) (node (node (lf 101166882275492) (lf 1035953265466703962) (lf 101166882275492) (lf 101166882275492)) (lf 7449731147) (lf 3244301) (lf 1144008871808172060)))) (node (node (node (node (lf 1106053) (lf 1144014369366392860) (lf 1106053) (lf 1106053)) (node (lf 11068262641749675245580) (lf 8855473108646722584676) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 16174948497) (lf 3326235)) (node (node (lf 1302673) (lf 9150395803058917769260) (lf 1302673) (lf 1302673)) (node (lf 3557072917) (lf 7969885227341442498568) (lf 3557072917) (lf 3557072917)) (lf 15504007363) (lf 3424615)) (node (node (lf 10805764233) (lf 1053941275965472820) (lf 10805764233) (lf 10805764233)) (node (lf 69823216672815) (lf 7674728322658879438870) (lf 69823216672815) (lf 69823216672815)) (lf 69826572574767) (lf 136348770959388)) (node (node (lf 2886000675) (lf 128649974693972) (lf 2886000675) (lf 2886000675)) (node (lf 5973270597) (lf 107764488405060) (lf 5973270597) (lf 5973270597)) (lf 7986798647) (lf 131950455947350))) (node (node (node (lf 4630683653) (lf 128649974677532) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 5460866824533992112136) (lf 4228243495) (lf 4228243495)) (lf 103367511405016791359471638) (lf 3178801)) (node (node (lf 5435957261) (lf 1035922479141011500) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 6493920523659648335884) (lf 105015777091751) (lf 105015777091751)) (lf 57731273252903) (lf 3359091)) (node (node (lf 972865490509791368) (lf 9150620987438333214772) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819292319) (lf 891797395594592282) (lf 12819292319) (lf 12819292319)) (lf 131407411994799) (lf 864790088797028363)) (node (node (lf 11611185285) (lf 1144042956669141076) (lf 11611185285) (lf 11611185285)) (node (lf 5973352457) (lf 7674737351848366751806) (lf 5973352457) (lf 5973352457)) (lf 16711876792) (lf 139646433230859))) (node (node (node (lf 1630343) (lf 139646433181724) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795126800) (lf 7305586267904576503816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1558297154224209946) (lf 3408201)) (node (node (lf 14027202705) (lf 8412535051706494795828) (lf 14027202705) (lf 14027202705)) (node (lf 12953526455) (lf 7453232280287582666764) (lf 12953526455) (lf 12953526455)) (lf 1108012517094375590) (lf 3441023)) (node (node (lf 2214830101) (lf 1026920777310191670) (lf 2214830101) (lf 2214830101)) (node (lf 106115624206496) (lf 891800694129475616) (lf 106115624206496) (lf 106115624206496)) (lf 1657386792662138960) (lf 1116991671687872523)) (node (node (lf 15503646887) (lf 1117018059967332438) (lf 15503646887) (lf 15503646887)) (node (lf 1663117) (lf 972888577166475338) (lf 1663117) (lf 1663117)) (lf 3260675) (lf 810742494416699420))) (node (node (node (lf 9887652990688889487364) (lf 1080992560946429980) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8855301943827497320592) (lf 7305703361494888349704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 139652943691934) (lf 3473755)) (node (node (lf 46732801187861) (lf 1026919677798547508) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259547) (lf 891813891221798932) (lf 12819259547) (lf 12819259547)) (lf 1630363545428901930) (lf 5771591691)) (node (node (lf 12819095707) (lf 1116998268757901376) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 1071947978162110502) (lf 15369543875) (lf 15369543875)) (lf 2023651) (lf 9060401236)) (node (node (lf 1400875) (lf 1144046255204073562) (lf 1400875) (lf 1400875)) (lf 14027448523) (lf 3260687) (lf 98961818288156)))) (node (node (node (node (lf 1335431) (lf 105559559241756) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 9150639028225121796196) (lf 792728653582860428) (lf 792728653582860428)) (lf 6107603027) (lf 3277089)) (node (node (lf 1433739) (lf 864785692227010604) (lf 1433739) (lf 1433739)) (node (lf 828761849185206420) (lf 7969930263337716285448) (lf 828761849185206420) (lf 828761849185206420)) (lf 1876069) (lf 3457387)) (node (node (lf 14563860617) (lf 1026919677798645812) (lf 14563860617) (lf 14563860617)) (node (lf 96114251527134608588390430) (lf 7969885235038023893014) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 110621361578709332299202606) (lf 810742494416699403)) (node (node (lf 15235113123) (lf 136347495645268) (lf 15235113123) (lf 15235113123)) (node (lf 7047094343) (lf 999907981276201030) (lf 7047094343) (lf 7047094343)) (lf 16712130743) (lf 9060483162))) (node (node (node (lf 11074117765) (lf 6040502300) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 7305541231908302716936) (lf 11879702695) (lf 11879702695)) (lf 66526426882133) (lf 3359031)) (node (node (lf 3288604689) (lf 8855464070661142249516) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 7305577262904345001996) (lf 105015642841239) (lf 105015642841239)) (lf 108203214782563847118798886) (lf 3375481)) (node (node (lf 972878685320413320) (lf 9371999930721760002100) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 140200551833775) (lf 747685506053357600) (lf 140200551833775) (lf 140200551833775)) (lf 140203773452463) (lf 98962086723595)) (node (node (lf 15369281669) (lf 125351037190230) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 7969885260326791331908) (lf 1663051) (lf 1663051)) (lf 1720444884563640382) (lf 1080989264223535204))) (node (node (node (lf 1187977) (lf 131948912312348) (lf 1187977) (lf 1187977)) (node (lf 12953460911) (lf 5903651732698609958920) (lf 12953460911) (lf 12953460911)) (lf 53332690034775) (lf 3342667)) (node (node (lf 1812111379) (lf 864790090273521716) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 7969786150348663422988) (lf 16711622839) (lf 16711622839)) (lf 7047274597) (lf 9060483083)) (node (node (lf 2214846487) (lf 1026920777310273590) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 101166076461092) (lf 5033746499) (lf 5033746499)) (lf 132507191877809) (lf 100061329932299)) (node (node (lf 11208532105) (lf 1080992560946430038) (lf 11208532105) (lf 11208532105)) (lf 1613965) (lf 3383707) (lf 94563771711516))) (node (node (node (lf 385041) (lf 1144046255204073500) (lf 385041) (lf 385041)) (node (lf 3691405331) (lf 936849886690279432) (lf 3691405331) (lf 3691405331)) (lf 1585320401054597152) (lf 3375457)) (node (node (lf 83418980840616371454885892) (lf 1144013269855010868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12752142490) (lf 882786897804951572) (lf 12752142490) (lf 12752142490)) (lf 131407411962027) (lf 9060483100)) (node (node (lf 14966841503) (lf 1116998268757950528) (lf 14966841503) (lf 14966841503)) (node (lf 5839052867) (lf 7674737340853250474026) (lf 5839052867) (lf 5839052867)) (lf 1859763) (lf 125351037141003)) (node (node (lf 11745468587) (lf 1080989262411497568) (lf 11745468587) (lf 11745468587)) (lf 13893198023) (lf 3227925) (lf 1035926877187244060))))) (node (node (node (node (node (lf 155659) (lf 864791188308672540) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 1144040757645852768) (lf 26941055131685) (lf 26941055131685)) (lf 16040845519) (lf 3277079)) (node (node (lf 385031) (lf 810742496698466348) (lf 385031) (lf 385031)) (node (lf 1499315) (lf 855758702970912776) (lf 1499315) (lf 1499315)) (lf 7181492323) (lf 3514795)) (node (node (lf 10256632915856606773254) (lf 1053941275965440052) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532525) (lf 936830093333495828) (lf 532525) (lf 532525)) (lf 129207784521898) (lf 126452897726492)) (node (node (lf 10625756967207516225552) (lf 8486529200181396406336) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486173379) (lf 891809490222497840) (lf 127007486173379) (lf 127007486173379)) (lf 8121147495) (lf 9060434006))) (node (node (node (lf 7158066364012550996100) (lf 1116998268757737500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9150666050922397696102) (lf 1433647) (lf 1433647)) (lf 1531272257522401300) (lf 3260711)) (node (node (lf 1433759) (lf 8855301941074556616748) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1071931485487693832) (lf 34638307581975) (lf 34638307581975)) (lf 15369781412) (lf 3309935)) (node (node (lf 14563844233) (lf 1144013269855109172) (lf 14563844233) (lf 14563844233)) (node (lf 17114341567) (lf 720660609754202138) (lf 17114341567) (lf 17114341567)) (lf 140203907735783) (lf 1035922479140667403)) (node (node (lf 55528894275589) (lf 1117018059967332436) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352517) (lf 114361558171728) (lf 5973352517) (lf 5973352517)) (lf 2039929) (lf 139646433181707))) (node (node (node (lf 73735) (lf 136347495612444) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 7305577260705321746440) (lf 16040452267) (lf 16040452267)) (lf 66526963769429) (lf 3350935)) (node (node (lf 11879456909) (lf 8855491092258906521644) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 666609717644263436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135805726941383) (lf 3506553)) (node (node (lf 86871821664394) (lf 8486367065097252634678) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362477601) (lf 891813892027105312) (lf 4362477601) (lf 4362477601)) (lf 9372026984762097385646) (lf 1035926879402246196)) (node (node (lf 30239724199971) (lf 126450683084886) (lf 30239724199971) (lf 30239724199971)) (node (lf 15772246211) (lf 7969930297422576746566) (lf 15772246211) (lf 15772246211)) (lf 140204243271902) (lf 1117019160485757030))) (node (node (node (lf 614411) (lf 1080989262411497500) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 7674566185375712411656) (lf 106114751766673) (lf 106114751766673)) (lf 69825364451415) (lf 3490133)) (node (node (lf 14161191059) (lf 8633941016587685855284) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 7674737324360576057356) (lf 16711622837) (lf 16711622837)) (lf 7584161893) (lf 98965106622492)) (node (node (lf 4228112407) (lf 8855473083357955145782) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 7969876236634862157862) (lf 14161600707) (lf 14161600707)) (lf 16174940336) (lf 1035927978913873974)) (node (node (lf 11879620745) (lf 126450683084890) (lf 11879620745) (lf 11879620745)) (lf 7449747535) (lf 3293449) (lf 1053936877918584860)))) (node (node (node (node (lf 548883) (lf 1053942375476805660) (lf 548883) (lf 548883)) (node (lf 3288703013) (lf 1144046255204073568) (lf 3288703013) (lf 3288703013)) (lf 7584096337) (lf 3195163)) (node (node (lf 81605370723245044590002182) (lf 8486313016404165951532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 882780300735184904) (lf 1466515) (lf 1466515)) (lf 15369789635) (lf 3457381)) (node (node (lf 12282159251) (lf 98962489688116) (lf 12282159251) (lf 12282159251)) (node (lf 368669) (lf 999900282413105174) (lf 368669) (lf 368669)) (lf 69826572574827) (lf 131948911755271)) (node (node (lf 1335331) (lf 9371981922920320254016) (lf 1335331) (lf 1335331)) (node (lf 126457663250566) (lf 891820490707484740) (lf 126457663250566) (lf 126457663250566)) (lf 8523800663) (lf 125351037157387))) (node (node (node (lf 2483101701) (lf 6443139100) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 9372026982006338224234) (lf 7449485359) (lf 7449485359)) (lf 52232641372183) (lf 3195179)) (node (node (lf 1187857) (lf 1026915279752036396) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 6051198665889813790732) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1892455) (lf 3441009)) (node (node (lf 14564139169) (lf 9371972909123995729972) (lf 14564139169) (lf 14564139169)) (node (lf 140200686117039) (lf 7305793443383040573466) (lf 140200686117039) (lf 140200686117039)) (lf 140203907735727) (lf 819754097288069172)) (node (node (lf 15369281699) (lf 1117019159478976596) (lf 15369281699) (lf 15369281699)) (node (lf 5973254153) (lf 122058139566174) (lf 5973254153) (lf 5973254153)) (lf 206716307046488) (lf 128649974775819))) (node (node (node (lf 1122439) (lf 128649974726684) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 5682272789415183171592) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3260743)) (node (node (lf 14026940553) (lf 9372026947921477763116) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719541) (lf 7305631306099873546252) (lf 106115288719541) (lf 106115288719541)) (lf 1108016365720846534) (lf 3359103)) (node (node (lf 15944730714125) (lf 100061330178102) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194036617376) (lf 882793494874718240) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129856913457) (lf 1053941278180196404)) (node (node (lf 88859811120685952352403462) (lf 139646433230934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027415693) (lf 8781623065464292442182) (lf 14027415693) (lf 14027415693)) (lf 3162371) (lf 1080992560946429963))) (node (node (node (lf 1663115) (lf 1080990361923141660) (lf 1663115) (lf 1663115)) (node (lf 16174817457) (lf 7969741112153366380552) (lf 16174817457) (lf 16174817457)) (lf 17047478430) (lf 3359067)) (node (node (lf 12013756563) (lf 98961818550324) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 936825695286984716) (lf 16711688377) (lf 16711688377)) (lf 61030076604459) (lf 105562176487452)) (node (node (lf 12819112095) (lf 105559559405632) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 8191291208715307974694) (lf 1613893) (lf 1613893)) (lf 811091) (lf 1026926277485690944)) (node (node (lf 101166211170440) (lf 1117018059967332442) (lf 101166211170440) (lf 101166211170440)) (lf 6375989319) (lf 3162383) (lf 819754091852234780)))) (node (node (node (node (lf 1138821) (lf 105558753935388) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 9150621013826612281444) (lf 97318390292645) (lf 97318390292645)) (lf 131955422773392) (lf 3522845)) (node (node (lf 1433745) (lf 9371756731943835041836) (lf 1433745) (lf 1433745)) (node (lf 99517816152213) (lf 8191246156226359771144) (lf 99517816152213) (lf 99517816152213)) (lf 15504007331) (lf 3457383)) (node (node (lf 12416458903) (lf 1080962874132348980) (lf 12416458903) (lf 12416458903)) (node (lf 69823216672799) (lf 7969876227838769135638) (lf 69823216672799) (lf 69823216672799)) (lf 69826438324327) (lf 139646432673799)) (node (node (lf 11208532131) (lf 136347495612500) (lf 11208532131) (lf 11208532131)) (node (lf 7047012421) (lf 909835988728627270) (lf 7047012421) (lf 7047012421)) (lf 7986667575) (lf 136348502523990))) (node (node (node (lf 4630814725) (lf 131948912214044) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 5534653800828964536328) (lf 7449468967) (lf 7449468967)) (lf 1777753) (lf 3211569)) (node (node (lf 2214731785) (lf 1035922479141093420) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 828743704692031500) (lf 105015777091735) (lf 105015777091735)) (lf 61029808365607) (lf 3391859)) (node (node (lf 972878685320429716) (lf 9371981916323250487348) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 17114325175) (lf 7305649331493499338784) (lf 17114325175) (lf 17114325175)) (lf 140203773485263) (lf 98961684070411)) (node (node (lf 15369347237) (lf 1117024657037197396) (lf 15369347237) (lf 15369347237)) (node (lf 7047094281) (lf 7969885257028256448574) (lf 7047094281) (lf 7047094281)) (lf 2089087) (lf 1035953265466703883))) (node (node (node (lf 1122313) (lf 125351037239324) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678096) (lf 7674521149379438624776) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1558295504352788506) (lf 3457353)) (node (node (lf 7674638256168252833928) (lf 8633895980591412068404) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953526455) (lf 747674510937079820) (lf 12953526455) (lf 12953526455)) (lf 1108016365720617126) (lf 3473791)) (node (node (lf 10477894764999764770828) (lf 1116992771199778870) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115221553312) (lf 936836690403262496) (lf 106115221553312) (lf 106115221553312)) (lf 1657386792662138928) (lf 1116991672963498036)) (node (node (lf 8486322024707295297670) (lf 1144039658134208598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712325) (lf 8191327260602071187536) (lf 1712325) (lf 1712325)) (lf 3318163) (lf 819749693805658140))) (node (node (node (lf 11611021453) (lf 1117021358502264860) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 882806691161735176) (lf 1466419) (lf 1466419)) (lf 53332689952801) (lf 3490139)) (node (node (lf 46732801122309) (lf 1035926877187506228) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819194011) (lf 101165002719252) (lf 12819194011) (lf 12819194011)) (lf 1630361895557480490) (lf 6040027143)) (node (node (lf 14966579355) (lf 105559559422016) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 7305703380186586021930) (lf 15369543813) (lf 15369543813)) (lf 2023635) (lf 5772050443)) (node (node (lf 10994466657705893576714) (lf 1144050653250650202) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14027448519) (lf 3293455) (lf 98962086723612)))) (node (node (node (node (lf 1204363) (lf 1026926274868150300) (lf 1204363) (lf 1204363)) (node (lf 96768634470564) (lf 9150666049822886068324) (lf 96768634470564) (lf 96768634470564)) (lf 5704933395) (lf 3227941)) (node (node (lf 1695883) (lf 864785692898099244) (lf 1695883) (lf 1695883)) (node (lf 99517749035156) (lf 936823496263729160) (lf 99517749035156) (lf 99517749035156)) (lf 1603338648727339076) (lf 3506539)) (node (node (lf 14564139159) (lf 1035926877187604532) (lf 14564139159) (lf 14564139159)) (node (lf 11732696719070564040734) (lf 891795196571336726) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 132507192090855) (lf 94563637493771)) (node (node (lf 1351717) (lf 125351037239380) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 108864000032838) (lf 5436399625) (lf 5436399625)) (lf 17114783975) (lf 6443188235))) (node (node (node (lf 11074183301) (lf 6443155484) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 7674476113383164837896) (lf 12819243183) (lf 12819243183)) (lf 6510288983) (lf 3408183)) (node (node (lf 5436088337) (lf 9371972904725949218860) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 7453151215494289850380) (lf 105015642742935) (lf 105015642742935)) (lf 108203214755541699262988326) (lf 3408249)) (node (node (lf 1269787) (lf 9150666023434607001652) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 7305676353091263610912) (lf 140200551833759) (lf 140200551833759)) (lf 9372026984762366017742) (lf 98965375369268)) (node (node (lf 125906229502117) (lf 126450683035734) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175256455500754599946) (lf 891820485338775620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1720444884563509310) (lf 1144039658134208523))) (node (node (node (lf 1138699) (lf 136347495694364) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 828747002958528520) (lf 16174686383) (lf 16174686383)) (lf 69825498701915) (lf 3375445)) (node (node (lf 1812127763) (lf 864790090541957172) (lf 1812127763) (lf 1812127763)) (node (lf 12953526453) (lf 101164465848332) (lf 12953526453) (lf 12953526453)) (lf 66528037642343) (lf 126452897726475)) (node (node (lf 4228128799) (lf 1080963973644025910) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 7674737337554715590692) (lf 13356277955) (lf 13356277955)) (lf 16175186128) (lf 100061598367755)) (node (node (lf 12416589991) (lf 1117024657037197398) (lf 12416589991) (lf 12416589991)) (lf 1695823) (lf 3178761) (lf 94564040146972))) (node (node (node (lf 647185) (lf 1144050653250650140) (lf 647185) (lf 647185)) (node (lf 12282405043) (lf 972878683709308936) (lf 12282405043) (lf 12282405043)) (lf 1859683) (lf 3408225)) (node (node (lf 12147925139) (lf 98962087002164) (lf 12147925139) (lf 12147925139)) (node (lf 12752076954) (lf 7674737328758622568468) (lf 12752076954) (lf 12752076954)) (lf 131407411765419) (lf 6442680331)) (node (node (lf 1318945) (lf 1026926274868412480) (lf 1318945) (lf 1318945)) (node (lf 6912794691) (lf 909820590197129258) (lf 6912794691) (lf 6912794691)) (lf 1728691) (lf 126452897726548)) (node (node (lf 15772000427) (lf 1117018059967332448) (lf 15772000427) (lf 15772000427)) (lf 14966972619) (lf 3277077) (lf 1053941275965161500))))))
set_option maxRecDepth 524288 in
private def p19813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ee01283888c33061403985eb0c3131c62038c70994f100c1c74ca1891a141a0d4c3710351320e641818499370d7c63fc403071131c62e285fe95cb2b9425a8aec98cf0d7c1c44c13845612cc2a78c13039517ee08486010bf53196217810c8bff09342a340138bfe004a62ec5c508e90e2e202838a981b12045fb4be3880a02b20fcc22918fe07e25f0c5c5049a0d02368c66d0ae50b2e06f815b059617a2366c5e300b11b2e652805886c30d8c1b085808d931a1423c42cb8c1a05020fdc62318f207ea161c2c30af20b2a361c04b18b91aee0258c668d7308b46324163846a058a35ac3eb18e11ace02a8cba8d53057465046a782ba326a352c061194d1a561da8c0c80b3011c02c414180c605020e4c04b039101d6030807483f301940fc414380c6050a038c06100e10f0603383c0870b01341c241cf8096073a0e6c04b03990436024810c82130124084410b8092042a083c049020d0efe03383be80e7018403941fb80ca07ea1e1c06707851a365f18be08d0f1b0c34a466b8d8619aa32cc6c30d1918ce36686328ba71aec2e9461f8d76187a2fec6bb0bf917be36485ee8b9f1b242e746498d92196230bc6490c2d1a1634386848cef1a1c33b466d8d0e19b2333c6870ccd1a76359869c8d2f1acc34b46578d66195a347c6b30d1d175636885d48d271b4434946478c8e1aa233dc6470cf519e633c86a68c3b1a9430e45d18d9617422b9c6b90ae5175635a85728027175400945d38ba6004a2e8c5d10025173e2e78012998b056c6624c2d80da30b2615c06d18552fe602a8bf8998f034c5ff4bf180a62fc20ebc05303ad080e036820282270144089407b80d201ea5f3c06b17cd051e0358146871b01541c6438f80aa0e3a603c365180d2f7e0298bde998b018c06e81490281330e24c802698fb02e463e4637845a02f41a282528c5f18dc317439180aa0e42660c6050c8532fe29085cc8c8b19e4322465d8c8e1972306c6c90c1917d6012801906f1072e02581ca811f17d40474cbd80960a9c6334cbb81aa0fdc0564cb981aa32de1fc80ac996b09740564cb384be02b22ffc6a50bfd192e307864a99630b6c1624c919922061a633cc67011d32be06a8cad80da08ec056426b84d602b2634c08f18d204221e4c06f079132a6029823d0159058e0b18063195132ae15386289953037c1538c80994f00ac03a4ca58bc618c2651c2bf03e117e62fc808e863f16e418f4ca1808e04222f7c5ef011d317662e81ca8d6f1b3435b8572993b011c64e4c9f8bc618e264ec02f00b1326e05b822b0c51326602386b098cb0d1412b4629808e31bc33c8629039200340028c6498df011c2f3860918dd319e63381cc8ca7191c32945f18be2023a64bc5e30bd93256210845d08a5324e22e8a0083ef01940fb4c918c0a186a10dc45f18a100f603480c7043600f22edc5db0ccd323e611847a991b16142d54c8b8da619c636686708d831b0c36045f78bee023a644c66d0d0e1b62330c6cd0cc1321e2c784610b7d321626d8bf68d9f1b443678c4a81870fec0564039818600e2316c6c90c59189635d86249907186c2f1c6bb0bc531f60258c7c990301240478c69021931fe317863704a931f601680588bd71b2c2f546358c6a095263dcbe90d113186250857318c21a2201ec03d00f531e6365862e98cf319c3124c73809631ca01cc069007201ea439c50f10e531de4628c758a1e230a2f9c5f3011d193635d864c98e706540e54c7186ba10bc1c24c6f80b2000c08346378d9618da636c06f18d70fd4056463b8c76023a302c6bb0c0931a63028c678d7617ca31dc5f51816041a2ebc5d70c75180636486008d63016404786b10bbd184e35286128c431b24310460f8d96183a303c6070d4a189a632c10700b2318e30086c90bbd318636886b498bf175c31446998d9a1a6262ec629011e175c2fb4c5b84a618d604786350d631b242f745d98bb21ac262cc5850b7a315e5f585a898ab06ec60b4bef8b0a2fba629c5270b913146225840f09d6309a2edc5db0d8d17762ee86ce989f017409d4c4d8b0e138c2d44c4b8b0a16fa2eec5dd0d7a16b2624c593070610c2623c27f053531162c285ac988711ec20d86810cc61092620c5910b7d18f6368863c987f0a0461ec2e9053530ee23c8c398cc21b3433f4c37887e0e0c5e746638d86198a61ac5990b9130ce32f866f8da219ba618c4310cbe19a63688668985f0bf417f828d040530b60ce8247040530ae121820298531b3c36886aa984f16a4612c47918471b043618680984310ec60fc41b0845307617e830100da0664122820298370c9c17e4c1980de0ff41b283c8982f0b7c14c4c15982a2a741ce8a94982b303454f83a11525304e12a86210d9218d2608c095013211b2607c40302f611b2320c6c90c8130361d9839b15310e2602a838898171a943034c0985020a62603c05507fa0e22602c55f0ace090420380ac980705c42364c01812602840c64bff87f2105a5fec2410a8d2fee0dd84ac88df0fdc1c5c05506be0e2a235c46f015211aa5fcc3f707112fde2d584a117eb1afc345c6cd0d152fce2bf857702e605d41634bf189962f7a5f7c5ab17db16f45f5c6bd17d31b443674be781e2051a5f2c58b0b592f8e184830f114d2f8641283070fd12f7e0cd824303ad2f7622e842108a125de221844b12ed) (ReplayFast.packedGroup 6 0x102c208804f0e0e2a0c55187cb0252293406d804f073a014c1cf8a710f960e6c55186e1014a028402a812f0f2a11cc3e4838302ba1f0c323859f09ae08d436f46db873e0e742058411009e1c1c36d8a828dbf171454346db809e0e74029839f14e21f2c1cd8aa3081202940508473025204bc52687c901b6057454086db150e17142af46db808a0a9c11a863b0db60e0c36f4a818b3e3682323c5b7009e014c53880450c7617e41538647150e14742e28aa694bb05846a94a3b8142006c0a34a39947228ec0a78a5c9473054c0a48a388db71b6c6344a6980aa013c53c839d15050b7616e8da28f970154028804f14b60e7452a47c980aa013c534839d14c916ce17885b28f3305fc09947918902127a3b8c41b18911d9e13483568eb70a0414d42d98b3a0b642d8470780aa013c3ad8bd1076e2a5a2d9c5b3009e16c43838dab0eb70e7c1ce8aa48e8f111421d878a8b670bc42d94707814a02843a345b38e0e013c2d98a810e0e16cc02a8ba907462e722d9c0a5014216cc3a3c59908e504360e7860702191c1e17887068cfb1f2433e4707886e368c6b487070eb61d9a383c7611ad2368c05080a508e610dc0518dab0e0e0d045c587470b2a0e0c3c847478ee20c4c3e5470781421d8405284731b5610dc2d885790b06166c6d4879107061eac3bf84790cfe0d4c33081250f021c1c61e80f50e8d1e4605080a508e6014c3cc878b0f2211e433e8be90b7612e42588b729b530c446d683830f3236a43c54dad8f9636a43d54dab80aa2e726d4c5831b4f16fc6d2c6c90db1368e2ce85b09b430154029852709ad367e19383548ec30bc46cd475b8ec21d6c6cc87589b3b122c26a4d9b8b3216c2681cd731a051b462c986d11891366620d8c4908f219a433e431982be0c626cbc22b0d85365614382fc9b2706446c8c2370395363e20283908a13124c2844d8d8132025c2e285489b1716842e44d89889e050a18fc16b04720c7a06fc16101be04326c3c04902d217da6c2c23d0432066c1014d8385aa0d4a6c0c5271aff167c2e34d7d8b0e16a26bdc3731af3120c24f4d778b420cb42e54d758b0a16a26b9c44509ce35c61b98d129adf0bb42d84d6d88be11426b5c351049e155a32cc6590d5d314e2cf8c529ad3166c2d84d678ae6359633384229ac709bc2b34d61836e08726afc06900da09a41104d5d890612826adc41d08493566347849e99a701bc0368cd29aaf079c1ab445388be114a6aac5210ac506762c0819d0601173e02581910b9d354e06f8c689aa308d40b585f29a9f0b846a6c1010541352e2c685bc9a9305bc0564d4781a205c40564d45880a0e3a6a1c30711711b3e36786bc9a8310742294d3f97ea16aa69ec4dd094534ee69780ad00d60c0269cccef09e534de2ab8d358bb21b12645c6bf0adb198421242b19916114a062c0d3018a2b02154c2a90ada0ac2699c20703ed34c636685ec9a5f01b412280ac9a5b036c06f8aaa9a5717442f04c69809231a2652cca503ed34a61058d27832a07da021c043004d349624a8d238b46160268dc099012e17142a2426784ce01dc110462f8452094c31781f699eb05cc074811299cf0ff468d4c6188f219fc34086610d82109c21283970ad616a2621c4f3062207d417d47cd86420a1c17d47c997d216ea3e2c31119cd1f0621c8c428f6f12042504781883610e421246a188361a823b9c48118c11da621c874988c2321c393c47b0e131a1436c46a18872321c21286630da919de13083568c2f0bb42da42e383660a620abc06100c619dc3e687810f921c243db86a10d3a185c36b8309061e0c343b987270e920b8c140829b01e6055c0bf835306ae0c4419082690ed233d43e285910f82348628785bc8f6f1c243c087c906120c3c1868cf50ee61c9c3a487c105c60a046788299037e1eda67ac7090f021f24184830f061a1dcc393874905c633d414081ff05360c941808d1f81c6051a68ec2450681346e1b283909a33196434d4d1788be11ea68ac2810601344e330868b093e15bc2114d1188ce1162687c41b0cc2108a3c9c281053d1e0603387930d7e19c403187809a1b09bc2b047938cee1f342c285ad08861e4a685c1ff0601342628784f49a0f12342804d058cc21184681c67f08f1115622f84549a0309bc1ab4cff8d7e16b267ec67f0d02198436084250ad616b267dc491091e009a67bc06700ca13d2135c25b04d533ae29780ac8f5b13ac2d546778cee1eb23d1c1bb05311a7e0ff85028cef018c0338ceb0d3e19dc3c0c7a319be1e02675ccf70f8233ac033806509ea142c2e483270ee60c243844cf983fe0bea67bc70919ee0c243b94cf7864e1c2467ac30f061a1c9c3a481ff05020bea679c2690ac506660cc820299e3019c0328ce099df1b0434d4ced84c20d42675c7930b321f24220858300c61e8c674cc9519ca19ca673c17f06a5339636085ac99c70c9c2e44ce1890613da66fc41d08ad193602586510c9a317c66ec5f30012072a66dc0d30319187e0b880d3196d0c661168345063117f6249850083f3059c15381068353081c0c981f881fb17f430f85d3035203f2661c55d082d126e24d8cc286d312bc1c7436786d20d9c2c04cd984fe0a6266bc35f17f1335624684a499a714842824cd1816200ac02c4ccf86820a1c1804ccd864a02b2665c23f02fa32e2664c5230159)) (q (ReplayFast.packedGroup 6 0x2da45c1861b18fa32ac2ef8bb50c5a0bdc6938b7c8c13040c07d83b71476182230dc055045608d41188b8105ee2dda304c14900aa2cd2206c15d0f050b2e20886fc829703ec081802d0142015400d83db07ae051c3ca814b07620b2c2f685fb15d50b2e05b8185805a1b320a5c05500a22b845898b2f059617ea07dc04f00aa014452a810314f2052c07d8a6502ba036c08486050c3618242eb8603148e2a4c05f8411030a054c2068a3c882311dc208440d817e013c02a805114aa057406d81090c12175c605805314d6024c022801500f608145258a7314860864207840d14ea1b74115808e9497013c02a805114aa057406d81090c0631e40298a6b0462349a523c04f00aa29940528093082e152c5238033006a28f41ec8a88948f17ac027805500a2295406d805314d601142fd8a3d07b22a241e78a43152229cc1ad87b09487024c00a807b040a014c02a804f14d6086453a822b017a09522fdc1530bf51ec603281950ba11e7601985fb816601ca07dc04f00aa03ec0978a9481f7028404980fb088a11242fd818d05de1ec22fdc04f00a210dc079813481f7013c02a80fb147a015402783db07ba2a4c1d38a8881f7013c02a805114aa036c51d8a6102c217ec019814f01f518660a986188297013c02a8a7900a229540a58a950dbf0bc4226414b885610fc22185b30f61040e02a804f0206052c36f8a4b0f3a04a4523479d809e290c02783970f39292e36f814b00aa013c52547c780aa013c3e38a8915260ea454c47c78f8e2a3c1c98a9e94971f0c53c4a4980a2013c529839314ad1f1e1ce87c6948b34d42aa4a43825229123cec12914991dd6529839714b51b7e3ba83b10dbe052c08180550db601540948b028f0f0a9c3534783990601623bac05502961b7c5c7810302522be23b6c48b09491b7e0a580550db6040c0a58399074a04a457e414b8296040c094876d0dbe1dd41d283d7160d1dd602783d714911db636f804f073e0e7452646df80aa0f5c36f8aff00aa013c5b98a468e8f06440e446df829604a408144d78a2212ea1e8c5110626352a0a5c10309ae01541eb83d114761b7c0a58af517322e5c594844f024a1e7423b8b468dbf013c51d83d107ae29f45218a7b14be113c092879d08ee298a0a5ca3b07a20f5c26b8051073e2c345d08b2d085e113c3c341038dbe040c0a583d700aa013c3a38a79075e2e3a3a3c3a3072a29da0a5c1030dbe01540278a7f14e22e6a091c5890b59040e36f8051009e0f5c08181230e8e04d41778c00824701540278a4b16020e6457d41038dbe28ec1ed83d70812135c028804f00360054091810305d20b843a3814b0eda10bc52c8399162d1db63c587750de61e5c3b68cfd030211f23a3c7470f061dd20a5c055009e2a545a98ae9166602dc0a546df8036005454b8acb0dbd368e58e83b9163d000e05c822b0bde31a42ef800300b12c162ef80588dbf015436f8b0516020ed457f4b0587460e7c58246df80aa013c36f8a46952f015454b8da307460e7c5d24da397360ed45cc4d3180aa013c6398c151a620e6c54f4b9d973a2ef41dc8bbe973b0ebc5ce4da187320e941d18bc498e70e8c6394d53885e1e2a592c055009e354c34a8da1164a2a4a6d0c3a107462a7a6a9cd3118e62c92698c055009e30545514c73873e0e945ec4c61832a1b0a5e8c23118e51e0e221843b0f052c9602a8b929543059c65546cf8d9e323254bc055009e29e453f839b14f91eae5508a948ef71dec3d544d78e0e135a3e1ca83072e29da3bdc3830f15135e3e184d70b661ec4027877b08922f4454b8aa1951a0e5c5514a9789ae16cc3d8877b0892013c5e88aa10f8601541b78a97182a2c9254bc0a50126105c029804f14de2a8c54b84b50f552f4626b85b30f621dec22487c307320e943bd8b25964a16ba5cec3b117991f0e26b87c3081216cc3d88055009e1dec224844d17262a523e1c4d70b661ec43bd8449089a16cc3d88055179a1f0c27187aa97272e4c1da83b717992e4e5e383b917912dce1db8b02964b1afc33084268297052c01547cb8b521dfe2ea86bc8dbf292c1cd8a4889af013c26b85b30f961b7c2268a4a8dbf1f2c26b8055009e1b7c53c812915291b7e2d986df0efd1f1e1cb8a8a8eff2c9426b84110b6602940498053009e04a454e8aa114de2dcc20b84b5152e1f1c630877e96e7135c0278aa2964b013c26b870714fd2a9e24584a6954b08d46554a87814a024c1d18bd917b62a5c20b47c3814a0284049805517962f1c543841689af135c3e1841100aa2a9455383b9076204a45de83d7178d2b2e1728102954f16cc36f805502522f32552c4d70f860e641d283a3154a04a45e24aa587461f0c26b8129074a10441eb8bd889af104426b8399074a2c1c1eb8afc952f02940508a87950211ca26bc41100aa2bfc58183b107ae2be2269c4d70aea134a3e1c0550f862bd41d28af68f871f0c092841100aa1f2c5cd8ba514e30e641eb8b928f9716cc36f47c380a2013c09d87078b66113236dc6db07620e645cf46db971e0e945ca402b805634c403944118db616cc208844d0e0d1e563ca8b25029e2b3a3cac15302922b2a383c3b7076a01545e645db8b5e176c61046e18b0a16ea36dc5b30db61b7e225843f0f2d1b6e208804f00aa16cc2268a948c8f06446cb4411881e1b6c1ce839b073e) (q (ReplayFast.packedGroup 6 0x135e2c684d68b9f012c6a841358b1204d22d9cda1173905960b28d888a831084688453f817a1ae2026c04d0d6902260bb808889fb05dc0a3449789b21eda238c313188110d60be8be0816302c4352442d82ee2f9a208c4fd18591036203824701590e062bc82fa86ff093c1aa434d861a0d321bec30d0e190d3618586e2869715e460d42e9850e0b12165c2f10b69095623e855b02fe093c1ab421985da366a0fcc59b1add071e2cf8ce283370cb46c541858afa13520c1c48d094d054e14082fc829f081c31b41418802091c27f8542826b10f420d8434825f0c3418788948207164c2c4858f145503f627384e109d6285a059c0b3182903ee18082171839036e0598a9f0d2a2a8a059cc731725029624b80268147161462b85ba8143066c615408987fe11c203ac2e90b6101ce24c83c70a0101c60cb81d680a314fc0558540806b07fc10f4033806a03f2015c77f0b55007625c8d90802b014400a802b003a00cc1d183a5164500ce028804f14b20e8452d401d80a2013c015801d002a00cc038812f14a101c61d28051025e2c2a019c02b002a00cc1cc839f074a014403883d7163101c60288b208067040c0158051009e01c451b8153006617ec2f4860d1476293c06e815b028101c6015801500e60f740384073809e01441ec877480e301445248399073e2c52022c41d084500b62ee85ba80570054081801d014600ac038802d008a04bc3e48103002a0074051802b00e200b40228155059501161eb812f01b6014c0278a9b14da299c1f4835d02ba0114084860b0ca60e1425a8a9e808b10bc383402d814601c41e5802b003a04bc08180db002a014c027804507a6022403980a114da299c0ae815301661e742f685eb0c0a00b4084808d06fa01d2050c103006600ac051801d025e02d43e4815d08221862039c02b002a013c0394089809e0184039ca3f073a2902038c015003a028c0158071025e040c02783db147628e403985b3085e1bca039c44d014500b6301802d0be101c601587c6805b0e04084402b81460074097801507320e94038802b005a0f645a7402d805600541d280a3003a04bc0298b3d00560054081802d0146007406d8073074a04bc0228ad1016202240f28b3880e700ac03880a3003a04bc00a810300e602c405c8acc80e704bc0528093014201cc2a5841681430e945a24073874a31f411585e70bae095456880db18fa177c30081f90bc217ac1d2802d00e6082c0a78b2716960bdc5a0402b80e200541d2839902060f5c1ed80b715c6054c0154071802a040c01680a3003a04bc07d80b700e204d402c839f00a6036c05280a10bbe180401e846d16dd04d609a80b7074a0e7c1cc802d01b601145e18b6100b206442ef85e10c020f4c3548bd306fa019c2e84135808a04d41cf83a503ca2e2209ac15d016e036c63e822b0bbe178c30086210d520e0c1c08cdc80e30e7c1d28aef016e00b402c815302ba02dc01685e10bca17ac30e8071060e060a044c061011103ee1cf83a516ad02260c88089193a0df46954089832201840588c9d0bbe180431085cf02120dfc04481ca8147005400e8185014610bc07d40a3802a06140518103003a03cc028804f026a34c42d983a30732014c60083d706960b5c5b38bb3054e1daa0c2c015030a354c05183a5073e2a1c3bd4185964a005405183a302060e941cf8053008a16bc36386851b422dc41e583d917aa2bc41f4835d00ea11f2051c0a3002a10b400e878b089603ee17887968147040c0798051009e04d4027805314de00740818c0106962a1415382d705c21d6437680f50e5d0076027801d014629a453e40a3802a013c1eb801d0f8501d6019806101b605742fd80b30bda17a430285d30bde071c083401d802a01541cf83a5003a02c436d8ba707b22b7a00ec103005a016400a83a5073e040c01680a300aa014c0288045003a177c2f086490bd61b6c5b28b11174e036c1e583d917462b7c1f4835d078201d43d884ed040a080c5bd403d82d210bc084401580aa03ec00a86db01f6015400a8b9f076e0f5c5cc4015802a03ec02a803d043206145c283b9170d061610c8015020603ec1a680db014201540298b93030a0ee45b68c7d0bbe18040fc840d177106160508185081b0d2c66d434d80aa01446d14219825e00520c2c0b900aa014c0288b1d16d62edc1158aa082970794253403d869a300200ac0fb0206015401e8b47002a2d0c0a5805504322d520a5c055005a2b3c058814b030a17b4039418580aa2b3c05881848297015456780b100a22c240298b3b005a1e540a58b4902ce2a920a5c05505ee2cfc0a5820d03ca2cda0a5c05300aa2cec0ca823101621b2c0fb401582060154028803d1612036c0298b3b01f631f411585df0c5a18040fc8b4902960054567879505ee34a459f4015820603ec01e80550296014c59d8c7d0bce175c11580b90126005403d82050612094a10cc3b707622d441ec8b4c829701540298b3b18fa17842f580b9005a052c5a88219169a0ec45aa421980aa0f640398ace829701541db8b54807b052c20880fb076e00f408180b7005a103402a8051163d052e0a5805517321b7c592403d829603ec08180b7012601540298051002a054c0a4860916d22c6c5738b3102ba01ec102861b007a08645af8b7d193a06441188ca48c37014402a8b1b00a6) (ReplayFast.packedGroup 6 0x29a2158c58f08ce108415885ba98af0ce429785c8966710742108996892b0ce459982fa814b12540524433991210ca625c3211b05310e11680c118b5310616a8a74947f321c51f86d4971f11045c74c3b835a06e40134c3398662fda459c8b311f930ce0cf8c16985b0b446044c2b860a2352612c0c10c5d308e2938d810ac2332c2af4c158cde3502566c58b15992fd62d48bf51ab9300634586611aba30042124b0d8b2e09e42b942e9850e2c341744b1b8b1e108423382b10b7d2b2e58d8aca98070fb41dfc65b077d2ee62228bb88e4f1c9c2df4c0181e6067c14f4bed860e22f25a3c305168d229e45388e88cfb19f423d49c188be11844e04be38b1e16444694be1890613ca5e9c51718e906760ce8b0a914f0c2c4534bb9881e340a5dbc4e717412ed661a84070bd92ece1ff846c974701545f14ba1888a2b8a5cec45d08f52e6e1b38390972f164c20d8d6697272fb42d64b8f8b1233a25c4c0ab048e2e1e23685cc94cf19fc3698a66970b0a0417387a29707143c5924b8188be16142238ce50ce61b542298c4b027e0c440a94b7d98760112533c58f08c2299a5bbc2ed1a012dce230879696e30bc42d84b6f8602347417e4b35813211ca318c50f0b2216ea13dc327166903e60fa84f2802709f413d801301f107de0c985d30c6207da5a0c48b095111462288b4108ad2db661285ac96d3143c2aa4b678916348a229c41d08a52d960de84ac96c334e42d54b5f890e145c2794b5784f2162c155496f889625ba5aacb51124a111447d4b51889611244794b4f96a211142258b4e96a72cec17d4b5196a611245a84b539326110c4d14b51887627325a7c43f132d25a62c2858b0b0e25a25a6c3ff080229aa5a0c13f16812d2e243850d09e52d265a4891b08ba24325a4c46108be23fa5a3c893060e23a25a2c4eb12712d0e17e82ff00da2cea5a0c45b06952cfe035806d05fd2cf62038c0296770a341478026966b0bfc17e806d0af22cd21a5c34b16612ce61938352966f08ec1014b35864e30bc17f8b33848e1722208c2fb08221602598c3270b952cbe28786e0965b36942dd4a45948a35d2594c4870a2e310c6a54b278b46075424584d0964b34dc6464b238a22137c2aa4b2189aa134458fc40507112c7620784eb148a323258dc30b060a227a58cc1f5162f0a1c19b82fa953310c43358672943713ac2748a1a8283050454c489195c21ffe44887fe937b117c4de4b158626321a589c95b12fa0c4c4fb4b1188ce117c4e64a919522223a402c30f10092c3605082fa96170c0417e824504052c261d983ad07422eea4e2c46713892c1e2be82fa9603323c2d64aff825e200a57ec30b0fc92bee5fa85a8892312440d784a695f30a1c19982fa95eb0c3440f4aef85da09bc0f648b3861622ca2cec2870b3a1602575c34105f50c0e143830295d334fc6bc4ae7860e2212571c37314d335ec6b286909107106c4e147d991060c1418687d894bf0c3452f4883910629a2570c30b061a1f9a533c5bb14ce11e2211c44506e6108a568c30b0fc12b3e18587de95972b2c4704acd84f21adc67f4a5b83aa296a45fc30b117d2b2e183888a95430c1418588aa9497051c52582fe9537221418787f295330c9c1c04a9788c216ea548c30f0ff92a1e18787fa950b1a4c35e4a7f8902161c6424a7b84f216542ea4a7584de0d4206dc6850cda199c2c7841b08c2036a539c3050ff529c6285856094df09c46594a6d89d235ea535c5990b8d1f6618587d894d31f5418387f094cf1024285855e94ab161c52a4a658812142c2b14a6386161faa441c3091105298618587da94bf0c2c3f14a5b8b460ba2448c30f1121220e187888294b3106c40c4a57860a1fe2410c3051041295626d85aa94a70cdc528c5a10b95293e1328566949b06dc10f4a4b828e333a524c57906010e061c085ca948f0a1c19a82fa948701e41104a418dd20c2439a474d86fa1d3244ac3050de11f2644a87c8937b11844de4a3f8b0a33924b9c30512e528f6182898a9477164418985bc9473162c2d54a3788ce2402015c4870b0e00aa50bc6670d21271e3fe830911c926c626f87970d731ae436a49ab89be35f24c8c36f094923ae16388e782e603a40a34141864e050244ac30d060a209a412c4e50aad1f26401830911d51f1e3bd86cc8f870c3441b47b1864236523cecd710d7d1dae35f85ae8bd71dac36545e98bd217aa3cbc58d0a2216ea3cac12d06ad1e2e186883a8f070c34435477f861a21e23bac77513651dee186830510491dd628889aa8ed70c3418288288eb3143c28b89ac8e67117c23089908e5f10746b640db884610c41c98478816702cc06d470d883a337c61984228e0f119c4e346fd88be1b3a379c3371b291bbe18688068ddb11f461185ae8dcf14344d846e3870612ea36fc0f50f011b761b98c208db7143c62c46cd90020c2447446cb900a0c2447641c186ee070425546b98d82323235ac5111a951a963fc830911c11a5627189f88c930c344174637861a211a316c2d70585186e6778d088c33238c18487fa8c17182c306c30d060a205a305c7f30612236a2f5c7ff0612239a2e8c5eb0ba1182621f89948c07091c2b041418b9a172c2cf81408bf709842f345ed8b32172a2f5c30d060a1bba2f4c305061a208a2f3c2eb06a117762c2858b11b1174637383090e65)))) (q (q (ReplayFast.packedGroup 6 0x2182642c48114f525b6642896c933311244cc499f8892112c4cf494b860a252a62ac52f0ac12d86243850d09be2d8261ac17102da0d2a5dac327176a17b462a8c3499230bb46764c55999a2ce2621c24f0d3930ce19383509863142c0cd4c27836e129a606c407196529ae2988a6a842305dc10846e389c21b8a129c25319392fee22f86e0971b162422e8c268867106c2c78c8708c210e42194a6d94da112457d4aef983e106c6184ad18bce2f8251fc1ff05fe0bec07784fc907f147c2fe480d80da091c671470180a2150c20385ca8dff0fdc1c746fb85aa07540f64659994a172a319cd230ab5094e64f82528bcf064c103862e8b73057464881068ae3002c008c0110d8514a61f983e708f10abe024804b055d144e28984630b7513062c38c0c86c7092c03842ad8a521342020c2e500810aae2208a3e84a30a0c01380ff053501060dd849117f6129c14e8363008203fc01342158aaa196424f420d892613420e2c3e502d6310a07cc18906560d3a05ac5d9093e135c1c985548073207401c86c50d7a1a5c2ec8be9016a07e417688590b1a03e442b8481041a071442e84d90a221ad410a8556838b07e442c826f15de15840e2850b09820e0c41f420d80721afc07c885703f22164345819f092e21741378d7481f30bb42d885790aea315412884a6816b217c05a8857103a00e435e8be90b0a08342de83110d7e1a6407c8d5084a309443fc40f988fe15f424682fb01f2216a128c1b715a108362858d0d10ba0834287818310b502d640e885f0b0a00e435e8be90d8a17642f3885d0df61f8418587f905be02d42de8825042b0c4467540b590be161438085e710ba1f8418587f90ae20b7c01c86bd0c7a2fa436285d90d7e19c4319868b0dfe142c28785130a2a144442d8859092617f428181f51812067c250856f090a16e42df8b8d0642203415582ad02d21b0c128855b016a08525c6c2df171916e61de83110b72054c09f8459109115c62b8827718651bee40e85e710ba1c0442f80390d7a2fa436285d90d7e1a2c13086fb1aa6143c34e46fb840a161440e86ff0df6067c2508d5d08fe216c0ff869f0f9a142c40685550dc216f44128d7b82d60c546884d53806a216a2f3c26f10be161401c86bd17d2158428585bd062209bc2f3470190be161401c86bd17d21afc34c8701002a354c42b84db09ca216442e826f0ace1584285851f0a5616f442d831117c207d46b24d5390be16dc6a9885d041a35aa6a9c4df10b2122c6a8c4a7041b06dc0dd81a59af61f8201ccd510fc2354c01c885d034a217c6468d8909ca21645538856834b07e417685b110b215e42ba8c17094e1fe442b81a509b22d7201cc5b71aa635ac42b826f1aa200e426e84e910b207e442f40398fc2323442f82ed1a8e07cc01c820c9ad709bc55385670ac2129c1fd848d0a92092c17581ec9aa735443f08d5310b235ac42e8d8110be29546c14d8184de067c3f08d751b0535ae6a98859033e35443f085111b12217c1768d8110ae136424b8c7b0d160c443568d6a9b13137c6464d539aa21f846a98d8390ae36060dd8d7b86161fe26b2c2ff06aa05b46714d5383f2354a6a8c2611aa2215c6b2819f1aea354e6a9885e9aeb1c0400a81f905da21641a88357062205bc63d885d0ace15841268ce298f71ad463d84969acb098410f8d651a8e217a6b2cd5110ae354e2748c8c9aa309840db821f1a8e217c64684a70916138c42c4d4783f20bb416c8bdf03d934fe1678c4699b30b3c66c4d1181820f9462d469d89061a3c34e8d11094134e6134835499fb10f467e8c4498d705b403580d318d532de067804f02fa32da632c16918c934d624685029a6314842b04d2b8a42140a32ac6610ca934a6249869e9a4f0ef42804d25883610c2580c4471601348e69a85aa9a3b09dc2ea4c8b991616a2688cbe1033e07d410f4d038a42341a67fc2690ac133f668786be99d7093c1a84ce98d3e07fc583463b809218ea52ec06314b9339608982850535338e06980c2892b1724123849519bb0bfc077814699b714b46754ccf994a17242e58353199b0d44659c2411a8d3296198832f015906060c0847a96f7112422589a096f3025c04c85448f57029c05485448b6716cc3d542cd858e076c1664b5b821e0b225acc37716c92c462d181d5164127ae2be8575058d178630785e0899313242c049db8b4613524becb1112fa27aa081c10313b52b764798045121d2b6613f8d24841b2d7456f820d16f52b4e035806d060108460be82fc8417082c5bc8add041a2d6a105c20b040e084456c420b95a6082c5ac4c8f980e134a641c23b0482140a2bfc57f0afa320a59ac09516692cce2178a5c91072ccc441899c9727168c144858094f30e741db8a789337129c2be829885070a0c142802685130a244cd49c3812e02642a4499b8516009a4c9c585172500b62c2802c8007012c001497d88c2270a399c73312f9260e222843f11dd25f64c98467133516962d2858081cf25f422f898281cb0394073858093b7161c4ed496f836e088a35cc6b90dc1170e2e1858086470c8c66648ad915a1124183896e990b0c1447748ad8892110c4564c8386da2cea63ec35f071913c624184f098eb13745134c7385be34025a3c33718a5229e5a388a6987730ec14c4c598a1e34dc6ba46e38a1a1b8a534c37309ce) (ReplayFast.packedGroup 6 0x302c329800b001e2b14214842f1b71003e08d8ac11b560e6c55e400b87e208dc25c804b02562ab41c2800b001e00f4562811b158202ec1cd85f71b7a2b0a01ec03d155204740858ac282630904061411b9b622b1c08d83f9019e105c12785608237013c1fc80cf001a008420b8cdb08e5042e1d08ac6817f35e4554400d82b23744558810b158202ec6ec8a3502562ab40068ac502f605f40bb8aa915722aac6968235054e018c31d840b023500360858ac11bb228d40958aad08ee0f9405d8dd11562012c0ac800d155205e40b98ab9155608d4031808f0c3a04c2006c10b15820f940068abd015205c40ba8ab906d202fa0b8cdd9146a37445588171045636c20b8caab02162b041f28dd9146a02ec52e842b1b55058e1d58dc88237046c2dc4131830e046e1a28db0817f3744558810b158202ec05f8159046a32f205fc00d157a02a40338abf06ca0e2205dc0bb017e376a006c10b158200341cf8a34801b0034554811d02163714560400d82162b041f18dd1156205640988aad017e00342178ac502fa05dc55c8aab1a5a08d415380630c7500360858ac102622ab405f83e3001a2ae40ba8aab14ba3744558822b156a042c560839f023500360858ac102622ab41f180bf1ba22ac411a800d096a2b1a098c10b15820f8c6e88ab1025605b40b8816f146a2aac5628ab9017610bc0b1410b82162ad46ec811b9b5e28d2085c0a9012a105c2a58dd11562376451a8ac71b422abc0c8824f03da04ac55680bd0456012c0ac80a9012a04c408d8ac31552375431c853f157205d40be8aab158a018c21585f3021607341f581cb157a2afc2578ce69bab3744558822b015218940e584af096a37526eecaa5157107360468dd1156212d41f781cd158a05ec0be8aa9054e2ae205cc0bd0172376e556812b146937466ec8dd084af08bc12b4dd9958e02a41d88abb074a319e6338abc9baf09d455c4dd5871e2af26e9c3691579370e1f883ed1b8537460e78a349b9f326455a4253946a2ae41a2822d016e36245578253040e2acc5f88dcd874a2af26e5cc9d155d32660ef8ab684af153c12b46238c4632626e4cc671575363e2658d8e9b8f05e40894623805e188a11cc22d04722ad456480d507f632a21f0c3e106b60f02303c39d158d073e0f18ab6821b0ec41c8835f157500360b38049054e04342f98c810c4a00340e7410d800e002408640df839e181c06f42bf82ba057c55482bf157137161cd8ac29b830d2421a4d33957a31e61d28ac68ca305f462e4623956e076c557410b809e188c3138c791816042c08482a71a5a2adc55c806b03d205d46978aaf015a2acc11f8d331569193e6d08aae822f193c3288c0b18be042400681ca819b013c06680ac822b045408f8dc1022e2ada03fc07f01160f8c1f083e507ce2af455f8ac5159201bc6738c0d01962ad208fc11f156d045608e8114995f08ac1188ab5195e2aca1b0c3fb18b9045608a8dc506c22b026e2c3e307c2370e6c88abc9b8328d45618361076a2b021b0cac31af228d409e82bb05660e8c55e836717f1010e1b080429b7f014c64e8059155e00a40cb8031004e0d8455d4dbd82ba04745544dbb873636aa6dccaa91b6f04745614db59b5a031265bc3ef196e2b126d9c22d157104ae0958ab69b632ad46d7c1eb156d36b61cf839b146a04b4561451985722ada179c111058d09d615a8ab6842f0bcc2db8099048a085c07d827509da14dc2a58519159131860328c60960b073435d862100022c126d5cac302622ada65bc3e907c62afc560806f196d36a62a784b3031e368e0328063156618d617b8aaa831f08ac02586c30bee18d40c781950cf20814559851b05ee13b41798b0a9b4307a455b461f980e2af2065c1710806015456380211b42187c0568ac101960edc51a4da189962ac411584af048e14ac5598065032a1b0c6638ac11b2b0f846c8cc07157d32ae6558aa89b13076c55b4d83956e046c08f8a351b030e8c561415b82b6045c556415b82b633d45554d7982362ada2a6c0210a9a153c5608ab5047e1aca699c1931a6535461388567019e07ca174c5a1066e172429082e887330e64546839f17810e661c983991539325e1328c969493132c6a24017802e088a106c51f041925be180817505f51ef60cf80348e4b1084218409f87522f1a010c725004202760dd82e5133500863928021013a35443ec409d80421c94666809f013a34341378567167e0c9c2a483d70ed91c9652484e90e491dbe13781f28e4b338c3a28725060a1dba392cce30e8a00846af830b0e49008601087bc8e5707540f840219af225bc3958ce3061600826bcc4eb149135d6169827f0f451ef652484e909d61ef26a8c2651aa11d4e20d843d0849070e0dd8aa6804329242758752802f005c01082650385358613285608a1301bc0368508899f15e42be84ce9493338c5244d5384ca01a40368220949329243ab830d0e2929265248761013a026c036806b1a460d0417f4a4980da01ac5248d6e92df01a4036896e9aa301a40368d60830b15e40c241278b6a049c2d885791879348e1438ad29a2b168c675c1d509aa15f41624ce380da01ac68a464b809a192c0b24afb95f635e2536c4e914d93336036806f1941325e0d9821e8bff10042ff40b1992e02c2659c40f1211329614a84c0993f07fc3e640398072)) (q (ReplayFast.packedGroup 6 0x2aa4024807d00c605840b28ab1031e2ad406680b9095e0074562842f07de17e43298010803b007456480e91572171400f818f156a037c00d800d02e62cd405640e9831e2ad40b28ab1011e2aa415380e8831f007456481651562023c554816100c6050c55e807d01b2006c00f800d048208d40b980ad01aa2b041f18ab7166618ec56282a3054e370455c4173803a2b240a181731579033600e8ac902862af4066817387f6181c56040cd827e009400c801b003e063c0a18abd011e2aa4006801d15922ad406f817302ca2ac41538ab90ca22b14217801f003602b405c816100fa018c02481c90bf219ec2f8860f01b2009406685b708d2113c55f81d389fe0f22066c9c309fe03320e4c08f155205945588173054e2ae455a80df003a2b2409f8143157a009400c801b003e00341ef83ef07d202b45628abf1b1a13fc0c7cb3b060105ce55a80df02ca2ac40a18abd011e2aa400d801f001a03a455c817307be0f8c65b80ad018a28d43538aac82e72ad40748ab901720074564808f155205840318143157a01f406c800d190210bc5628c7106c2159a074c0df01720594558817302862af40478aa90036007c00683df07c602b456080cf018a28d43c38aac81bf02e400e8ac902ca2ac40478aa902862af4012800d0156093455c82a702e60fbc1f48ac5157e0f2429c8474803b0594558808f155205840a18abd00fa12e41f8801d01be2ad405c818f054e0c7455c40df803a02ac0a18abd02ca2ac40478aa9001a08ec11f8ab31572065415380df08da2b1200ec143157a059455884b9011e2aa406c801b003e003400e80af017602b456083f907ea2b143258abe803b050c55e83f102ca2ac40478aa902c2018c024807d0bee317c0e48ab501d2007451a81cd800a1ac20e4c08f155205945588ab702862af41f8816100fa018c02485f718be12e40f28d93155d063e0a18abd07e2023c554816100fa018c0b28ab109721aea0bdc3f908d905960b28ac682e7023c554806302c2036403e863a82cb050c55e8ab703c608c20a1c08f1552012403e81c9039a12bc11c818f1562132c5648ac702f62aac031816103a617dc2eb867902862ae464c8ab50a9e095c189851c8287023c5548049047207340c78ab102f62aac0b0807d00c6074c2fb86790be2183c56384cb159212bc06c800d0a9a050c28e851b02ca13b460c85b708ea05ca0e9c1cd031e2ac40e9801b003e003405780bb015a0fdc560417b81de03c40bd418f811e2aa4012818f02d231fc562418f804a007c0478aa903920a9c55c807d039a12bc11c831d0546003455b818f156a0d243598ac101760d040248c6115660bdc55580630d8617dc0c88679155e085c1c4418f831e101465d418f80fa02e411c81cd095e3184559808f155207241538ab915920d740c780630c690d7656480250aa22fe4560431d847e091455a8ab30172318215ac1cf156108e601283df07110736012838c839332ec2018ac5011e2aa41ef816907ee2b0405d80d900fa0ff455f80670c7505e664c8ab082cb100c1fe8ac5089e2afa0adc2a7039103a605c84b90c8e193a047c08f01560094074408f804a023c074cd8307122af2047c08f02f202ec11a8ac107ee2af40748a35016e2ab408c8d8081d32b240958aad017a2ad405d8ac107ee079c0058aae811f073455c808f156e0adc0ad408f811e0ff41fa8abd15820e7c1cd8db71469023e0748aab00c601f41ef81791562012c047861301b22afc0b28ac5080608de6c18abc846b006c00f800d015e02ec05683fb158100460088384839b03a418880eb05f905e628c80ed01d6008c0eb8179157a05ee26284cd0b0105e60e7808798f228d203ec01f044e006c006808702f22b24011807d039a075c29980ad158e05ec55e839d1582033c118c3a51469073603e8c99156a08b46eb417b80fa05ec0bc8ac882f700946c7417982f201f2043c07d010e2b240bcc22f1b9d05ce56280cd82ca2afa043c08707f61014560808d8c0e2af2043c01f044e006c00680ad00fa009400c80231676021c04681d70a86152413883371b662ad2046c4c30991021e012801f0036006459d807d044e0364011800d01da03c455483c915562afc04384af09962af417e864b18ba2b12043c1d70de6152203ec07d044e036401280190036007c011800d156208dc11a822b04622b2455c8ab51566021c05680cd146a2cec17b8aab011a080c07d826b155e346c56283c9157e32742f08164811b2ac411a8ab9010e08dc564808d0ca22b12046cab104622acc11b8ac909fe2afc276823515720bdc555808d01b2009422781650c2a19741e1835d163e2af2043cab1046e2b242008abf080a2af41ae8407158a006c0b88ac104622acc1158ab5046a2ae40468087010603640128019003e2cec17b8aab089e059430886150cba0f0c27680fb155e06442e9802f1b7628d20b8c237159200341fd8cae82b3171c2ba8500823b05ac0ad82b71571037e11b842f0972037a085c3e707e20fb45608abd157e01bc35940578b6e2ab40ae82a3015e024455a800d00ae035c55b82b5157208e41a2831d0c86178c0ed8dca807b04ac5568405021612bc1c8835f0079042e11580bd0322072c62f810b158a0f946c3811b80ce3642085cc9b007b2aec007c3a9158d002e5588191157a0074313862b18be) (q (ReplayFast.packedGroup 6 0x42c5608ac907ca00445628ab1156e37046ee401b8002022c00e8aa9001e02bc0058a350546006c3148ab080370a8c0028abd01160074554800f015e002c51a8d89155e004456080c501aa2ab401e8c6f016e34b42eb8ac700362924564401b801e004456080d5156a0314556854f0a7e0bdc55c4011800a2af41f283e7158a2b242658ca6800b0074554800f00160f8c1f883ef15820314001cac900362b12000c0050002000c5588da3001e02bc00586231469000e0008da300060016007801d1552057455680c502d22b140058a3507562aec6d68c9b1579000e0088ab5003a2aa400780af0132002c51a80470be61ac40018625000a072c1c18dd2802300046d1801d1552003c0688aad02ba035456080af0132002c51a80470d6200c455d839f18cd000600e8aa9001e02bc0058a351572059c0248dcf001e02bc0058a35003a2aa455c8167009200745548ab902ce002c51a8047001e02bc00085ef0bbe012c55d804f005200bc5578197001e024c048800b146a0044013835f1a65013e00e8aa91572059c0058a35008e003c05780010d61012e0058a350062013a000cab9003a2aa4000800900962abc02785df0c42056c6c48ab0809f003c057800b00b228d2025c067157e2ae4007804b155a36d430f404b801628d40318aab000e00745548167001e02bc0088345193a177c2f284fd0c82180430e8ac50d52061c230831a807b041c6318c9c803b08dc08f8011001a044c08a82a3001e02bc04c800b146a007456080c501aa2ab409e8ab505720adc15d82b315622ae45cd822b02be12bc582401d9586002c1da8a34801f013c55e801d001e100c0258ac4801f003c560804f157a002c0b18a34803b003c560800b146a00741d58aba803b013c55e835f009e2af41c4804f157a0ff455f8067071a12bc029400f801e013c55e8055007a0074558822b001628d405c800d07ee015c5638021015a091c559808718c212bc1d8808c810f015c0278abd00aa0fdc0068ac7004202b4126808680af013c55e808f00ae2afc564804f157a0fdc00680550176021c6978ab309de00745588195007a08ac0fd8bd08177015c55f806700a6013c55e808f895e1bfa029c00f007a0074558822b001628d405c804700a5021e55c83f7001a05ac0af8ac5155a329c6638c5308e5015e027861e801f013c55e800f15920fb46c8400f80ae003c5624057807a0074558822b0172002c51a8057011e2ae40278abd00aa00341f283f307d62b045648abf049a31b2007c0571552022c0278abd007a02e40058c9b1576003c560801b0196351202bc011001a04540894053839a1b0a00ec01d009b0134560401d803a090c559824b159200f405c800b146a2b1c2a78d89155e06a42778abf07960ec455d401d803a013c55e401d809a2b04029800d07ee0074056404f8016021a025c04b156d01360058a35076e2b1a025c11d02d22aa201ecab5158e05e401e8021001a12cc25a8ac9157a09045d1403d801628d401e80551b9900f60258ac90042002c006804f007a2ac4269804d195a02b45598057047e01945e88ab90c4a002c51a83b11576326c6e185cf158900f60058a351b9a002c51a823d0042003401e404f801628d40268dcd0016043451a404d8042002c51a800d01560e9455e803d8d6600f2025c021001628d4006804d007b0edc560400b9b623684563804b15920084027803d1582033c006800b07ee02b455782b5158e153c11380b902562ab425981910396304c31282070c722acc29f82451571012e5638021009e00f456080cf001a002c1fb80ad017204ac5568247049a2acc55c83451b42179c557400b807a2b040678ac7004204ac556804f001a2af4025800b15920fec056824b048e09345588ab315722f443128639029e193a005cda1155e073c005404b819e2b1c010804f001a12d42588ab11592092c061403d856a02fc563803d073a2af201ec12b155a0574115804b158e154c05c811b1b2a17dc2eb853f15722adc6d481e9159200f455740b7956a09d455c80b700d60c0a05bc2bf054602e400882870632190c32285e318de36fc1608aa8811f2aa40b38caa811b11bc55d4089891a12aa03ec0151019015e51a8dcd146a02ec56083b119ae2aea026c0d50261006e00a801a80932a94558401b803a003400d8241197100760108ac680372ab451a8ab500360f7c00680ad003a2ac4024804d00ae0f7c0068472809b094c563404987be003462e401d801a1e1c55c85c507be11ca00dc24b049a2ac43c38ab8802300940a18abd00222aac07780f100360f7c1f883ef07d22b245628abf079213ec2c085c10111006e00d81430119006e00d8ac5001a05ec560401b80360594558401b80362ab406f8ab502862af40668ac90972023c554807d156e007405b80e8803b05a4217801c8037033456480df156a050c55e808f1552036400d823f15720a9c18f8cc118c9006e0a18abd019a2b2425c808f155205a42178011155601f400d804901762b046358abf022e0132066c0df156a023c554816902862af4217807d01b2090411a8c69004a0332074c1eb1469037e05c8049811e2aa40b48143157a10bc03e8025003a12e45648049019b01940338ab3157e10040e94049811e2aa403e816902862af421780d918d100763268571070900460a18abd011e) (ReplayFast.packedGroup 6 0x25bc0ef83410d9a093412d850503a60f3c2b140c78fb207fc37585d1050e291c17d833303c600d403f80c7015a07ec24981df0d9a013c0f2850483f7006c200869e83c71f640ff828705f60ccc52385d103f6006c34f84011a76081c366800303c606dc3fd42078fb21bac2e8826b040d07ee0cf87d903fe0a1c17d83110bd6123424987fb0ffa16340fd85050a1616f4369868b0f6e136c16e87c883f7124c27d82dd0ffa1f240ef86cd0fb207fc37585d10a0a34d434f87fb0afa25bc06581e5806a0f1413541df8ffa1f640ff86eb0ba2152c0f281df0afa123417d896f0ff607ec3e482150a16144428285eb067213040cf803500fe031c1e280ac842b1f243ec85870226130412787bc83f7152c3fe81e503be1f640ff857d12de0bec3fe85d103f6142c28885050bd62d3419c8d3b04c6081e03b81d283f71f640ff857d05f60c4424687fb12de11fc3fe86eb03f6155c1278035033e31ec3db85eb0d122c5c34987ef0b2a12ec3fe83830fe907ee18887d903fe174435686ab0d162fa424b8d4b033e17ac01a833904c602b45a685370a0907963ec84d903f5077e3f887d900361a7c200850b0ffa07fc36686eb0ba207a43fd81df0aae1ab4357868b0d82125c0cf803500fe320c5fe80c7015a0cec4b78a5505fe07943e441df8fb2093c01a819f14fe077a0f5c7f10fb234a429885eb0a16078c14387ef14761b543608591092607ac27281de83d71fc42d581df83be1f220f1c7d91a5214c42f5850b092607fc17d81e30622021c3e441e98fb206dc03f83d30111077e3ec81e306120c140ef87ef0d3e142c00d840103fe1bac2e881e505fe10d412681e914d634ac19d87fd0d9a02b42ca83c703d507ee0b187fa83d70c2418287f704ee1f6437585d1167601dc0e0807f0c161fec0cf841d09b21dca0f4c309060a1fdc3f783bd0bd628ec36986710ff22f743fa41e586120c143fb828f027e0bd427e85ed0bd60ac43fa41e383be1a7c0ff8d0b05f625bc12683410b322f9c2c041df83fe16741438a4717ce342a0ebc30d1255074e0ff8220839f01b420641cd946e249a0e4c9c5140106ae19382fa83532f945f58a3a832f26ac6778b4a8323022c5d540f1861a1f72077c0f101dd063e0ff8d34830f15e42be84d0830310fc210845d0da105ee24083731acd05e62238d5a82e70fec20b41718a6217f20b4c861088e20ea0b3c1b704ca12b42b383d9044905960d581b5004d046e08d847082c7123461340fd88fa30e407e40eb81d6371a0b0c58b0b0a25620afc97d13ed034e59f8c2e800b034c00240df8b1a037a06dc43b01b50266175809882b7163c54b415582b6314a074c0a702a9035606a80e881f30b5c07c41038b4e040a0aec3390929056e5408c2282ab0cbc5c441038b0a040a014c02907320e8c1cd8395151500a60148155075e0e9c549415597760ed4544402980522ef20a7c3470dd9050e2858b26822f045c2f4413188c2369a08dc7090301045e08b8939026224f408d893b1242241c230858f18a1046e4838131127a24842308117023624e2098c13112761d2c3a782ef176902ee16a80ba8263045c49c8921120e11045a2840f171a2452095c2f914862cea06cccff01b2014a08ec5270335045e3ff81171a72241c490874b023a116c230893d069617341c0816d101a014a08ec7ff022e00bc69c817f120e0474490847b0d021b04091812a822f241c08e87ff12420c8419388d7127a165c230811682570bbc49d411f9ae21daa08ec43f1241046e490840f05de046c36c8b731ad224c208dc921087e1b2208bccff00a6142c2048b2c820f041c36e41158b421bcc143833711d5044e69b85aa821b0754316410b8b7a30a42ac400587f60012083ca17093d00a60148bc68203098452640fd81ea109a078c0f1144e145c51640f18a1e144451240ef945628cc2868a3081d30fec66140df890e145c25e40d987f629d468080d300090076288801c81af09240eb40d182ea0d02066c6710cfe055423d40cb833e29fa064c327017702ec59840c38316030a062c00d09a1030e1368356817f106c2c48c8a81770d4c1a88c0d0b9102e61878309113d02de2878be0815f167c2e540998316313a04bc0e302da051a049c985060a249a048c45f0cf9023e6598900811b25f4508408b81fa022c27484e31429022e07e8a1f093a03f463a408789ca2fba03fc1ff0445016629085c880af097c62a40558a3e34a2029c2690acd013e2928cc8807f336401f8d3e809b09fc16981010539012e0d98c2c809311744f04047937e11844f3403d93d227044fa403182ee2eca017c26906a100a61cc83ab1529007626c84810429006e0ff85068023032403d400f82da347c3ad400d8afa15d4162400b836e2a9a002c24d1a91000e02885470802141a000c0011b0a00145ef85fd000600040028bdf180e133c17e4003800200145ef81e103be361424980030a0100161438d8503be07844f5850105fa000e0638d8500d20f14654816d026500060008ab11932002c51a8ab5000634ca000c001001e024c0b8804c800700041168ab904522acc1178ac904562ac413a8bf08003003c0498001000601fc06240038002002c006800f01ae000c55f80050c3d000e00e8aa900160fb41f58002801b006c000808b003a2aa400780af012e002c51a800d01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1134002805b036e08d40d7405b8452003402085a7089a00142d084a7021e0b6c01082ab03de016c17c410f8b42074419b832e800b0b6c2d0802104e20a740de821d05f2043c15589eb03b207742b380050275087614e81bd09220b6c2d081370516087214ec2710a5a075c16d85a10042129c6a8857d015a0cfc179422980820034593853d001608a40cc8b168453010400685a103aa2d04245822884e300842af829d0ac108d627182c683af0cf42978d8a835f13ac164404189d6003402081af070a0cd20d7c4eb001a06bc2468c270082075c18584e31185075e0068cd5091a075a0d7c041061a20dc02081af0522003411a81b7095a0dbc271827114510d2623f899084830e7457741af8082003401085a303aa2c9c6ce8b790f56101405682410b4607546ce848b00420b6c15581ed035e0d7c25243359aea0b262718932858f0c2c18687e4851308d4449830f100108d6185823480870a1c02141af837a06bc013427199fa27620b9cb7902e508a61ba8b208223044419a82c2843b043c16481dd01ca04e2105c449105d0636188834914e2264a09bc021004e0be404cc375094901060068137036e169c22682c706ee0dd4010828900821f641378d0d0ace02646204137801a0b1c1bb837500421244013810f05b6169c2268385094e35ac2ba89eb055609c402e81e10416063409b420b830603cc2b383110b4e2d3c22683d90452087410584e3116e231445886a1116909c60f9813b04e20632017ccff00a6001401742c78b4e00342268021095a12942be857516ca0b6c17c82ab021e07440ec81dd02760b1c0b78567079f105420980ac870b00343b6848b03af0dd4588404b86520e12006c4e3001a075c27483cf060a24a40258d42879f138c4c3433389d21a52194c309060e1f8a18cc17f0e4d041635084330ed203cc0828798856b0c1449b41d783ae03e61908c40819f00141ab4099865203e416b802107f602b404c80cf194507260e489e4855b343c36940c586660cd405640a5856a157a026c4e912e100ee2c2845f16d900360eb8b47001a0b54137872b0df600ec0ea85a300420aac18c80f900ba029419482ad0159003600681d505b601341d183c3018a13a448e43c389d2240a1d1c4e9125d0e8627489a8801b0c14274800d12e10e1640f830f11410cae62280db0d8d00360ea85a303ae008416d82ab06320034195832904de1cac02e805b015a0294156400d83ae00840aa84e900190c6616d81d50b4600846588ceb0586061c20281110a5602b418c805d0e55003602682db03aa0032026c2db03aa168c1558021009900361c28305125e24740068902870b25fc4bc800d13150dee27286cd09ca1dea026c27f009a02941c241d789d2075a0cdcd77080e066a006c41b08c211042d1837b0afa00341648311020a10ca1bdc5850b46276c268837b0a1610c464486e0873f25cc47c4399860a24221cbc32106a50da61c4881e85570a2c5ad40c58b460aac1b4850b062203121c9c32105aa296a0ebc4eb10ce075c025830f1179075e27581d6872329cc40f438d861e22e21c4c309061a238a1c2c9db06ce2c42026c1b900990dae27589fc86d31184220802c86cb24a4186886283af075c433436190ae0c3448e435d857e0b4a1a7c51f1a190d2e28782b0868f14cc29a80ac8497148402c8cbf0af215d412582fc81b30bac06c43458a42157a1a0c3270bf50cbe38085c884c7093c01a425984b2098c05643238b962cf42e4431f85da0c6a0a9c32702a60b840078b3885ef09b417b41cf885a051c1478410802b00540e7431d802a333a064c01501910c6e00a8bb4800b0054002412b802a04aa06cc01501b10c6600a8a6e814b0054052404f802a013a021c01500850c0e00a8b9285f3005467d42f7802a32d217ac0150cb10b4e00a8b52808300540204251802a0942162c0151ac90b0600a857e857f00541914283802a0a0a144c01505110aee00a8b3a857300545a142b7802a34ea15ac01519950ace00a8c04815b00540564027802a009a0acc28105ca0b8a05dc5a1017505362908159079a157a066c45d019a356c3e0865f029a3052066c151019a350205dc015065a02ea158c5d91886155a0acc0150a42157c6988cd302b21404665857500b10a7600a85a11b16332c2e3427783fe2c1c00d427581e61e4a135c0150935097e07f825284af14c46944253802a30ea125c0310a01091e2988d7e848b121c37141bf837e266a083c3730902041a089c4df0b0e143408942438cca13642408d58847b106c3e5423b8a1a155211cc48109b2127a11bca5f150e223211ac7e9061a224a064c327167e0322061c2eb018508c62ba84a8845f222c2238884845b2e7c5d3839f150508a611280a0844f286c50e84e7145907365a481cd121d085e2268215969e2eaa04fc397013d081e5e28bcd07262f620f5cbcb17ae0e745ed41e997e6347a0b0c58902c107961b58ad8831b05bc0c641df85c20d3a0b2c58716c1031e3ec80c702ca124c0ef86cd03c714846b04165818e1f640ff869f1a5614c40f240c78fb207fc37585d103c6006c063896f051e07a41328035078e05920f4c7d903fe078c34f820700361b3400181eb03d21fea063c7d903c61a7c10380c703fe0d0466e82fa840f14d429281e583be1b320f1c0c70fb207fc2be849305f6) (ReplayFast.packedGroup 6 0x7840c38153175628b42708a248367014408381270366061c129412785c2049a083c2df181201441168107089a06ec11381de820f0b7c02887610b6a16c46b482d9170a15e414c8c3d035a03cc00680ef0622093c083829c8273339409c41df85be2eaa0e1cbc5154616cc1d586ff17b106fe1af80b2830f0b8401085a7042d061617081df089a0382028c05105c200842d3821500a205ce2d3844c82a715e40c38185045e0e1c2a2413384ba0764056838709a6035405940ff9546334457840eb853603ac09940ef83e2035c1a84049849201241db83a914ed012654183ab172900f6024803c80a30b84077805102a603fc5a781731346273420d8a69038627fa0b9c0ff089a2d3c2078ba502e62eb428781c31376278c511841b176d03fe2268b4f1466283443d89df136e11842c78ba9166a2ffc5d280ff143e06fc18788cc81ff106c5d0837304810146170844d169e054c02840ef81de0b842da40fb8a1a21ca01ec9cb141e119c01e40499382012401e40ef85c230fc1408c0901fe04940068357064a051c07d405181de0142116c22d088a10ec4e4422d8c122682020c0410459041e08384e709c2284a13ac1211aad041e13a89c91342280c08389fa853b28244ee89b30d4228ba13ac40f0ab61ab4355866117d209d43c08c8702a626d213ac9951ae62742129c877061e2322124cba714fa0ec45c84233950a16aa009c2330026056413a4233853a004e1198013049108ce0ac80130bd1088e0368069044507de46f802b861a206a00bc06d00d2005c11040138056004c184820a802700ac009809d02b20084194858b0b561af435f8307061204d412987dc829f33c42788ce1046607da009c2b716a200ac0108013056e162c0a740138fb2059c015802105720c140098903087a23d2009c58b0b561afc34c848315d2004c5fb42b98056008418286190b1616ac35f869909062bec5fa801399e200dc2c585ab0d7e198435e83090c161b943fa841b06e21d4c00985d4856f0c14015414f8d9a0a7c207814f0c6500ae08a802112ee0adc2c585a90d7a19a436286970d7e198415c88dd11b63084015836f0eda239215cc58b04f216a435f830d0c160ae440c42b78042162c4bb85a90d7e0adc16288e314da236a162c2c515e90ade330836909060b1c15b88e0858f09e418686b714b2182a162c68b052a357215ec30d102d0ae6330841b183e0d2435b42b791b61e0446e429f8612295a13ac29f04e90a7614e86ef11a107162878c590db62cbc0e28554832b065415b405180a22eb2015c41b0b1600aa152c309101104d618483070fb500ae243802b070612fc1528134856f0824317429f86120c1c3eb429d860a0a2e18487ee83a30c3440c41298502074200fc01f02510266247809881d70af40754285967e0b120aec0a702b90a0e59f82d2848b164c122420b8416111c220882a822b04540ac88ac822b05641728021050230243ad87a3033e03cc124804b1aba2fd4348856b0b1216142c5866701da109408a894e84eb201c1878898817302e440e4271913a0c3c40c42538906094a12fc8350ea6210a129c41b1a3a3002128c89b061e205a124c249114a0c3c4114249860e0c243f3423592de2baa117c53b063908a62218998843b0cec19c82b680470b94141802283fb0c9c19741f3915e0c3c41841ef9ab6345c662845280470944011825283db1f3c67887ba81c304ec0708dc683a30b9412f875a839f06e46a741c9864e02ba0d7c22f061e1fcc22387f883530c34422419d9246111c47c413d938e0c3441040e1827a038409d4199873225ea0b0c903060a25e20a2c9bd039104de1c483908253009400c82d3057207f40a280ac808f011c22f870682470c3449b410f923e0c3442c40ed81da043a038c26f03e607c4038824906a103b618480ec821f20a418788aa81db0c1c3f640d18502302407680d1183903b61408c0903320bea067c56106a2033c2b340e3861a298206cc30f1101013618587d68043008407185a70116013406c82e5037d038e010804d01b2001464b81b304ca2f7c17281ec81b3013406c8b590376124409b84a7050a15ec2ba829f01c6067206cc4e309d200841c68862809b036401084e909d6138c0268a15126626b40db8c27089212b423f836f000a259c13c858b135a359c20d89d8809b0084026816701b30084271805b858e2a42026c4e309d20d92021c5c902ee073a020ca7914fa0e945cc40218042002c010804103762a9c0104041808213ac14440418042002c01081c30fb200843b683d71ac5008600284e909d6010c01089d3134a2594020898917ca1afc3308bed060a24ac0d9836b04ea1e02020c0410b3e0bac0644021808200840aa4041808213a427580431442274c4d2832b13f901062d38b4f0081010e274899e808313a406c8005008601044a883a101da0132020c0d90082016c0ac83a2808303642748043021e0564002816104ca16b4363812301b601044bf412392f20c141e1410f800a255409186c701b62572076c1a90a16358206cc4e9009603b417082811812036460e40ed89d208da06cc2e10eb6025c639405b89d213ac5108a3d0087008406c404194e206a2006c12502520d4a002c0410b4200340108005091a060c66a849100860a2c2c080ed066e0b32002c00d1aea08a4020800d0b4e)) (q (ReplayFast.packedGroup 6 0xde08b80d711fa249c223811e805b003c03a80b9191a1b141a5802d01c600dc18688f8806f01d42c28a6c805b161464686bd00ea120c05c86c506961afc3458d5d01c6204440082790baa068c3878ae9006e1a6467882050d8e1a14338866110ba20dc223837101ba00b420f85d3077e053a071c2690d3a142c67f4075801e01d408b830d01c503762c28447083a114c0bc872f03de01142ea80dd01ee0d6c30884850ba5038e03a8c8d0d7e216c0c588348173003c05c4075801e054c64686bf0cc2169c03a830d02de2d540d68d7101c623ca03ac6610b0a064c0d2807508be314441b4153817209a464686bd17d21afc330858503660c340c981a517f6117c28581530b7d06ce64686bd17d21afc33085a716aa06b401d8add06e623ca0d6cd7111e1069603a882e83272124416818b889635c2077cbfb01de35b2070cacf01c106260ff8cf903f6061e13382be830b111c0bc84530292345a0b7c91700ea23e20afc1ff1a5214d411a407586e601d2063c3430612031a0acc4930605054e1888ce882830c2c0a0414d84de1bea0a2c887061e1fd20a0c30d0fd904ee0c98c248273003c1444135861a21f2061c499018504ce26d8ca48263003c548412b8b1e04c2094c06b0255049e070830b061a1f7a058c0b106162012058c0b10fd902ce0598038824307fc51f83808237222c4438b8f1111045621e823c80772fec532803a82230c442858ce88173323435f80b91ae202fa081c7c51a2d03fe22485da81e715d415582f8802b304400a40ef8a16349a076c00f0c1503ae16a832119d9039e0fa81648147028c4bb40e3881e00ea070c889061e1fda026c30d0099035e193824a81ab02cc3fc40bf81c62a6a05cc44b034a02ce187830d111502c61868896815b0c9c2468b3902960d52051c30516a102760588cd0812b05dc056407588920112039c183004101761fd83f90b9900c60188140809714e429b80ac8053167c2988171048e17241ff833108d9008e66a8020801f003c16e800f05ce366c04a400f82b2003a008c997070626ba007c00f0092011a007c159001e35d400781bb0092060c009400f809202cc0258011022a147c2848155001e168c0ea820c80230044051827f016630240d6809d0eb5004605f80a3020602e40dc819f009613b400280b30b4e338c3ad8129004603cc24c807301ce148c0088111079e02b402e8d45169e113406a836f005100461ac81dd1a8a2d3c2268bd5179a0fa41e0865b0bc603fc008807481a307642b040bf8096028c05982e8817302cc60440a38092028a059c04905a2028e0098095029a012e024868d00961394172875b01e602cc18383090fc2028c3ee40b38eb6012405c80f300961a3427282710147110405f80ee805b14a4231802c813b2c2c68f80a7040625ba023c047060e209c18788a8812b0b94007408d99ce0e2c28040478fd60c244544025804a1d643ba403d89b20ac2007c04902b2338c094800f05020d9c06b80a701a201cc2638d44804b26e437389b4801f046c6718129181202740ac82810242012406b80a7012a02a4108804701a201cc00781dd0596142c24c875b01e600941408ce3169e02342bb858306da03ac1b7841701c207ac01e8baa811b2d3c3ad80f30502160426a8419175202344b480ed169e1ccc4be80b30145035e012828101ad011e3ad8437023603cc604819f19c604a404e81590092029c06880730932142c09385770b060db41b7844d0b3603bc21386650cbe1a3c5f480ed0b76051469e8046814716a405186bf0ada1cca093c5b10899039e10080c281670ccc27184e90165038607084270cbe2fa407685bd0b762c4c073845f14762582070c9a301c2267422f89ba8237338c094802502b20a0409080490046034405380d6813f027c584811b17860e6c5df409f840e027c5e0839d1779046e1d38395179103864d1883912ea26ec08d8952801f003c0b780e0824306e46a640ef826a0942075c26b0a3e169206bc14716dd003e14082fd19ea003c09d40d58b521afc34586610946109c0f9403d807a035427289d7192627c206ac03d09ca0512061c3c70a0d02ce5c089ec811b25f4046815f08ba278a045c9690b5501d60458074812f0f1c650408b837e0de203ac08b00ea0ee41d683b31515022e03a808b075e0e9c54f408b951e0ed45e1407580ea022c1d483ab1545022e54e83b117b100be017876680a3301c6a28d0680930b7c60480970091008e03783c70045012616f8c0900a2012463981890186073c6718023009e01ca024c1ad039e0b7c028804903e2022c2268b4f01660614671818b0312008c1a880eb01ad02ce16f81ad011606ec395813881170b640fc80ee809306ec0e78051009204840938189169e338c01180d504da02cc0998c7d0116070a09cc08b03bd049e16f812106a60e5c0704121889a012602881cf19c6008c06a82df03f2012463e804081ab035403940eb868e01ca001c0030a0501d65e28bc1076e2a32028c05105c201d4090809785c209d43ad407585c201443b7805100ea0b84639829705c6025c60e407585c20a6c2bc807501d60624226812681d70b840758352805f357c0174121854204846804127988e04e2083cb8b161e0a9c5b14051820e049c1708051045a11340e7805d0366305c1508ce30242008c1a98357047e) (q (ReplayFast.packedGroup 6 0x1c120d0c1f10ce619ac39d873708ba06846b4815683e3018c0338cdf17ba1dda0f7c7b30f3e017c18f87b505b21d8c3c685910c2e10dc03180670842119c2a086730cc619ac21880f30706308436e815706de1db43d441eb80ce01845728ad483870c140e1407f8f9200ac09b406f80de01fa0f1c32d05aa34520f0c00f1209077e007819c828b003c2d38b55061a082a078c145061603c20eec00f046d00562d086f3066e2c5c5298177002a17220e7c00f01a9072608b80211ab9070e00788f6810f021c5ce40b5800a16aa03ac4e7016a1ad201bc09700ea00da0d2c40f01ed0526276814882f313942aa40d5833a24fa065c005191900a601489250d4a006c49180d502ce247407c802a80531a9400d8923029e035200dc6a50036247c0fc81788037032c48e801b124a00a4015401b8d4a035400d86d70e820bb464883110d6a0c6c49340cb81aa032c0d2401b80362494014802b038624720bcc925005200ac0e4891c8053032c08b86a5193e035200dc5d90052152c065811701aa1d040bc891f0036025c48e401b8196045c24980d5039e34a400d850b07aa155c12781d282f3152c49380cb022e1a9406a8741095e144409480970622247463d8179033e098c2ab40298196045c06a81dd0196045c079868f039e0dcc35287910052247a0eec1631239032e35280d5019624740ee892500160404073891e83bb0354065891d0d4a07661308101036e351a065c0cb1201073e24e854b0d4a05e40fc891e819703cc27380ca8393002c06a40b58902144436986d50dae1a2c34380b4838701a406a40cf84de0bb4067401d84721a2c356868917d2144435a801d0f2e0f446bd85568383144426f8b24837f143c0c241bb83ea1f320dcc16d005506ce1438cb0835f080c59b8602835b0c3401c41a7801e234a0d2c163022d0676491891711f2067440080cd121103be20e80ee834705b408b419b8a1e29120c9c587046612f2079c00f0c9223ca034c1b7095a0f740c9822303460ddc6138575040a01a45b8819a80d3060c039801305b603cc0f08068834709840c941a188761dc20cdc00f0f91064e1ee82248323003c0c88934825333e40ff8ce904ee28fc061857905fe099c20082f517fa04a20c8c30d10e1062e40980f512a506261868852830b11846d2815a82fb0c14007811682f3248c26c891c82e32d3c226819082db0b54190835105b2003c64f80e302da0a1c56980bb08d6001416a8bae82db0b543d8832102da076447382c282db0a1c56980bb05aa003c3d88c4b02da05c40028d1f039a2d7414a8af682e3003c64f82d901c505be00780e282d300845f740e381c62bfa0afcb270025025e24681c103fe1a7c00d809705060aec2ff8d0b031225bc0af8be702b1054e1888c9080af0c9c1378d0d0ace124402b8d3104060a120a8c0131632059201bc09d006d053e176802e825b185c5bb812d00e105260108b82828307fc525413384561d1a01ec50d007900de246818f03fe0704061828305760934685896f006e2f9c2e1412f861a217a077c6bf0d7a19c45f480ee823f30445ff411b800a2fba08ac45f063104462078d9881ef118423c87090f2d038e0978a6281c31ab412a40dd833611b46bb40d989ba032e20d843b15c5031e156815a818b0e0c2308aee813b0a1c19b8cf8803f031400f40878292325202cc5211aaa01642e3817d079d01fe1e3802680d32a0c04e8ade8097100c20285cc805b0c4463d402b801e00ac025802d06f5012e0168013009601543ec404b8056136c016813c805700b4009802b0fb2095c02580cb0279012e0ff807f00f201dc061806905760a0c4b7821d009600ce1e28504805700b4009802b006617ac2c585ab0d8a17643ec87c703fe030c05c80870aae0c441278cf902520bfa05cc7d90a161444694813c806700cc186802d060a201a019c02d05162342015c02d002600cc0f1802d0066004c02a89690b561afc3638685018e17ac01689690b561af45f48305002600ac05c845f17f6044436740c78ce2198401686cb0026031c47088db11be06143f840b9861a207201bc1ff046900ce3ec802d89d2003c0168341006600dc05f8483009a162c13c830d061604543ee4037817e00cc01b80b901b100de01980b90fdd00b6019802d016200dc3c58205090600b406e858b061a1c5c38c816917ee16ac5748acd034e068c35f86c506e2107420f82610d32174c0a78c030d3902e62c58a6c806700cc05c80e1005a1dfc071830d10b620d44078875088e162c2d786bf0d8a19842ec80f7064e07242cf845b0b922c04285817f06fe155a071c02d0efe0c9c62980e30d7e198418680f790da04cc12f40e396f616ba070c075005a038406e858b0b561afc186887d107635cc43040e19abe09a40ff81d30186099c03c835d0a46104c67940dd861a205205cc033022e00dc03ac327024100de01685dd11fa249c2d584470f3900ce016803301622244185830d017e1f8422385af0d7e198433880e1083a05e42288133077a05c43f2403380661f54442888b088e16bc35f8661111205e40a8811a806706bc0168037022e02c42d786bf0d8a198433885d9061e035414480bf0dd21fbc3728d130b161fdc20e817908a20ef40b88a91090229fc35b81a1041e09f42ad80330cb60f8201bc02d006e2b8401680d70281) (ReplayFast.packedGroup 6 0x14e02980570095014e0a280210b3e160c00785a90d8a1a5c144805b01e20914448404b8b4e02bc05d8053064e048403e85791836015422680a900ba012c0a385f5013d01f60ae81fc80c3219c186819c80a702ec029826919fe018419382851b3e018c03e40bb801e02ec0158236817702ec04d80dc815f0c9c083802b03ba167c2e480af080e0984031846c820f35dc196810d181e078a081c2eb020630d459c410385d60bdc61940e981d209bc00781670fb103a62b38b710aea0f5c252401d803a05dc15940a58ac2172405285c68117028404540e58d7a2fa435f8699027a17ac59485e881b70784186884081af03ac0154099881e03ca040c5110b6e136424082a30132064c4d881c114fe046c36281330d2e176431284d716460f8c0608080802b02d400a80128197003c15e88da816b1484681848d094a0f2c2af40a1800a080204cc0050b5e3234114409596ea076c5d8400180020712042c0011a21020e0008d96810300042e740678002316a032c17502ee17b200bc49d002d018e61a8d9e80c314bc12d856080bf0c140fb40558af206ac074859f064e150c2e68211170d00fe1b9827909022e5a01bc00f12360c3442a40278b82140200ec3f90129003643d88770a1e21fa004c0010039001e0508ad68003009c1838001001a1afc00380b50b121c840038037013a000400686bf000e02d42c480cb0f35001e00686bf0002001c004858b0f59001e0038009804e003c01f4007801a1b4c35f863f006e0004013858b0b5601541898a3b08e2142c00384b300be2d5c0c7830703e1001e00686bf00022f9431f803709da002400380850102020c28d86a30c0a18940e582a90856042202fc001001a1afc2c585ab0c7e29542598b5703c90156000800d0d7e162c2d5814d004e00dc1a180550fa6003c12b88a680ab00dc013805f00aa055408c403f860a1cc2006c03f00ce018c3388cdf001a036a01fc027060a068201bc03700020084030803f19e101860be8026806f009c1a18037001e17a201bc001004200dc01fc69b0d82080201bc001004e0d0c0098037007e055c0338065013215a405a86bf0ce2035c030850b09e9036e007873c81af018c03387bf0f4215043c7409980ce019427b40618002009c1a1815e807f019c0328060806f0004013834300260cdc01b815704061afc34c803e80c3121c27b403f8002009c1a18013001e362c28585e900ce019401f403784061afc013800f020600dc00080270686004c1438b67083219c4007806300ce018422d845902b5018600080270686294400940378002009c1a183370025009e000802700c2035c0108099006e28e43b240998002035c01080e50132009c06d802b03e6032c08e87d081af036c00081b90132018401380db0002035c3df81071919035e04c80d701b5039604c80610002017c072802b02861efc0d1815502ad068e030800101ca00ac3b2858b004e138c2d5414381b602640008027028632320a6c4e302ad03960728036823b04740d840378002009c06580050132018406d80370f7d03960cf80db0002009c04c814d036102660e38001004e036c03087bb0056032c3e9805f0175018600781c701ca036c0008d631a1a018404c8021000a008c1a783cb08de0f640ab836303d5026606d8d0d1ac60fec248806900ce019404c80f903460f240d78b7e80c30004033806100e612b41e583d915d907960078742838f000401387ad000216242c5875d0002161c0ab839301b506c652a81568347009c00080db04de0d3c698808a82870084083c4e3069e055a01bc11d028a35f40ab402781b61afc34c8027006e050c35f86710002018c03380f90056041c3d0414380021eec0dc81ec806f003c35f80690ce20d3401b40e58ea20c34388403f890e13e201bc06300ce00fa013c0db004e000401580370e0a003c1868742806f039435f81430a96017c00781a3006e045a0d1c0e50d7e050c1be854b00be00da0a1c69900ce019468484f7169633dc2b781570a16071c338806300ce115c3d340e581ca1afc338806300ce1c8c66f871e81cb0c2c007830f0dd100fe39b8cdf0e79009e35f869901b6050c67880270616003c0d1402781b61afc34581430d3233c4103802702da1d32013c001000a017c0318067007e0b3c13f8cd91a7e06c40cf87b70942055c23f85a30b02009c0f48b2a804f168c07281e5004d081e00081b90e51050e35f820702861afc105816d0f5e05b4338806300ce11543d2420b80be05b405d87d082871a64000806502ca33dc0a18156840f1a640b687b9040e33dc61887be840f000403380650c36032a101c001004208060a285ae83e7357468c8cf083e3003c38e41ef88ba2f742108593070610fc54c400183de00040078a4083df0c3400088948343003c39b40db8de20c3406d415b860a1cf208cc3070e59041e66f877c82070c143a140db801e1cd2006c30d0df100060f78001001e1d5418687128003003c02f82ef02061cf418d86170ef21e24177806100ca1e9c235846101b61b640ad8c870a160c4416c835106a600343af86f90232041c07a800115e5040e17781a102060c3437a410380be0bbc30b81f1063619c433f843700c607cc3c28103163507ce22e84210c2e07c4339866b0cc610dc03180670e1a0c341b781f31892055a0f9c76d0846)))) (q (q (ReplayFast.packedGroup 6 0x1d40158393009201d401580a10d7e014403e8031119e1a645e981bb17c1014603e8075009206e4463404980fa01d40158031093a01fc02883930091014603a803100fa00ac00280a10d8a176403f8051010215541c98c7680a301d4018807d0056028435f868b000a0d0c24e84af0f6e0144024408180fa01d4015840f072622da03fc1b900e901f603a802b00620c2c03e807f001e05b408b850f0a1a0e4c49b407f8616077a03ec30b0b4e073c03a800f0056028436285d9104a05e406086bf06161a64345834302da045c56881c880eb003c3ec4073801e24b4186886880cf0c9c17f405f80421ae202ec8b919aa230202dc00f03a22372028c0a10d8a17640b2823b0276044a024c8c1118e22ec04088ca804f05cc5d54025805203bc0054013836e00ec0078041002601cc00a808906de333404b80bf01fe03c2009c03b00e62a9c01380410026022c36285d9004a003c02480990aa901262d387c301a9004e01d8041001e009c553896900e611242d486bf0d32004c2d3804901aa0a24186810110ea21bc43e81f516bd01260138aa712d201cc22485a90d8a176400983430092081408081f500b6045c18688790e16014442d405b8892065c02d850f024603ea02dc555081e043a024c3430091010e05888911652016a020c03b002a051402080210b5e1b1c34280130686003c0b38d6304de1024021847d02fe02c41aa818d06ad010e00a80b2808300ec2468c270076060c021803b19aa12340a2800f011a0174020850b002a25a466a836f0b5a002c35f86bd0cc22fa402f4041891a060c2b2814b0081017e00a804501e62fec459405d87ae3352024c0b1112202cc207819a808720fc28f80d1191d00ee015801b803600ec02189448077003c61580430037012401582370092006c0a2803b006200ac3c1858504c20bac1a8835700160c4408a403b80560d8200dc02b009223542c5803b125600c4497801b0436002a01dc26f009200c4015892f16a201741a78929189a1af45f4803b005101760248031005624bc0108c8d0d7a2fa4014826f16a200c4497803b8076002a020c1e70081015664686bd17d21b142ec85851a4205245b48631062e0c5404240518b0a323435e8be90a261b1c342844b081e2c74628863308fa145423280bd00cd00de00880c88017003c005830d024e00dc0348910806f002c1868037123201443b0891711e200a40e68bb880a3002c186803712320c3439f8309019e237a01bc49d00a200aa005c1270fee017c005885303b2212c01b81f9109900de3b08037029e3244428831100e9002e00581270056212c02a8163109d0156093800b0056212c0b388510fee017c01880371016162c18286f7040a13b40a4850f00421ae40b485ab02d60c5436285d9010a2da2005c7f700be05b416c884f10a60144018800b006d014605086bd17d21afc34c828700a21fdc425805f006206e401b884f16520e4c4264051824e028435f86990b4e0c34184891111be00c40dc87cd006e045c0fa8be1016e142c67f80d48017049c05086bd17d21afc34c82871652002c426830d1225012e007892e80870a8c015800f026d00f60fc82ed0259005601e8015009600c407640158062003c09b8031002a003c3e3803d008600c400785e902a204f201ec5a7006200f4018800f02c61f62021c0430062003c00587d8808700c400781370062003c30580430097009c05086bf004205146b840438062169c01ec00f00fe02743ec40278062004a008c011006203b42d08011006200ac0078137001e160c02180110b5a1afc330802706de011460f88ff061a20f2013c5a1002200c466a80128023166401e859f0322010c2d0801100aa012c028802701e627fc06c8a0a80a3220c4cb895714f6197c21280f5108d009e2cc859f0322004402a804b007a16842bc802712a6256c02882930f02197c3378c95027e306c4a540518b32167c0c8801100aa012c01385a112a6220c01e85830ae6199c0c58780809712042438a1c804f00f413c80550b32220c2cf8191161a199c0c0899d0dba27ba008c5990b3e064402180110096113402880b513be27cc50683830aea11740f783bd004e2f2a025c0110b3200f42cf81910b420174506896b13be287c02589f280bb01742cc8883007a167c0c880430b42160c2ba85211a5611342808bdf077a339c04f8383010e2dac5e7896100fa27fa04fc95713aa09e40bd4087870607bc61b8b6b13de256c03ec4b706e609e46b3405d807a16642cf81910b4203cc4cb8953133a269c025c27900b900462cc803d0b3e064402185a1009603cc4cb8953133a09e400889a700bb12040c0401181e6265c4ce845d0a9611340088051081e2f2c08f8bc68097166401e86370b32010c2cf8191007a012c0c4805388ba0442025c599025e00f62cc8043001e00a447d805301aa01540b785990b3e0644007890b125a1d5c01e866500ba1e0201ec68f007a125c08b819f0095017600788030cea1a0c043891880af090c60f40558aea309c2cc816e80a7003c2cc80e30b32003c47d890b0b3e06442ba8c27125a014c06c811680a715d4290869e809715d42bc803503fe25bc0fd8258808716645a74031809601a40298031064e2cc4021827a80a7012c1938031064602b2018c04b00a6333405a8579183600c468385370205) (ReplayFast.packedGroup 6 0x400a801d0006185c21b802513fa257c5028425190a197a009c03700060d0c00f801309ce00840d6401f805a0004006801d01b61444011801b02fe185c21b80910015004e000800d003605fc00e8617086e004c4fc803502a61d22009c001001a185c21b81a5005900360008617006e10dc009801f005e00cc00683731402014c0054033805e138401b89cf0042275a006cc1f001a1992017c01d006e281c50c84e70041003632b868f047200342078a00803f001c01b81350005004e0038037000604d4000801d002631f41b781d90c2e006c0928037002e009450389cf09c20e0c58140178002006c0bf80030c2e10dc20780fd002d006e0038677027200bc00d837306de00b433b801d081e00cc0118035003e0d5c1a9824f0622042c082851101b500d652f8002806700dc0018013117d006e33b801a805f19dc007802f017d00c60008007003a00dc30b8437106e20ec41981a5105500be000802d0cee001c00e80370c2e10dc2d88583005e005c4378845018a21f200bc00f081e03c4000801d0006185c21b801715f900be1868002800f001c000402d800600dc1a181ac803f355c00f402786e6015a012c03700060d0c07980f50071008e2c6858f01b5007e00082310b61001e30b826f0f2a001a00ec1f90001000e00081f90002007430b8437001e000c47788f511ee03a447c802511fa0694014400380020864000801d001e000c0748745019e0002001c00100060dbc00e8617086e003c0148013120624ac49481a5125d004e0008d6f0aea1292001c001003a185c21b800f002600a400f800b05b2011422f8be30cbe2df4334840f011e000c499401f8002185c21b800f121a250449b840f002d004e000800f01d2240c4978d0d0052142c009401d8002007416e803c803b000430b8437001e0bbc014801d003e103c01088ef1b3635a447e80f711ed0086000840f0c2e10dc1b98d130cfe038200fc001001e0bbc01488f906e6000400788f91212185c21b8d9b1ad216c44a089330b06031200ec001001e13742738d691265001e00082dd000d005616c8000800f00040fc8020800b35a4000400387061c92000c001001e0012000c01d00460c340138007002a000c0ff801f04c200041108d290a66061c0164027803a00961758036802b003c00e8015005e009200ac00f01aa0c3400a4017983e1954006c38309c20eea001c01d005e003400380170006103c013402d83fe0bec146828f04ee01e40374027887e0612010c2ed00e1006600782b4802710e406340058016004c014801916aa0334002400184c200d40cf81ff020200042a58027005a04a200ec00f0041004600e8011149d007600e85990047003c012401d801e1f64008856718ae0d14193827b166209cc59f801c802300cc19d8023079a02a404d8031002217242e5855d04220f6c1eb8225071e06d4160402380660cec04d80230aba02942e685790421008e019833b014e34c4011806501a5008e0198063004500ce01980ab0a5e0ce45c34033879e003c035806d00ce354c3ec403180620994007826f0fb100c62938560805f0bac017402b862604aa000c00100e50036000800c804f00040c840258002038a011c001008d008600087c8803f000438a40198002242a00bc00110bd0056000887a8027000447d4007800221fa002c0011005000e4238001802601a40038013040a001400a800f00060c34182886b0e0604dc2c28039088e16b436286bd0bb22fa400b802110ca000400f8060802f000c0078016800f0014001830d1062001c009c01b08920064151800504f2162c00a800f06160c142d686bd0c7a0abc00980210162224402a80410511004e00c858b0b5a001418582a30026005402080231542233c17584eb004d008e24686bf0cc2003c005804501de0dbc565802305d6009a00cc019004a028435e8be90d7e1a6400a800f0fb20a1c1c98042804b006400d80a10d7e1984224802506de0114005402599aa004a00dc00f017d00660268004802700140018a5e800b003c0018005002608da00bc0190075004e0028003002603ac00d4013801e000c09b400580d20012003c01301d603b2002c00f000a045c24680bf002e00a42238025188900160028017002a01042768021191a1af45f486c50bb21afc34c8005001e1f641a185850512143c0a4802b1a422da4060816b07ca00c45488aa7037a00cc104821309e61224041809516f201ec0038ada806713b4010800f11021c6c02a403189da008464686c50bb22da40a480c10d2e037c0ca8164800b003c3ec8005072603e43e681170262039c1444017802a003c05880150006012c009800f002d00ae276850f00bd007e07c803a803305b409b400582da1f62001c02b000a028435f80030032051407c801e8033000c148802b01421afc00280190146007e6b8860c803300ac24e85a705ae0e4c0b8401781d617aa001c02b0142003c00180050092002c00a82870bd603942d181d503660c4437e86a4800700ac001803104ca003c0248017003207fc57c8a4703a6292c03b801f009e00ca00cc1d70b42016200bc0170061000e0158d23001e0124015819d01421b142ec86bf0d16001401881ff050e2be45238301013a030c0a08be700320564001847f0942067c10f824f104a02e42f5404981ae00c603a802b01f2)) (q (ReplayFast.packedGroup 4 0x293c5734007801603cc0028051001e10dc003805d034a0152005c01300220c1400c8051086e003c49788d90b2a23f4486837307062bbc006800a8033004c008800500310046026800500a210dc00780110026007401d801f04f212040258373172d008620d8051086e003c240837300ae307c0208a7b0cbd004621b8035004200cc008804b004e00c202fcd05183d01760e1804a806f00dc207804e80b700a42078932801b1174233800c8007000c0b040598006066202ac003073d000616e800080a7000c3ec40518b6a0002027c00313010136001805a8097000c06540498006207a023c00313110116001897e8087000c4724041800623a201ec00311c500ee00188ec8073000c4c340378006263201ac003128d00ce00189448063000c4a4402f8b620002016c0031145009600189428043000c4a6401f8006262a00ec003131d006e1788000802f000c306401591de260c09540139b360002006c00f0006024a003c96d000700041768003000e03cc1868030800f0004003800f0026076407840078002001c00981d9093a003400e80030c2e10dc016840f034a005c0df830b06de0172003c0010026076400381388027001c001801303520004009800d003605fc00380030c2e10dc20d801508c211ec33f8661183e1b7c1b98866802b) (q (ReplayFast.packedGroup 3 0x14421b800f06e6017c182805a8023014421b8013002200dc01c837300bd004623081a5070600440234013809e01140108024801b001c002800b00a2008c21b800d009a004c00a804f008a00fc0124015802a0dcc53386610dbe012200ac46100be2bbc204830b0706293c016401380a210dc0078029008600f4230838300230dcc577400d800e00140058023001e00341b983050052004418487f48023014421b800f08c2017c5778409060e0e0c527888e801b003c6158007000a002c0288023086e003c18280291252240c1c18461162a32246924007801603cc003800d054a012a006c04b001e0c4c00b80150812) (ReplayFast.packedGroup 2 0x1b0002000c00281b7001e014a002c003094e15d40174003801e00140058007001a004402680db00b2000c182830709c20dcc0d3873900110046005800d000e0014011800f00220a7c0088051086e118400981a507062bbc69283730cda259436c8b148027014421b8013142a258c207802a8027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19813 : (runProg 6 (evenMask 217) (s19813,get4 s19813 0) p19813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s19813 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4949 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1064 93),(R Z5842 u112 112),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u71 Z2019 71),Z3422⟩,⟨⟨(R u7 Z308 7),Z5193,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6845 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u57 Z2509 57),Z3760⟩,⟨⟨(R u76 Z480 76),(R (R Z5383 u107 107) u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7154,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4096 u78 78) u112 112)⟩,⟨⟨Z774,(R Z5633 u112 112),Z774,Z774⟩,⟨(R u36 Z1770 36),Z7698,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4986 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5861,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u57 Z2095 57),Z3498⟩,⟨⟨(R u71 Z327 71),Z5241,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6878,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R Z2582 u54 54) u58 58),Z3809⟩,⟨⟨(R u76 Z583 76),(R Z5399 u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1580 93),(R Z7285 u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2853,(R Z4219 u107 107)⟩,⟨⟨Z871,(R (R Z5770 u106 106) u112 112),Z871,Z871⟩,⟨(R u36 Z1826 36),(R Z7754 u28 28),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u121 Z3057 121),(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5024 u78 78) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R Z6729 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2248,Z3606⟩,⟨⟨(R u7 Z344 7),Z5303,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,Z6896,Z1387,Z1387⟩,Z2639,Z3860⟩,⟨⟨(R Z620 u29 29),Z5416,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1604,(R Z7432 u116 116),Z1604,Z1604⟩,Z2873,(R Z4288 u112 112)⟩,⟨⟨Z909,(R (R Z5793 u107 107) u109 109),Z909,Z909⟩,⟨(R Z1894 u38 38),Z7808,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3254,Z4695⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5041 u78 78) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1219 84),Z6772,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2407,Z3708⟩,⟨⟨(R u65 Z415 65),(R Z5345 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1432 76),Z7009,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u36 Z2672 36),Z3963⟩,⟨⟨(R u7 Z716 7),(R Z5492 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z7559 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4342 u112 112)⟩,⟨⟨(R u84 Z1002 84),(R Z5815 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1981 7),Z3352,(R (R Z4930 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4956 u78 78) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 Z1078 30),(R Z5847 u112 112),(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2030,Z3428⟩,⟨⟨(R u7 Z314 7),(R Z5200 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z6856,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2525 57),Z3775⟩,⟨⟨(R Z515 u12 12),(R Z5387 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z7195,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R Z2771 u125 125),(R Z4103 u78 78)⟩,⟨⟨(R u76 Z790 76),Z5640,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7725 u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u57 Z3021 57),(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨Z35,(R Z4990 u78 78),Z35,Z35⟩,⟨(R u7 Z1132 7),Z5867,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2194,Z3505⟩,⟨⟨(R u71 Z331 71),Z5245,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),Z6884,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2610 u116 116) u122 122),Z3825⟩,⟨⟨(R u76 Z588 76),Z5403,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1584,(R Z7355 u28 28),Z1584,Z1584⟩,Z2857,Z4239⟩,⟨⟨(R Z888 u20 20),(R Z5778 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1830 36),(R Z7763 u28 28),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z3092 u58 58) u64 64),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5029 u78 78) u109 109) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),Z6743,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u36 Z2256 36),Z3620⟩,⟨⟨(R u71 Z364 71),Z5308,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,Z6900,Z1391,Z1391⟩,Z2657,Z3866⟩,⟨⟨Z653,Z5440,Z653,Z653⟩,⟨Z1637,Z7454,Z1637,Z1637⟩,Z2877,Z4295⟩,⟨⟨(R Z938 u20 20),(R (R Z5798 u107 107) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1923 u109 109),(R Z7825 u116 116),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R (R Z3259 u125 125) u128 128),Z4703⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5045 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,(R Z6791 u116 116),Z1223,Z1223⟩,Z2427,Z3716⟩,⟨⟨(R u65 Z424 65),Z5349,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1436 76),Z7018,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u36 Z2680 36),(R Z4059 u78 78)⟩,⟨⟨(R u7 Z723 7),Z5502,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z7613,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2939 57),Z4351⟩,⟨⟨(R u84 Z1010 84),(R (R Z5820 u109 109) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1990 7),Z3372,(R Z4934 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4963 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z5852 u112 112),Z1088,Z1088⟩,(R u36 Z2048 36),Z3445⟩,⟨⟨(R u71 Z318 71),Z5204,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1288,Z6863,Z1288,Z1288⟩,(R u121 Z2542 121),Z3782⟩,⟨⟨(R u76 Z525 76),(R Z5391 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1553,(R (R Z7255 u28 28) u116 116),Z1553,Z1553⟩,Z2830,(R Z4111 u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R Z7743 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3031 57),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5015 u78 78) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z5871,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2210,Z3521⟩,⟨⟨(R u7 Z335 7),(R Z5272 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),Z6888,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2619,Z3829⟩,⟨⟨(R u76 Z592 76),Z5408,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1589,Z7378,Z1589,Z1589⟩,Z2862,Z4255⟩,⟨⟨Z895,(R Z5782 u106 106),Z895,Z895⟩,⟨(R u36 Z1834 36),(R (R Z7768 u28 28) u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5033 u78 78) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1198,Z6749,Z1198,Z1198⟩,(R (R Z2316 u46 46) u61 61),Z3649⟩,⟨⟨(R u71 Z368 71),Z5314,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1422 84),(R Z6944 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2661 u116 116),Z3881⟩,⟨⟨(R u30 Z658 30),(R Z5467 u106 106),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7469,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2888,Z4303⟩,⟨⟨(R u84 Z948 84),(R Z5803 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z7830 u116 116),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z3319,Z4719⟩⟩,⟨⟨⟨Z268,(R Z5049 u78 78),Z268,Z268⟩,⟨(R u84 Z1227 84),(R Z6816 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2451 u109 109) u112 112),Z3735⟩,⟨⟨(R u65 Z431 65),(R (R Z5374 u106 106) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7032 u116 116),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R Z2740 u54 54) u61 61),(R Z4071 u78 78)⟩,⟨⟨(R u71 Z740 71),(R Z5611 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,(R Z7628 u116 116),Z1720,Z1720⟩,(R u57 Z2946 57),Z4450⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5827 u109 109),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u7 Z1996 7),Z3384,(R Z4939 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4982 u78 78) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5856,Z1105,Z1105⟩,Z2083,Z3470⟩,⟨⟨(R u71 Z322 71),Z5209,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6867 u116 116),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u121 Z2550 121),Z3803⟩,⟨⟨(R u76 Z579 76),(R Z5395 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1574 u29 29),(R Z7270 u116 116),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2847,(R Z4119 u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R Z5760 u106 106) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),(R Z7749 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z3045 121),(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5019 u78 78) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z6715,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2243,Z3547⟩,⟨⟨(R u7 Z340 7),Z5298,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z6892,Z1375,Z1375⟩,Z2632,Z3840⟩,⟨⟨(R u76 Z596 76),Z5412,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1594 93),(R Z7409 u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2866,(R Z4277 u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z5787 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1838 36),(R Z7780 u116 116),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3231,Z4679⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5037 u78 78) u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1209 84),Z6760,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2321 u61 61),Z3661⟩,⟨⟨Z387,Z5326,Z387,Z387⟩,⟨Z1427,Z6978,Z1427,Z1427⟩,Z2667,Z3885⟩,⟨⟨Z705,(R Z5480 u107 107),Z705,Z705⟩,⟨Z1659,Z7508,Z1659,Z1659⟩,(R (R Z2902 u54 54) u64 64),(R Z4330 u106 106)⟩,⟨⟨(R u84 Z997 84),(R Z5808 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1963 102),(R Z7844 u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3335,(R Z4924 u78 78)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5053 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u57 Z1239 57),(R Z6841 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2475 u46 46) u64 64),Z3756⟩,⟨⟨(R Z461 u12 12),(R Z5379 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u93 Z1490 93),Z7145,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2745 u61 61),(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R u71 Z748 71),(R Z5619 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7639,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u121 Z2957 121),(R (R Z4559 u106 106) u109 109)⟩,⟨⟨Z1046,(R Z5838 u112 112),Z1046,Z1046⟩,(R u71 Z2012 71),Z3390,(R (R Z4945 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4950 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1072,(R Z5843 u112 112),Z1072,Z1072⟩,(R u71 Z2021 71),Z3424⟩,⟨⟨(R u7 Z309 7),Z5195,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),(R (R Z6846 u28 28) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2512 57),Z3761⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5384 u107 107),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7156 u116 116),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2767 u118 118) u125 125),(R Z4097 u78 78)⟩,⟨⟨(R Z779 u12 12),(R Z5636 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1773 36),Z7713,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z3018,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4987 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5862,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2157 u46 46) u58 58),Z3500⟩,⟨⟨(R u71 Z328 71),Z5242,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z6879 u116 116),Z1341,Z1341⟩,(R (R Z2586 u54 54) u58 58),Z3821⟩,⟨⟨(R u76 Z584 76),(R Z5400 u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1581 93),(R Z7288 u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2854,(R Z4223 u109 109)⟩,⟨⟨Z873,(R (R Z5772 u106 106) u112 112),Z873,Z873⟩,⟨(R u36 Z1827 36),(R (R Z7757 u28 28) u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z3059 121),(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5025 u78 78) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z6738 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u36 Z2250 36),Z3609⟩,⟨⟨(R u71 Z361 71),Z5304,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z6897,Z1388,Z1388⟩,Z2652,Z3861⟩,⟨⟨(R Z625 u29 29),(R Z5436 u112 112),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1606,Z7437,Z1606,Z1606⟩,Z2874,Z4291⟩,⟨⟨Z915,(R (R Z5794 u107 107) u109 109),Z915,Z915⟩,⟨Z1897,(R Z7810 u116 116),Z1897,Z1897⟩,Z3255,Z4698⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5042 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1220 84),(R Z6783 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2409,Z3710⟩,⟨⟨(R u65 Z418 65),Z5346,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1433,(R Z7014 u116 116),Z1433,Z1433⟩,(R u36 Z2674 36),(R Z4055 u78 78)⟩,⟨⟨(R u7 Z719 7),Z5494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z7594 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2928 u118 118) u128 128),(R Z4343 u112 112)⟩,⟨⟨(R u84 Z1004 84),(R Z5816 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1984 7),Z3353,(R Z4931 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4958 u78 78) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R Z5848 u112 112),Z1079,Z1079⟩,(R u36 Z2035 36),Z3430⟩,⟨⟨(R u7 Z315 7),(R Z5201 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),Z6858,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2535 121),Z3776⟩,⟨⟨(R Z518 u12 12),(R Z5388 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7200 u116 116),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2825,(R Z4105 u78 78)⟩,⟨⟨(R u76 Z801 76),Z5642,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1814 u100 100),(R Z7738 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3022 57),(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5012 u78 78) u106 106) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z5868,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2196,Z3506⟩,⟨⟨(R u71 Z332 71),Z5246,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z6885,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2611 u118 118) u122 122),Z3826⟩,⟨⟨(R u76 Z589 76),Z5405,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1585,(R Z7356 u28 28),Z1585,Z1585⟩,Z2858,Z4244⟩,⟨⟨(R u84 Z891 84),(R Z5779 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1831 36),(R (R Z7764 u28 28) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5030 u78 78) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z6744,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u36 Z2259 36),Z3644⟩,⟨⟨(R u71 Z365 71),Z5309,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,Z6925,Z1392,Z1392⟩,Z2658,Z3868⟩,⟨⟨Z654,Z5441,Z654,Z654⟩,⟨Z1638,(R Z7459 u116 116),Z1638,Z1638⟩,Z2878,Z4298⟩,⟨⟨(R Z940 u20 20),(R (R Z5799 u107 107) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1951 102),Z7827,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R Z3260 u125 125) u128 128),Z4706⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5046 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1224,Z6811,Z1224,Z1224⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),Z3719⟩,⟨⟨(R u65 Z427 65),Z5350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7020 u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u36 Z2683 36),(R Z4060 u78 78)⟩,⟨⟨(R u7 Z725 7),Z5506,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z7614,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2940 57),Z4362⟩,⟨⟨(R u84 Z1013 84),(R (R Z5821 u109 109) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u7 Z1992 7),Z3373,(R Z4935 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4964 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1090 30),Z5853,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u102 Z2059 102),Z3446⟩,⟨⟨(R u71 Z319 71),Z5205,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1294 30),Z6864,(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u121 Z2544 121),Z3784⟩,⟨⟨(R Z545 u107 107),(R Z5392 u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1560,Z7265,Z1560,Z1560⟩,Z2833,(R Z4115 u78 78)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),(R Z7744 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z3032 57),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5016 u78 78) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z5872,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2212,Z3528⟩,⟨⟨(R u7 Z336 7),(R Z5276 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,Z6889,Z1370,Z1370⟩,Z2620,Z3830⟩,⟨⟨(R u76 Z593 76),Z5409,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1590 93),Z7379,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2863,Z4262⟩,⟨⟨(R u84 Z901 84),(R Z5783 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1835 36),Z7772,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R (R Z3120 u122 122) u128 128),(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5034 u78 78) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1203 u20 20),Z6756,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2318 u46 46) u61 61),Z3651⟩,⟨⟨(R u71 Z369 71),(R Z5318 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u76 Z1423 76),Z6955,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R Z2662 u116 116),Z3882⟩,⟨⟨Z663,(R Z5471 u106 106),Z663,Z663⟩,⟨(R (R Z1655 u94 94) u128 128),Z7470,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2897,Z4304⟩,⟨⟨(R u84 Z950 84),(R Z5804 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1957 102),(R Z7835 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3321,Z4727⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5050 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1228,Z6822,Z1228,Z1228⟩,(R (R Z2452 u107 107) u112 112),Z3737⟩,⟨⟨Z440,(R (R Z5375 u106 106) u112 112),Z440,Z440⟩,⟨(R u93 Z1484 93),Z7115,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4086 u78 78) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5614 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1726 36),(R Z7630 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4451⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5835 u109 109),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u7 Z1997 7),Z3385,(R (R Z4942 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4983 u78 78) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5857,Z1114,Z1114⟩,(R u57 Z2086 57),Z3471⟩,⟨⟨(R u71 Z324 71),(R Z5237 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6869,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u121 Z2551 121),Z3805⟩,⟨⟨(R u76 Z580 76),(R Z5396 u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1577 u29 29),Z7273,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2848,Z4189⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1823 36),(R Z7750 u28 28),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u121 Z3046 121),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5020 u78 78) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),Z6716,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u36 Z2244 36),Z3550⟩,⟨⟨(R u7 Z341 7),Z5299,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1377,Z6893,Z1377,Z1377⟩,Z2634,Z3854⟩,⟨⟨(R u76 Z597 76),Z5413,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1595 93),Z7416,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2868,(R Z4279 u107 107)⟩,⟨⟨(R u84 Z905 84),(R Z5788 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1839 36),Z7798,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R (R Z3232 u61 61) u64 64),Z4683⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5038 u78 78) u112 112),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1212,(R Z6762 u116 116),Z1212,Z1212⟩,Z2401,Z3665⟩,⟨⟨(R u1 Z389 1),(R Z5342 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6980 u116 116),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2668,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5486 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z7518,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2904 u54 54) u64 64),(R Z4334 u107 107)⟩,⟨⟨(R u84 Z998 84),(R Z5810 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z7849 u116 116),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z3337,(R (R Z4927 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5054 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1250 57),(R Z6842 u28 28),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2477 u46 46) u64 64),Z3757⟩,⟨⟨(R Z462 u12 12),(R Z5380 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7148,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2757,(R (R Z4093 u78 78) u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z5622 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z7650 u28 28) u116 116),Z1765,Z1765⟩,(R u121 Z2961 121),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R Z1049 u29 29),(R Z5839 u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u71 Z2013 71),Z3412,(R Z4946 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4951 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5844 u112 112),Z1076,Z1076⟩,(R u71 Z2022 71),Z3425⟩,⟨⟨(R u7 Z310 7),(R Z5198 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1271 121),Z6852,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2516 57),Z3762⟩,⟨⟨Z493,(R Z5385 u107 107),Z493,Z493⟩,⟨(R u62 (R u30 Z1513 30) 62),Z7163,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2769 u118 118) u125 125),(R Z4099 u78 78)⟩,⟨⟨(R Z780 u12 12),(R Z5637 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,Z7714,Z1791,Z1791⟩,(R u57 Z3019 57),(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4988 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5864,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2159 u46 46) u58 58),Z3501⟩,⟨⟨(R u71 Z329 71),Z5243,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R Z6881 u116 116),Z1355,Z1355⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3823⟩,⟨⟨(R u76 Z585 76),(R Z5401 u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1582 93),Z7300,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2855,Z4232⟩,⟨⟨Z882,(R Z5776 u106 106),Z882,Z882⟩,⟨(R u36 Z1828 36),(R Z7759 u28 28),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z3069 u107 107),(R Z4635 u109 109)⟩⟩,⟨⟨⟨Z88,(R (R Z5026 u78 78) u107 107),Z88,Z88⟩,⟨(R u71 Z1169 71),Z6740,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u36 Z2253 36),Z3611⟩,⟨⟨(R u71 Z362 71),Z5306,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,Z6898,Z1389,Z1389⟩,Z2655,Z3862⟩,⟨⟨(R u93 Z637 93),Z5437,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1614,(R Z7442 u116 116),Z1614,Z1614⟩,Z2875,Z4292⟩,⟨⟨Z917,(R (R Z5796 u107 107) u112 112),Z917,Z917⟩,⟨(R u102 Z1900 102),(R Z7813 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3257,Z4699⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5043 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1221 84),Z6786,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2411,Z3712⟩,⟨⟨(R u65 Z421 65),Z5347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7016,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2677,(R Z4057 u78 78)⟩,⟨⟨(R u7 Z720 7),Z5496,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R Z7595 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2929 u116 116) u128 128),Z4347⟩,⟨⟨(R u84 Z1007 84),(R (R Z5817 u109 109) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1986 7),Z3355,(R Z4932 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4959 u78 78) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R Z5850 u112 112),Z1082,Z1082⟩,(R u36 Z2036 36),Z3441⟩,⟨⟨(R u7 Z316 7),Z5202,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6859,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u121 Z2538 121),Z3778⟩,⟨⟨Z519,(R Z5389 u107 107),Z519,Z519⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7252 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2826,(R Z4107 u78 78)⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z5644,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z7739 u28 28) u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z3029 57),(R (R Z4595 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5013 u78 78) u106 106) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),Z5869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2198,Z3517⟩,⟨⟨(R u71 Z333 71),(R (R Z5268 u106 106) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),Z6886,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3827⟩,⟨⟨(R u76 Z590 76),Z5406,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1586,(R Z7357 u28 28),Z1586,Z1586⟩,Z2859,Z4251⟩,⟨⟨(R u84 Z892 84),(R Z5780 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1832 36),(R Z7765 u28 28),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5031 u78 78) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z6746 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R (R Z2289 u100 100) u106 106) u107 107) u112 112),Z3645⟩,⟨⟨(R u71 Z366 71),Z5310,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z6935,Z1393,Z1393⟩,Z2659,Z3875⟩,⟨⟨(R u30 Z655 30),Z5442,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1649,Z7461,Z1649,Z1649⟩,Z2884,Z4299⟩,⟨⟨(R Z942 u20 20),(R (R Z5800 u107 107) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z7828 u116 116),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R (R Z3261 u125 125) u128 128),Z4707⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5047 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1225 84),Z6813,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z3722⟩,⟨⟨(R u65 Z428 65),Z5351,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1438 84),(R Z7025 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2719,(R Z4062 u78 78)⟩,⟨⟨(R u71 Z733 71),(R (R Z5608 u106 106) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,(R Z7616 u116 116),Z1706,Z1706⟩,(R u57 Z2941 57),(R Z4434 u107 107)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5823 u109 109),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u7 Z1993 7),Z3375,(R Z4936 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4965 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1099 u54 54),Z5854,(R Z1099 u54 54),(R Z1099 u54 54)⟩,(R u102 Z2072 102),Z3449⟩,⟨⟨(R u71 Z320 71),Z5206,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1305 30),Z6865,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u121 Z2547 121),Z3787⟩,⟨⟨(R u76 Z577 76),(R Z5393 u109 109),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1571,Z7267,Z1571,Z1571⟩,Z2834,(R Z4116 u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5757 u106 106) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1820 36),(R (R Z7746 u28 28) u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u57 Z3033 57),(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5017 u78 78) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),Z6713,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2213,Z3545⟩,⟨⟨(R u7 Z338 7),(R Z5280 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z6890,Z1372,Z1372⟩,Z2623,Z3833⟩,⟨⟨(R u76 Z594 76),Z5410,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1591 93),(R Z7381 u116 116),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2864,Z4263⟩,⟨⟨(R u84 Z902 84),(R Z5785 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1836 36),Z7777,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z4671 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5035 u78 78) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1205 u20 20),Z6757,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2319 u46 46) u61 61),Z3653⟩,⟨⟨(R u71 Z370 71),Z5321,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1425 84),Z6965,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2663 u116 116),Z3883⟩,⟨⟨(R u30 Z664 30),(R Z5475 u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7472 u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2899 u54 54) u64 64),Z4307⟩,⟨⟨(R u84 Z952 84),(R Z5805 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z7838 u116 116),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z3323,(R Z4921 u78 78)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5051 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1232,Z6832,Z1232,Z1232⟩,(R (R Z2453 u107 107) u109 109),Z3738⟩,⟨⟨Z459,(R Z5376 u106 106),Z459,Z459⟩,⟨(R u93 Z1485 93),(R Z7130 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4087 u78 78) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z5615 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1744 102),(R Z7632 u116 116),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z2955 121),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z1023,(R Z5836 u109 109),Z1023,Z1023⟩,(R u71 Z2007 71),Z3386,(R (R Z4943 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4984 u78 78) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),Z5858,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u57 Z2089 57),Z3472⟩,⟨⟨(R u71 Z325 71),(R Z5238 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1338 u122 122),Z6874,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2560,Z3806⟩,⟨⟨(R u76 Z581 76),(R Z5397 u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1578,Z7274,Z1578,Z1578⟩,Z2850,Z4191⟩,⟨⟨(R u65 Z856 65),(R (R Z5766 u106 106) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1824 36),(R Z7751 u28 28),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u121 Z3048 121),(R (R Z4622 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5021 u78 78) u107 107) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z6724,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2245,Z3572⟩,⟨⟨(R u7 Z342 7),Z5300,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z6894,Z1379,Z1379⟩,Z2635,Z3858⟩,⟨⟨(R u76 Z598 76),Z5414,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1597,(R Z7421 u116 116),Z1597,Z1597⟩,Z2869,(R Z4283 u109 109)⟩,⟨⟨(R u84 Z906 84),(R (R Z5790 u107 107) u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z7799,Z1871,Z1871⟩,(R (R Z3233 u61 61) u64 64),Z4684⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5039 u78 78) u112 112),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1213 84),Z6764,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2402,Z3670⟩,⟨⟨(R u1 Z392 1),(R Z5343 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1429 84),Z6988,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u36 Z2669 36),(R Z3947 u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z5488 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z7529 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2914,(R Z4335 u107 107)⟩,⟨⟨(R u84 Z999 84),(R Z5811 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u110 (R u102 Z1968 102) 110),Z3341,(R (R Z4928 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5055 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1251 57),(R Z6843 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2480 u46 46) u64 64),Z3758⟩,⟨⟨Z465,(R Z5381 u106 106),Z465,Z465⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7150 u116 116),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2758,(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R u71 Z751 71),(R Z5630 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1767 36),Z7668,(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R u121 Z2962 121),(R Z4567 u106 106)⟩,⟨⟨(R u93 Z1051 93),(R Z5840 u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u71 Z2016 71),Z3415,(R Z4947 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4953 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R Z5846 u112 112),Z1077,Z1077⟩,(R u71 Z2023 71),Z3427⟩,⟨⟨(R u7 Z312 7),(R Z5199 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6854 u116 116),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u57 Z2518 57),Z3763⟩,⟨⟨(R Z514 u12 12),(R Z5386 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7165 u116 116),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2770 u118 118) u125 125),(R Z4102 u78 78)⟩,⟨⟨(R Z783 u12 12),Z5638,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1803,(R Z7716 u116 116),Z1803,Z1803⟩,(R u57 Z3020 57),(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4989 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z5866,Z1129,Z1129⟩,(R (R Z2162 u46 46) u58 58),Z3503⟩,⟨⟨(R u71 Z330 71),Z5244,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z6883 u116 116),Z1358,Z1358⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3824⟩,⟨⟨(R u76 Z587 76),(R Z5402 u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1583 93),(R Z7305 u116 116),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2856,Z4235⟩,⟨⟨Z884,(R Z5777 u106 106),Z884,Z884⟩,⟨(R u36 Z1829 36),(R (R Z7761 u28 28) u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z3071,(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5027 u78 78) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),Z6741,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2254,Z3613⟩,⟨⟨(R u71 Z363 71),Z5307,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R Z6899 u116 116),Z1390,Z1390⟩,Z2656,Z3863⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5438,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u30 Z1620 30),(R Z7446 u28 28),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2876,Z4294⟩,⟨⟨Z928,(R (R Z5797 u107 107) u112 112),Z928,Z928⟩,⟨(R u102 Z1903 102),Z7823,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R Z3258 u125 125) u128 128),Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5044 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z6788,Z1222,Z1222⟩,Z2413,Z3713⟩,⟨⟨(R u65 Z422 65),Z5348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1435 84),Z7017,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u36 Z2678 36),(R Z4058 u78 78)⟩,⟨⟨(R u7 Z722 7),Z5500,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z7608,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4350⟩,⟨⟨(R u84 Z1008 84),(R (R Z5818 u109 109) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1987 7),Z3357,(R Z4933 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4962 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1087 30),(R Z5851 u112 112),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u36 Z2047 36),Z3443⟩,⟨⟨(R u7 Z317 7),Z5203,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6861 u116 116),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u121 Z2541 121),Z3780⟩,⟨⟨(R u76 Z522 76),(R (R Z5390 u109 109) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7254 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2827,(R Z4109 u78 78)⟩,⟨⟨Z811,Z5646,Z811,Z811⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7741 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z3030 57),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5014 u78 78) u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),Z5870,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2207,Z3519⟩,⟨⟨Z334,(R Z5271 u106 106),Z334,Z334⟩,⟨(R Z1365 u28 28),Z6887,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2613,Z3828⟩,⟨⟨(R u76 Z591 76),Z5407,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1588,Z7370,Z1588,Z1588⟩,Z2860,Z4254⟩,⟨⟨(R u84 Z894 84),(R Z5781 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1833 36),(R (R Z7766 u28 28) u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5032 u78 78) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,Z6748,Z1182,Z1182⟩,Z2310,Z3647⟩,⟨⟨(R u71 Z367 71),Z5311,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1421,Z6939,Z1421,Z1421⟩,(R Z2660 u116 116),Z3880⟩,⟨⟨Z657,(R (R Z5464 u106 106) u107 107),Z657,Z657⟩,⟨(R Z1653 u94 94),(R Z7466 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2885,Z4300⟩,⟨⟨Z943,(R (R Z5801 u107 107) u112 112),Z943,Z943⟩,⟨(R u102 Z1954 102),Z7829,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3317,Z4711⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5048 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1226 84),Z6814,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),Z3733⟩,⟨⟨(R u65 Z430 65),(R (R Z5373 u106 106) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R Z7029 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2735,(R Z4070 u78 78)⟩,⟨⟨(R u71 Z739 71),(R (R Z5610 u106 106) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z7624,Z1712,Z1712⟩,(R u57 Z2945 57),Z4448⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5826 u109 109),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u7 Z1995 7),Z3382,(R Z4937 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4981 u78 78) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z5855,Z1103,Z1103⟩,(R (R Z2081 u100 100) u112 112),Z3458⟩,⟨⟨(R u71 Z321 71),Z5207,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1322,Z6866,Z1322,Z1322⟩,(R u121 Z2548 121),Z3789⟩,⟨⟨(R u76 Z578 76),(R Z5394 u109 109),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1572,Z7268,Z1572,Z1572⟩,Z2836,(R Z4117 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5759 u106 106) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1821 36),(R Z7748 u28 28),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u57 Z3034 57),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5018 u78 78) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),Z6714,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2242,Z3546⟩,⟨⟨(R u7 Z339 7),(R Z5293 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z6891 u28 28),Z1373,Z1373⟩,Z2626,Z3835⟩,⟨⟨(R u76 Z595 76),Z5411,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1592 93),Z7404,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2865,(R Z4275 u106 106)⟩,⟨⟨(R u84 Z903 84),(R Z5786 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1837 36),Z7778,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z3211,Z4675⟩⟩,⟨⟨⟨Z141,(R (R Z5036 u78 78) u112 112),Z141,Z141⟩,⟨(R Z1207 u20 20),Z6759,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2320 u46 46) u61 61),Z3656⟩,⟨⟨Z386,Z5323,Z386,Z386⟩,⟨(R u76 Z1426 76),(R Z6969 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2664 u116 116),Z3884⟩,⟨⟨(R Z674 u46 46),(R Z5479 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7481 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R Z2900 u54 54) u64 64),Z4308⟩,⟨⟨Z969,(R Z5806 u107 107),Z969,Z969⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7843,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,Z3326,(R Z4922 u78 78)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5052 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1235,(R Z6840 u28 28),Z1235,Z1235⟩,Z2463,Z3739⟩,⟨⟨Z460,(R Z5377 u106 106),Z460,Z460⟩,⟨(R u93 Z1487 93),(R (R Z7135 u28 28) u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4089 u78 78) u109 109)⟩,⟨⟨(R u71 Z746 71),(R (R Z5618 u107 107) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1757 102),Z7636,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z2956 121),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R Z1044 u29 29),(R Z5837 u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u71 Z2010 71),Z3388,(R (R Z4944 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4985 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5860,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u57 Z2093 57),Z3491⟩,⟨⟨(R u71 Z326 71),(R Z5240 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6876 u116 116),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2581 u54 54) u58 58),Z3808⟩,⟨⟨(R u76 Z582 76),(R Z5398 u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1579 u29 29),(R Z7276 u116 116),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2852,(R Z4215 u106 106)⟩,⟨⟨Z864,(R (R Z5768 u106 106) u112 112),Z864,Z864⟩,⟨(R u36 Z1825 36),(R (R Z7752 u28 28) u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z3055 121),(R (R Z4623 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5022 u78 78) u107 107) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),Z6726,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u36 Z2247 36),Z3574⟩,⟨⟨(R u7 Z343 7),Z5302,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,Z6895,Z1384,Z1384⟩,Z2637,Z3859⟩,⟨⟨Z599,Z5415,Z599,Z599⟩,⟨Z1598,Z7427,Z1598,Z1598⟩,Z2872,(R Z4284 u109 109)⟩,⟨⟨Z908,(R (R Z5791 u107 107) u109 109),Z908,Z908⟩,⟨(R Z1893 u38 38),(R Z7801 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3234 u61 61) u64 64),Z4691⟩⟩,⟨⟨⟨Z194,(R (R Z5040 u78 78) u112 112),Z194,Z194⟩,⟨(R u84 Z1215 84),(R Z6769 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2404,Z3707⟩,⟨⟨(R u1 Z398 1),(R Z5344 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1431 84),(R (R Z6999 u28 28) u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2671,Z3955⟩,⟨⟨(R u7 Z713 7),(R Z5491 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z7547,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4339 u109 109)⟩,⟨⟨(R u84 Z1001 84),(R Z5814 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1977,Z3351,(R (R Z4929 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5056 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1265 121),(R Z6844 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2507,Z3759⟩,⟨⟨(R u76 Z469 76),(R (R Z5382 u107 107) u109 109),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7153,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2761,(R (R Z4095 u78 78) u112 112)⟩,⟨⟨Z758,(R Z5632 u112 112),Z758,Z758⟩,⟨(R u36 Z1768 36),(R Z7676 u116 116),(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u121 Z2963 121),(R Z4570 u106 106)⟩,⟨⟨(R u93 Z1058 93),(R Z5841 u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u71 Z2018 71),Z3417,(R Z4948 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19813 ok19813)
