import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s27622 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85768618442780) (lf 90117) (lf 90117)) (node (lf 8633913990596238000266) (lf 1130494775062216712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107619411) (lf 675616915825278988) (lf 6107619411) (lf 6107619411)) (lf 3522869)) (node (node (lf 1400971) (lf 94566456541228) (lf 1400971) (lf 1400971)) (node (lf 103915996881045) (lf 1130514567211335702) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101304989) (lf 828743699055116308) (lf 15101304989) (lf 15101304989)) (lf 3408231)) (node (node (lf 1220629) (lf 1053942376416755766) (lf 1220629) (lf 1220629)) (node (lf 11732696719070832476190) (lf 1130517868027969592) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69826438324303) (lf 855774093315014692) (lf 69826438324303) (lf 69826438324303)) (lf 94566456066059)) (node (node (lf 14832345229) (lf 112158642585676) (lf 14832345229) (lf 14832345229)) (node (lf 1053955576194228362) (lf 7453160220494521352200) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8523735103) (lf 999906875724726340) (lf 8523735103) (lf 8523735103)) (lf 1008923973335646294))) (node (node (node (lf 1335431) (lf 85769960865820) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 1130534357481406472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269653364932) (lf 7010528436916257636364) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227973)) (node (node (lf 7527046286980775231620) (lf 918833288083767348) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841239) (lf 137999044771866) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034212566) (lf 7674755343157132083220) (lf 15034212566) (lf 15034212566)) (lf 3539315)) (node (node (lf 1237015) (lf 1053944574500356154) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 134703328460868) (lf 14161584323) (lf 14161584323)) (node (lf 679987) (lf 828753594659766310) (lf 679987) (lf 679987)) (lf 98965375615028)) (node (node (lf 11476967587) (lf 116556689244244) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 7674611221371986198536) (lf 112713566560397) (lf 112713566560397)) (lf 3178761) (lf 123154362843232))) (node (node (node (lf 4630618117) (lf 7896044227642150830124) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 1130534357749841932) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951382) (lf 7674728317161321299980) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490125)) (node (node (lf 1695883) (lf 1008905281033994292) (lf 1695883) (lf 1695883)) (node (lf 1405189058262908980) (lf 1130504672680280102) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15772442819) (lf 882787995034877974) (lf 15772442819) (lf 15772442819)) (lf 810733703893778460)) (node (node (lf 5973155861) (lf 963886874261880904) (lf 5973155861) (lf 5973155861)) (node (lf 116561454579844) (lf 138002668650576) (lf 116561454579844) (lf 116561454579844)) (node (lf 1728691) (lf 93464394334250) (lf 1728691) (lf 1728691)) (lf 102263641817146)) (node (node (lf 1368103) (lf 123153758814298) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 882780299661443080) (lf 6376005711) (lf 6376005711)) (lf 3227927) (lf 9329115238))) (node (node (node (lf 581639) (lf 963864884297777196) (lf 581639) (lf 581639)) (node (lf 12282405043) (lf 1130514567077117972) (lf 12282405043) (lf 12282405043)) (node (lf 6510288981) (lf 675621313871790100) (lf 6510288981) (lf 6510288981)) (lf 3359067)) (node (node (lf 14026940553) (lf 918834387998048310) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150619963546) (lf 1130517867088445482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407411962059) (lf 765696602269892634) (lf 131407411962059) (lf 131407411962059)) (lf 954857684640038923)) (node (node (lf 102264984453258) (lf 8053882952) (lf 102264984453258) (lf 102264984453258)) (node (lf 48933166948361) (lf 630578720528236552) (lf 48933166948361) (lf 48933166948361)) (node (lf 8120901689) (lf 7674728341350577111096) (lf 8120901689) (lf 8120901689)) (lf 9329164360)) (node (node (lf 1515657) (lf 8053899364) (lf 1515657) (lf 1515657)) (node (lf 53331750395977) (lf 666609713886167052) (lf 53331750395977) (lf 53331750395977)) (lf 3244331) (lf 774704904660156444)))) (node (node (node (node (lf 286731) (lf 954848889621086236) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 1130504670667014152) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 693631311650439180) (lf 14430134467) (lf 14430134467)) (lf 3227961)) (node (node (lf 80999653353768227677749252) (lf 8264961099116549947444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424645268) (lf 1130525562327777302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008927826794610844) (lf 7231952420594004721684) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3457387)) (node (node (lf 46732801187861) (lf 102260621770810) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 1130534360702631992) (lf 12819292335) (lf 12819292335)) (node (lf 16040943823) (lf 828752497295687716) (lf 16040943823) (lf 16040943823)) (lf 918833285130780683)) (node (node (lf 6375596059) (lf 963886876543598676) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 8781325793804024987656) (lf 44535388921925) (lf 44535388921925)) (node (lf 1040505) (lf 999910174259609674) (lf 1040505) (lf 1040505)) (lf 117656804851798))) (node (node (node (lf 1597579) (lf 810742495758942252) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 1130488178260787212) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653250196) (lf 7674611223571009454092) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260743)) (node (node (lf 253963) (lf 8634031088580233429044) (lf 253963) (lf 253963)) (node (lf 135801968320663) (lf 1130496975964553252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 6272631657866327261206) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 100065692762246) (lf 1008908579568877626) (lf 100065692762246) (lf 100065692762246)) (node (lf 1017928978064244931) (lf 138002265882694) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2007267) (lf 7453313359374526644262) (lf 2007267) (lf 2007267)) (lf 837769595577647158)) (node (node (lf 12013887651) (lf 117656200626262) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301325) (lf 74771488702472) (lf 121510062301325) (lf 121510062301325)) (lf 3326217) (lf 123153356161035))) (node (node (node (lf 11074084997) (lf 837764096744439852) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 1103473178103300116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348821) (lf 7674755338759085572108) (lf 53332287348821) (lf 53332287348821)) (lf 3244369)) (node (node (lf 927837190414745734) (lf 98964503052340) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1531963) (lf 1130514568285077542) (lf 1531963) (lf 1531963)) (node (lf 195719848542244) (lf 936831191234428950) (lf 195719848542244) (lf 195719848542244)) (lf 954848892238331932)) (node (node (lf 50031738724379) (lf 116556688949320) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217785703672605851654) (lf 138003608223832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523817079) (lf 999892582073565226) (lf 8523817079) (lf 8523817079)) (lf 1053944576715079738)) (node (node (lf 12282290339) (lf 8053899354) (lf 12282290339) (lf 12282290339)) (node (lf 7449731147) (lf 999873890375745544) (lf 7449731147) (lf 7449731147)) (lf 3375389) (lf 128652189565034))) (node (node (node (lf 1122313) (lf 963864886311043116) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 1130525562193559572) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769417) (lf 7231817312605183361044) (lf 66526963769417) (lf 66526963769417)) (lf 3490139)) (node (node (lf 1812127763) (lf 963870383869182006) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 134702522892336) (lf 12685107373) (lf 12685107373)) (node (lf 9224444023324234498218) (lf 7231952423892539605018) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 94567060422700)) (node (node (lf 156132597514252) (lf 128650914381896) (lf 156132597514252) (lf 156132597514252)) (node (lf 1663051) (lf 7231790284410349322248) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 999900278654812216) (lf 2056429) (lf 2056429)) (lf 112159246712908)) (node (node (lf 32438613270563) (lf 128651317035110) (lf 32438613270563) (lf 32438613270563)) (node (lf 12396644407632502292496) (lf 666609715362562060) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3506477) (lf 810733699665920028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891365916700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510409228) (lf 134699301781512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972254741) (lf 6272631652368769122316) (lf 48933972254741) (lf 48933972254741)) (lf 3473723)) (node (node (lf 95118293082253) (lf 837768495193604148) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772698647) (lf 1130496975293464602) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701911) (lf 882786895523250196) (lf 69825498701911) (lf 69825498701911)) (lf 3285391)) (node (node (lf 117108525670533) (lf 918836586618650682) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564857) (lf 1130517868430622782) (lf 1564857) (lf 1564857)) (node (lf 1958097) (lf 7674728330355460833316) (lf 1958097) (lf 1958097)) (lf 98962086723595)) (node (node (lf 1286289) (lf 1008922872817385556) (lf 1286289) (lf 1286289)) (node (lf 1495239061920104516) (lf 738665111585325064) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3187075) (lf 6845841419))) (node (node (node (lf 7158066364012550996100) (lf 810742498980167724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 137998104920076) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 936825693676109836) (lf 48934106488855) (lf 48934106488855)) (lf 3490121)) (node (node (lf 385055) (lf 8265105214304626065460) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 1130507971080994852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321437) (lf 747680007421476886) (lf 15101321437) (lf 15101321437)) (lf 3219847)) (node (node (lf 1543675913) (lf 102262635282490) (lf 1543675913) (lf 1543675913)) (node (lf 55531042054213) (lf 134705073340486) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023651) (lf 7674728331454972461094) (lf 2023651) (lf 2023651)) (lf 1053942375476805643)) (node (node (lf 55528894341157) (lf 117655798054998) (lf 55528894341157) (lf 55528894341157)) (node (lf 8117504253868195217548) (lf 828737102924939272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3293453) (lf 128649974808587))) (node (node (node (lf 13221601413) (lf 94564845682732) (lf 13221601413) (lf 13221601413)) (node (lf 1369121227842879504) (lf 134700106907668) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348809) (lf 999876089399148556) (lf 53332287348809) (lf 53332287348809)) (lf 3391829)) (node (node (lf 5435957261) (lf 8264979114614571089974) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629402) (lf 1130525563401519142) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219142) (lf 999881586957287446) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85770967695388)) (node (node (lf 85231410240267290920763402) (lf 117655797940296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535120453701) (lf 5460866824533992112136) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 936856480001851440) (lf 8523800679) (lf 8523800679)) (lf 102263910547514)) (node (node (lf 11208532105) (lf 8456699994) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 8781587002582412951560) (lf 14027448523) (lf 14027448523)) (lf 3178789) (lf 8456699915))) (node (node (node (lf 79174032212100) (lf 94566053789740) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638464533) (lf 1130494776001740822) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909905947) (lf 6789140490831622602772) (lf 52232909905947) (lf 52232909905947)) (lf 3514795)) (node (node (lf 10403094675) (lf 100064014581814) (lf 10403094675) (lf 10403094675)) (node (lf 1548445) (lf 138002265882672) (lf 1548445) (lf 1548445)) (node (lf 15906726093) (lf 8781559990880253329434) (lf 15906726093) (lf 15906726093)) (lf 94567328956460)) (node (node (lf 10537361549) (lf 954875279242330188) (lf 10537361549) (lf 10537361549)) (node (lf 99739700883462732043010058) (lf 8191020976244990836744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007261) (lf 8781587028970692018232) (lf 2007261) (lf 2007261)) (lf 112159515197516)) (node (node (lf 90068884478223274941366282) (lf 1130480481410842632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 8191020978444014092300) (lf 15101206735) (lf 15101206735)) (lf 3244337) (lf 810733702887145500)))) (node (node (node (node (lf 1335429) (lf 1008892086491807772) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1130517864806744072) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522401300) (lf 6789149493632830849036) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309887)) (node (node (lf 6346382602072256233604) (lf 98962757976116) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 1130511268944838682) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 8781532965983954173972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391859)) (node (node (lf 954848892909928580) (lf 963872582892437562) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 134703328313412) (lf 4765294659) (lf 4765294659)) (node (lf 974931) (lf 936838888352776228) (lf 974931) (lf 974931)) (lf 98965375451188)) (node (node (lf 1335331) (lf 116556286443604) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 7674593206973476683784) (lf 114912724082885) (lf 114912724082885)) (lf 3252619) (lf 9329164378))) (node (node (node (lf 2483101701) (lf 819749698234925100) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 137998105100300) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631447) (lf 828739303156154380) (lf 122609976631447) (lf 122609976631447)) (lf 3293515)) (node (node (lf 1187975) (lf 1053941275965472820) (lf 1187975) (lf 1187975)) (node (lf 3825655861) (lf 1130534359360454692) (lf 3825655861) (lf 3825655861)) (node (lf 1859683) (lf 82469278056470) (lf 1859683) (lf 1859683)) (lf 3408255)) (node (node (lf 5972877321) (lf 954875276826345544) (lf 5972877321) (lf 5972877321)) (node (lf 117111747289221) (lf 138002265997386) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056403) (lf 936839987864404006) (lf 2056403) (lf 2056403)) (lf 100064618856502)) (node (node (lf 12148121765) (lf 1053959968602800214) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898083468) (lf 855758701897170952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3260687) (lf 9060728932))) (node (node (node (lf 1105927) (lf 918828890037256236) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 1130507970007253012) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 7010438369321756573716) (lf 5973401673) (lf 5973401673)) (lf 3539285)) (node (node (lf 9731940489) (lf 837769594705231926) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 1130507971483648042) (lf 105015911276699) (lf 105015911276699)) (node (lf 61030076604459) (lf 7453223280784909303834) (lf 61030076604459) (lf 61030076604459)) (lf 837764092583575559)) (node (node (lf 102814874558611) (lf 8456454216) (lf 102814874558611) (lf 102814874558611)) (node (lf 44535120453641) (lf 7231754255613330292744) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 114355115524144) (lf 7986798647) (lf 7986798647)) (lf 123154631229512)) (node (node (lf 1368201) (lf 123153758863456) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 5682263784414951669772) (lf 16040714443) (lf 16040714443)) (lf 3309863) (lf 7527046286976412385308))) (node (node (node (lf 352267) (lf 94566053871660) (lf 352267) (lf 352267)) (node (lf 1387137825643986964) (lf 1130507970141470742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 765693303735009300) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457381)) (node (node (lf 14161207443) (lf 100064014663734) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 138004682096688) (lf 1564735) (lf 1564735)) (node (lf 15906480301) (lf 8191102056431446442020) (lf 15906480301) (lf 15906480301)) (lf 94566053412875)) (node (node (lf 10537312397) (lf 1008918474770874444) (lf 10537312397) (lf 10537312397)) (node (lf 113813212455107) (lf 675614714117668872) (lf 113813212455107) (lf 113813212455107)) (node (lf 1810621) (lf 936856480001867844) (lf 1810621) (lf 1810621)) (lf 116554944118795)) (node (node (lf 129205167038635) (lf 1130485978969063432) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008921229322190992) (lf 6789077436038792790028) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3391797) (lf 819740902544556060))))) (node (node (node (node (node (lf 155653) (lf 85769960620060) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 1130496974085505032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430150867) (lf 6051225687487578062860) (lf 14430150867) (lf 14430150867)) (lf 3359031)) (node (node (lf 1663115) (lf 1053936878858616876) (lf 1663115) (lf 1663115)) (node (lf 9002857885867424759972) (lf 1130517865746268182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804045) (lf 855765297221992468) (lf 14832804045) (lf 14832804045)) (lf 3359083)) (node (node (lf 3557007381) (lf 1053942376819408950) (lf 3557007381) (lf 3557007381)) (node (lf 11732696719070564040734) (lf 134702523154488) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 13503516619794991923246) (lf 909817289648767012) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567329153068)) (node (node (lf 8117414155484147122316) (lf 1053954471044661324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053954476615417994) (lf 7674521149379438624776) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523604031) (lf 114355115524166) (lf 8523604031) (lf 8523604031)) (lf 117656804704342))) (node (node (node (lf 1597575) (lf 1053928082765594652) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 1103463281961631756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269653364884) (lf 7231889365801174908940) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162439)) (node (node (lf 139275) (lf 918833288486420532) (lf 139275) (lf 139275)) (node (lf 105015642742935) (lf 1130525562596212762) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034212558) (lf 936830092259754004) (lf 15034212558) (lf 15034212558)) (lf 3252619)) (node (node (lf 5838921751) (lf 102262635184186) (lf 5838921751) (lf 5838921751)) (node (lf 15235326147) (lf 138001863344196) (lf 15235326147) (lf 15235326147)) (node (lf 1666396739890462770) (lf 7010591501604692099110) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965107228724)) (node (node (lf 12013838499) (lf 117654455795798) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 765686709349597192) (lf 121510062301381) (lf 121510062301381)) (lf 3211529) (lf 1053965465221333003))) (node (node (node (lf 2483200005) (lf 837764094731173932) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 1130485979774369812) (lf 12819226791) (lf 12819226791)) (node (lf 135254360342678) (lf 882782498684698636) (lf 135254360342678) (lf 135254360342678)) (lf 3539277)) (node (node (lf 1433735) (lf 98964100382772) (lf 1433735) (lf 1433735)) (node (lf 12416639157) (lf 1130507971215212582) (lf 12416639157) (lf 12416639157)) (node (lf 15772442787) (lf 7453367393773962166294) (lf 15772442787) (lf 15772442787)) (lf 810733704162213916)) (node (node (lf 5973155849) (lf 1008922871206674504) (lf 5973155849) (lf 5973155849)) (node (lf 116561924366468) (lf 1130525566220091472) (lf 116561924366468) (lf 116561924366468)) (node (lf 9224480056518695862450) (lf 7453313361573549899818) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102263910252602)) (node (node (lf 10846928735012479320070) (lf 8053882970) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 8191237149027105013768) (lf 7449747535) (lf 7449747535)) (lf 3326231) (lf 9060728934))) (node (node (node (lf 1122439) (lf 8265105209906579554348) (lf 1122439) (lf 1122439)) (node (lf 12550840499) (lf 1130517865612050452) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865737) (lf 6272586620770541846548) (lf 66526426865737) (lf 66526426865737)) (lf 3391835)) (node (node (lf 1712273) (lf 954863184614424630) (lf 1712273) (lf 1712273)) (node (lf 9224218816401005428890) (lf 138000118513706) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407411962027) (lf 7010528444612839030810) (lf 131407411962027) (lf 131407411962027)) (lf 954857688331354156)) (node (node (lf 1286173) (lf 8456536136) (lf 1286173) (lf 1286173)) (node (lf 48933703852041) (lf 5534689829625983565832) (lf 48933703852041) (lf 48933703852041)) (node (lf 1693419988264353848) (lf 882806687940509752) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 1008918476045942860)) (node (node (lf 101166211170440) (lf 128650914381924) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388905489) (lf 6789068428839538032652) (lf 44535388905489) (lf 44535388905489)) (lf 3309867) (lf 774704905868115996)))) (node (node (node (node (lf 548875) (lf 954848889755303964) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 1130507969201946632) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 6789095450437302304780) (lf 14430134419) (lf 14430134419)) (lf 3359035)) (node (node (lf 81000833945388945089052676) (lf 819754096281436212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 1130534358420930582) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 7674674278363839266836) (lf 1826911) (lf 1826911)) (lf 3506539)) (node (node (lf 99516339626131) (lf 102261427077178) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015844192430) (lf 1130511271360757822) (lf 105015844192430) (lf 105015844192430)) (node (lf 16040943791) (lf 8781478931584518651940) (lf 16040943791) (lf 16040943791)) (lf 954862086109429812)) (node (node (lf 4228112407) (lf 963886876946251860) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 693629115311538184) (lf 44535388921869) (lf 44535388921869)) (node (lf 1040481) (lf 999913472794493008) (lf 1040481) (lf 1040481)) (lf 123151745499147))) (node (node (node (lf 1335443) (lf 7822230229749414133804) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 1130493675819008012) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 8781415867995595816972) (lf 1761367) (lf 1761367)) (lf 3293511)) (node (node (lf 385035) (lf 954862085102796852) (lf 385035) (lf 385035)) (node (lf 7010591510958326464662) (lf 137999715532836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018385) (lf 738672808166719510) (lf 53332690018385) (lf 53332690018385)) (lf 3473785)) (node (node (lf 117657878806662) (lf 102262635266106) (lf 117657878806662) (lf 117657878806662)) (node (lf 1613893) (lf 134704133701702) (lf 1613893) (lf 1613893)) (node (lf 2007251) (lf 7674674288259443916838) (lf 2007251) (lf 2007251)) (lf 100064886997046)) (node (node (lf 15235113123) (lf 1008923970986836054) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 936823494652854280) (lf 121509793800333) (lf 121509793800333)) (lf 3178765) (lf 123154631426144))) (node (node (node (lf 13221568645) (lf 837764097147093036) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227842879504) (lf 1130494775867523092) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106603593) (lf 8191264172823892541452) (lf 48934106603593) (lf 48934106603593)) (lf 3293521)) (node (node (lf 1187857) (lf 1053941276905127988) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 1130517866820010022) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 82469278236694) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85770967646236)) (node (node (lf 50029859659795) (lf 117653784674376) (lf 50029859659795) (lf 50029859659795)) (node (lf 98531217821732469624815622) (lf 134706147213400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121147495) (lf 936849882931986480) (lf 8121147495) (lf 8121147495)) (lf 102262634921995)) (node (node (lf 12282355879) (lf 8456552538) (lf 12282355879) (lf 12282355879)) (node (lf 6375989319) (lf 7674755336560062316552) (lf 6375989319) (lf 6375989319)) (lf 3440925) (lf 128651921178730))) (node (node (node (lf 4899020805) (lf 963864886713696300) (lf 4899020805) (lf 4899020805)) (node (lf 12282388643) (lf 1130534358286712852) (lf 12282388643) (lf 12282388643)) (node (lf 6510288969) (lf 693635712381304852) (lf 6510288969) (lf 6510288969)) (lf 3539291)) (node (node (lf 3422773267) (lf 963870384271835190) (lf 3422773267) (lf 3422773267)) (node (lf 12685107357) (lf 138001057775664) (lf 12685107357) (lf 12685107357)) (node (lf 9224444023324234301610) (lf 7453313352777456877594) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 94567328858156)) (node (node (lf 1279038238836817932) (lf 128651317035080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 58829979623499) (lf 666607516339306504) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056413) (lf 7674755362948341383224) (lf 2056413) (lf 2056413)) (lf 112158239719435)) (node (node (lf 58827831877675) (lf 8456700006) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 7453151215494289850380) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3522861) (lf 810733701544968220)))) (node (node (node (node (lf 1106053) (lf 963856090218020892) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 137997836664840) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522516036) (lf 7010501415318493364236) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3506491)) (node (node (lf 112711552868493) (lf 918833285130944564) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 137999044444186) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 7453367392674450538516) (lf 69825364451415) (lf 69825364451415)) (lf 3309935)) (node (node (lf 117110136348821) (lf 918836587021303866) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548473) (lf 138001460691006) (lf 1548473) (lf 1548473)) (node (lf 1941713) (lf 882795692824231972) (lf 1941713) (lf 1941713)) (lf 98965375369268)) (node (node (lf 1843357) (lf 1008922873220038740) (lf 1843357) (lf 1843357)) (node (lf 1495239061920104460) (lf 6789149491433807593480) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3195139) (lf 128649974726667))) (node (node (node (lf 1089541) (lf 810742499382820908) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 1103483073171226636) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 7231952416195958210572) (lf 52232641372183) (lf 52232641372183)) (lf 3162443)) (node (node (lf 647199) (lf 963869284357554228) (lf 647199) (lf 647199)) (node (lf 9076653869361651826838) (lf 1130514568150859812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321425) (lf 765694403246637078) (lf 15101321425) (lf 15101321425)) (lf 3416479)) (node (node (lf 3825393685) (lf 1053944575440011322) (lf 3825393685) (lf 3825393685)) (node (lf 55531042086981) (lf 138003608223814) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023635) (lf 882796792335859750) (lf 2023635) (lf 2023635)) (lf 100064618807350)) (node (node (lf 10773132750418740527108) (lf 117656200708182) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8707800064226900869260) (lf 7674674271766769500168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3162383) (lf 9060679780))) (node (node (node (lf 11074183301) (lf 94566053642284) (lf 11074183301) (lf 11074183301)) (node (lf 167129056133136) (lf 137998641790996) (lf 167129056133136) (lf 167129056133136)) (node (lf 66526963769431) (lf 5682272796012252938260) (lf 66526963769431) (lf 66526963769431)) (lf 3424597)) (node (node (lf 3288473609) (lf 837769593094619190) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814563866) (lf 1130534359494672422) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400242012121219110) (lf 1071939182068957206) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85771236130844)) (node (node (lf 85232590831888008332066826) (lf 117656200593480) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964805) (lf 6051162634893771505672) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800663) (lf 107758045659184) (lf 8523800663) (lf 8523800663)) (lf 112159514787912)) (node (node (lf 1368229) (lf 123153356193888) (lf 1368229) (lf 1368229)) (node (lf 14966989007) (lf 999873890375893000) (lf 14966989007) (lf 14966989007)) (lf 3162407) (lf 9329164408))) (node (node (node (lf 1138699) (lf 94566456442924) (lf 1138699) (lf 1138699)) (node (lf 1387139475112869924) (lf 1130496975025029142) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232909840411) (lf 6272640663966070390804) (lf 52232909840411) (lf 52232909840411)) (lf 3375461)) (node (node (lf 14161191059) (lf 1008906380142968886) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 138002668585008) (lf 12685058221) (lf 12685058221)) (node (lf 15906726061) (lf 999883785980543002) (lf 15906726061) (lf 15906726061)) (lf 1053936877918584843)) (node (node (lf 12684861595) (lf 963882476483821644) (lf 12684861595) (lf 12684861595)) (node (lf 99740291179273090748661770) (lf 8781316786604770230280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007229) (lf 999900278654959672) (lf 2007229) (lf 2007229)) (lf 1008922873824018516)) (node (node (lf 90068884532267570048622602) (lf 1103463281693196296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101206733) (lf 8781316788803793485836) (lf 15101206733) (lf 15101206733)) (lf 3309873) (lf 810733703289798684)))) (node (node (node (node (lf 1597573) (lf 1008892086894460956) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 134699301928968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510330785941) (lf 7453232280287582666764) (lf 121510330785941) (lf 121510330785941)) (lf 3350935)) (node (node (lf 7526974222789667537028) (lf 98964100153396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 137999044624410) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658223678075989245982) (lf 936830091722801172) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424627)) (node (node (lf 954862087519248530) (lf 963872583295090746) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5033730115) (lf 138001863196740) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 999889283538681892) (lf 974899) (lf 974899)) (lf 1053941275965161483)) (node (node (lf 2617548835) (lf 116556689096788) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 747672310840082440) (lf 121510062301387) (lf 121510062301387)) (lf 3318163) (lf 123154362826848))) (node (node (node (lf 4630585349) (lf 819749698637578284) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 1130514566540247052) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068439) (lf 7453340366678639755276) (lf 135804653068439) (lf 135804653068439)) (lf 3342667)) (node (node (lf 1433745) (lf 98964100300852) (lf 1433745) (lf 1433745)) (node (lf 66524279136309) (lf 1130496976098770982) (lf 66524279136309) (lf 66524279136309)) (node (lf 6913040483) (lf 828744799506333718) (lf 6913040483) (lf 6913040483)) (lf 9060286475)) (node (node (lf 5973155863) (lf 1008918473160097864) (lf 5973155863) (lf 5973155863)) (node (lf 116561924366530) (lf 1130525565817438282) (lf 116561924366530) (lf 116561924366530)) (node (lf 2056371) (lf 999890383050309670) (lf 2056371) (lf 2056371)) (lf 100064887291958)) (node (node (lf 11611185285) (lf 117656200872022) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 882780298453483528) (lf 1695823) (lf 1695823)) (lf 3293455) (lf 8456536075))) (node (node (node (lf 73735) (lf 918828890439909420) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 1103489670777962516) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 7231799298206673846292) (lf 8120901719) (lf 8120901719)) (lf 3359063)) (node (node (lf 1187981) (lf 100063611781174) (lf 1187981) (lf 1187981)) (node (lf 105015911211163) (lf 1130511270018580522) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630363545429098570) (lf 6272640667264605274138) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 837764098019508268)) (node (node (lf 85772310036618) (lf 123152013983816) (lf 85772310036618) (lf 85772310036618)) (node (lf 48933166964745) (lf 630578719320277000) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986667575) (lf 122052099637296) (lf 7986667575) (lf 7986667575)) (lf 6711476235)) (node (node (lf 12416491657) (lf 1053965466160939104) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 6051198665889813790732) (lf 16040845519) (lf 16040845519)) (lf 3326247) (lf 7822194192156302082076))) (node (node (node (lf 614411) (lf 94566456524844) (lf 614411) (lf 614411)) (node (lf 1387139475112755220) (lf 1130511268676403222) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1558295504352788506) (lf 7010528441314304147476) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506533)) (node (node (lf 12013756563) (lf 1053942375477198902) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 1130507972423172152) (lf 69823216705591) (lf 69823216705591)) (node (lf 1957999) (lf 6789167521225479897124) (lf 1957999) (lf 1957999)) (lf 94567329103916)) (node (node (lf 12684861589) (lf 1008918475173527628) (lf 12684861589) (lf 12684861589)) (node (lf 129206375243971) (lf 6789077433839769534472) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126034063100707004) (lf 107758045675588) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 1053958868151468043)) (node (node (lf 6862972516324592599178) (lf 1130488177992351752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 7231799293808627335180) (lf 1728595) (lf 1728595)) (lf 3424565) (lf 837755300651417628))))) (node (node (node (node (node (lf 286725) (lf 85770363273244) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 134699301601288) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 6125012663782550487052) (lf 14295916739) (lf 14295916739)) (lf 3408183)) (node (node (lf 1155085) (lf 1053936879261270060) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 134700241453078) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803997) (lf 882786895388868628) (lf 14832803997) (lf 14832803997)) (lf 3391851)) (node (node (lf 5704491029) (lf 100064014827574) (lf 5704491029) (lf 5704491029)) (node (lf 12819325111) (lf 138001058037816) (lf 12819325111) (lf 12819325111)) (node (lf 13503584176538449985582) (lf 7453313358275015016484) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 819754097556504628)) (node (node (lf 2080595991) (lf 112158642733132) (lf 2080595991) (lf 2080595991)) (node (lf 1053955576127045770) (lf 675614716802023432) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826438225983) (lf 999913472794427462) (lf 69826438225983) (lf 69826438225983)) (lf 117654589980683))) (node (node (node (lf 1204363) (lf 1053928083168247836) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 1130484879725854732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098995421161226388) (lf 765688907164893196) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211591)) (node (node (lf 253969) (lf 954862083760619572) (lf 253969) (lf 253969)) (node (lf 135802505322663) (lf 1130534358689366042) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269340878) (lf 999880487445659668) (lf 123160269340878) (lf 123160269340878)) (lf 3375481)) (node (node (lf 84023517546408279781031942) (lf 102263037837370) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 1130525565414785092) (lf 14161633475) (lf 14161633475)) (node (lf 2023669) (lf 7231952430489609371686) (lf 2023669) (lf 2023669)) (lf 98964502642699)) (node (node (lf 15235063971) (lf 1053959967663145046) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 828737101985349640) (lf 130306155323589) (lf 130306155323589)) (lf 3227913) (lf 1053965467436007520))) (node (node (node (lf 9463472261) (lf 837764095536480300) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 1130488178797658132) (lf 16040452263) (lf 16040452263)) (node (lf 135254830145686) (lf 909804095509413900) (lf 135254830145686) (lf 135254830145686)) (lf 3178833)) (node (node (lf 1695879) (lf 98964503035956) (lf 1695879) (lf 1695879)) (node (lf 1515703) (lf 1130511269750145062) (lf 1515703) (lf 1515703)) (node (lf 128658095751330) (lf 7674728322658879438870) (lf 128658095751330) (lf 128658095751330)) (lf 837755301926486044)) (node (node (lf 1269787) (lf 116554944118856) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1130534362313244752) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007253) (lf 7674674290458467172394) (lf 2007253) (lf 2007253)) (lf 1008908580441292858)) (node (node (lf 10847144907794593103878) (lf 8456536154) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 936823494653034504) (lf 5302214727) (lf 5302214727)) (lf 3195163) (lf 8456552459))) (node (node (node (lf 1237127) (lf 963864885103083564) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 134700107235348) (lf 12148170915) (lf 12148170915)) (node (lf 5973385289) (lf 693635709696950292) (lf 5973385289) (lf 5973385289)) (lf 3440987)) (node (node (lf 1204243) (lf 954863185017077814) (lf 1204243) (lf 1204243)) (node (lf 1548475) (lf 1130525563669954602) (lf 1548475) (lf 1548475)) (node (lf 131407411765419) (lf 7453250302382673575962) (lf 131407411765419) (lf 131407411765419)) (lf 963864887586111532)) (node (node (lf 15944730714125) (lf 8053899336) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039095364) (lf 6124985639985762959368) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056427) (lf 936849882932101176) (lf 2056427) (lf 2056427)) (lf 112156897542155)) (node (node (lf 1400875) (lf 8456700004) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 7010429357724455305228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3375405) (lf 774704906270769180)))) (node (node (node (node (lf 548883) (lf 8634031075386093895708) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1103489669972656136) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 7010456379322219577356) (lf 1744981) (lf 1744981)) (lf 3391803)) (node (node (lf 81000834017446539126980612) (lf 819754096684089396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930791) (lf 1130493676758532122) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690034775) (lf 828743701202665492) (lf 53332690034775) (lf 53332690034775)) (lf 3539307)) (node (node (lf 117110136283283) (lf 102262635036730) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819341497) (lf 138001460543550) (lf 12819341497) (lf 12819341497)) (node (lf 131407344681134) (lf 7674701308757696561188) (lf 131407344681134) (lf 131407344681134)) (lf 954862082686615563)) (node (node (lf 6375596055) (lf 116556286345300) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 6272631650169745866760) (lf 42336231399437) (lf 42336231399437)) (node (lf 991329) (lf 1071978764487606360) (lf 991329) (lf 991329)) (lf 123154631229530))) (node (node (node (lf 1597587) (lf 810742497772208172) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 1130494775330652172) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 828739301008605196) (lf 52232775721031) (lf 52232775721031)) (lf 3342663)) (node (node (lf 647179) (lf 954862085505450036) (lf 647179) (lf 647179)) (node (lf 9076653869361651925158) (lf 1103483074781839396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338129) (lf 8191093041535610290198) (lf 6510338129) (lf 6510338129)) (lf 3539321)) (node (node (lf 963870385950048390) (lf 102263037919290) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734412161093) (lf 138002668585030) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007219) (lf 828753596807315494) (lf 2007219) (lf 2007219)) (lf 1008906381418037302)) (node (node (lf 8338730055520019054755) (lf 1008923972329013334) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886822541) (lf 74772696662024) (lf 130305886822541) (lf 130305886822541)) (lf 3195149) (lf 123154363039840))) (node (node (node (lf 10000375941) (lf 954857684640268332) (lf 10000375941) (lf 10000375941)) (node (lf 167129056133164) (lf 1103475377126588436) (lf 167129056133164) (lf 167129056133164)) (node (lf 66526426882133) (lf 8781559983183671934988) (lf 66526426882133) (lf 66526426882133)) (lf 3342673)) (node (node (lf 1140957193) (lf 1053941277307781172) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 134701315194918) (lf 32439015923739) (lf 32439015923739)) (node (lf 195719848296484) (lf 7674755344256643710998) (lf 195719848296484) (lf 195719848296484)) (lf 85769960259595)) (node (node (lf 50031738740763) (lf 1008923970718318664) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768226848774) (lf 138004682096728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147479) (lf 101160975794224) (lf 8121147479) (lf 8121147479)) (lf 102263910498362)) (node (node (lf 819750800901554310) (lf 128650914381914) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 909801897425715208) (lf 7449731143) (lf 7449731143)) (lf 3490077) (lf 128652189614186))) (node (node (node (lf 9740205138888510980100) (lf 94564845830188) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 1130488178931875862) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 6272631656766815633428) (lf 8120967257) (lf 8120967257)) (lf 3277151)) (node (node (lf 5570256915) (lf 1053942375477100598) (lf 5570256915) (lf 5570256915)) (node (lf 1548469) (lf 138001460478000) (lf 1548469) (lf 1548469)) (node (lf 9224435015574619766954) (lf 828746999737548826) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1008900880973791243)) (node (node (lf 156132597465100) (lf 8456699976) (lf 156132597465100) (lf 156132597465100)) (node (lf 58829979639883) (lf 7674512142180183867400) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056381) (lf 909828285704781880) (lf 2056381) (lf 2056381)) (lf 112159515148364)) (node (node (lf 58827831894059) (lf 128651317149802) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632368042000) (lf 7674512144379207122956) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3178801) (lf 810733701679185948)))) (node (node (node (node (lf 1138821) (lf 85769960767516) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 1130514566271811592) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522515988) (lf 7453223273088327909388) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522875)) (node (node (lf 95118293049477) (lf 954862082686779444) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407855638) (lf 1130504671874973722) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451407) (lf 7674728321559367811092) (lf 69825364451407) (lf 69825364451407)) (lf 3482023)) (node (node (lf 117110136283269) (lf 954865383637680186) (lf 117110136283269) (lf 117110136283269)) (node (lf 12752224440) (lf 1130525565012131902) (lf 12752224440) (lf 12752224440)) (node (lf 15973843152) (lf 936838887815823396) (lf 15973843152) (lf 15973843152)) (lf 1008905281906409524)) (node (node (lf 1843345) (lf 116556286427220) (lf 1843345) (lf 1843345)) (node (lf 1495237412451287052) (lf 7231871349203642138632) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3219847) (lf 8053800971))) (node (node (node (lf 872488965) (lf 819749697026965548) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 1130504670935449612) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 7453313345080875483148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195211)) (node (node (lf 81605370723245044590002182) (lf 963869284760207412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653868811560468630) (lf 1130517866685792292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305041) (lf 765694405930991638) (lf 15101305041) (lf 15101305041)) (lf 3359103)) (node (node (lf 5972877333) (lf 1053944575842664506) (lf 5972877333) (lf 5972877333)) (node (lf 97926090784102505085681668) (lf 138004682096710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023603) (lf 936839987327451174) (lf 2023603) (lf 2023603)) (lf 100063611633675)) (node (node (lf 11611185315) (lf 117655798071382) (lf 11611185315) (lf 11611185315)) (node (lf 8707854109071898132620) (lf 828737104132898824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3211535) (lf 8053882891))) (node (node (node (lf 13221666949) (lf 94566456295468) (lf 13221666949) (lf 13221666949)) (node (lf 167129056116752) (lf 1103483073708097556) (lf 167129056116752) (lf 167129056116752)) (node (lf 6510288983) (lf 6272568606372032331796) (lf 6510288983) (lf 6510288983)) (lf 3473749)) (node (node (lf 5435957257) (lf 8633913996089433210934) (lf 5435957257) (lf 5435957257)) (node (lf 1414162721943142426) (lf 138000118186026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400238163494748198) (lf 6272631660065350516762) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 810742500255236140)) (node (node (lf 85232590957989897477251082) (lf 123151745499208) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 40136939708425) (lf 6272523563778688778248) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800631) (lf 5906153520) (lf 8523800631) (lf 8523800631)) (lf 117656804573256)) (node (node (lf 12416508041) (lf 123153758847072) (lf 12416508041) (lf 12416508041)) (node (lf 16040730831) (lf 1071931485487562760) (lf 16040730831) (lf 16040730831)) (lf 3211559) (lf 6641602571436743295004))) (node (node (node (lf 106507) (lf 1008900882584829996) (lf 106507) (lf 106507)) (node (lf 1387139475112869908) (lf 137998776008726) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558297154224275530) (lf 6789149498030877360148) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391845)) (node (node (lf 10403111059) (lf 1008906380545622070) (lf 10403111059) (lf 10403111059)) (node (lf 12685058205) (lf 16845045808) (lf 12685058205) (lf 12685058205)) (node (lf 1941709) (lf 6272640672762163413028) (lf 1941709) (lf 1941709)) (lf 1053936880133685292)) (node (node (lf 14832345243) (lf 963882478497087564) (lf 14832345243) (lf 14832345243)) (node (lf 99740291233317385855918090) (lf 6124994647185017716744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941725) (lf 1071957873766629432) (lf 1941725) (lf 1941725)) (lf 1008922871206674443)) (node (node (lf 90068884532267569981440010) (lf 1130484879457419272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432081) (lf 5682272791614206427148) (lf 14027432081) (lf 14027432081)) (lf 3326257) (lf 8264961085922410414108)))) (node (node (node (node (lf 1138823) (lf 85769960849436) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 137997836812296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 117112149942421) (lf 765688905688498188) (lf 117112149942421) (lf 117112149942421)) (lf 3547567)) (node (node (lf 7527046280383705464964) (lf 98964502806580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 1130514567479771162) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025162959) (lf 81369766608916) (lf 123710025162959) (lf 123710025162959)) (lf 3473779)) (node (node (lf 954862087049461892) (lf 1008908577555562554) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033746499) (lf 1130514570298343492) (lf 5033746499) (lf 5033746499)) (node (lf 811091) (lf 765703199339659302) (lf 811091) (lf 811091)) (lf 98965107179572)) (node (node (lf 2885984291) (lf 1053958869091172436) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 765686706665242632) (lf 130306155323595) (lf 130306155323595)) (lf 3350935) (lf 123152013983755))) (node (node (node (lf 1409392645) (lf 837764093523214380) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1130517865075179532) (lf 11745452199) (lf 11745452199)) (node (lf 135254830145746) (lf 8191210129628363997196) (lf 135254830145746) (lf 135254830145746)) (lf 3375437)) (node (node (lf 1695889) (lf 98964502954036) (lf 1695889) (lf 1695889)) (node (lf 8120639543) (lf 137999849750566) (lf 8120639543) (lf 8120639543)) (node (lf 7181475939) (lf 828744800714293270) (lf 7181475939) (lf 7181475939)) (lf 117656804573195)) (node (node (lf 3825377289) (lf 112158239719496) (lf 3825377289) (lf 3825377289)) (node (lf 954875284410613892) (lf 1130534361910591562) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859795) (lf 828755793683021866) (lf 1859795) (lf 1859795)) (lf 954865384912748602)) (node (node (lf 12148056197) (lf 123152013983834) (lf 12148056197) (lf 12148056197)) (node (lf 5436465227) (lf 7453367386077380771848) (lf 5436465227) (lf 5436465227)) (lf 3326223) (lf 9060679782))) (node (node (node (lf 188423) (lf 954857687056285740) (lf 188423) (lf 188423)) (node (lf 3557187619) (lf 134700107087892) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332425) (lf 675621312663830548) (lf 53332287332425) (lf 53332287332425)) (lf 3408215)) (node (node (lf 14026940557) (lf 100064014434358) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029098) (lf 138000118366250) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1630363545429098538) (lf 6789149501329412243482) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94562832187403)) (node (node (lf 102265051635850) (lf 123153356161096) (lf 102265051635850) (lf 102265051635850)) (node (lf 48933703852101) (lf 7453115184498247565320) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577650871) (lf 882806686732550200) (lf 16577650871) (lf 16577650871)) (lf 9060679752)) (node (node (lf 1515685) (lf 1053965466563592288) (lf 1515685) (lf 1515685)) (node (lf 1071978771065200842) (lf 6124985642184786214924) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3162411) (lf 774704903854850076))) (node (node (node (lf 1155211) (lf 1053936877919060012) (lf 1155211) (lf 1155211)) (node (lf 99517816152213) (lf 134700241305622) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 7231889370199221420052) (lf 15101305045) (lf 15101305045)) (lf 3539301)) (node (node (lf 14161240211) (lf 100063612026934) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705567) (lf 138001057890360) (lf 69823216705567) (lf 69823216705567)) (node (lf 69826438324327) (lf 7010528450110397169700) (lf 69826438324327) (lf 69826438324327)) (lf 94566456066055)) (node (node (lf 14832345237) (lf 112158239916108) (lf 14832345237) (lf 14832345237)) (node (lf 927853687049044106) (lf 7231799291609604079624) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800671) (lf 999906875724578884) (lf 8523800671) (lf 8523800671)) (lf 116556286296075)) (node (node (lf 8633859947400709554314) (lf 1103472077786349576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 7453160222693544607756) (lf 5839167571) (lf 5839167571)) (lf 3473717) (lf 918820090991411228))))) (node (node (node (node (node (lf 548869) (lf 918820093944234012) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 137997836484616) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (lf 3178809)) (node (node (lf 42334217805837) (lf 94566456688684) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 137998776336406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832738461) (lf 81369766428692) (lf 14832738461) (lf 14832738461)) (lf 3441003)) (node (node (lf 5704687637) (lf 918836583665827898) (lf 5704687637) (lf 5704687637)) (node (lf 12819325103) (lf 1130525564609478712) (lf 12819325103) (lf 12819325103)) (node (lf 13503584176538181550126) (lf 7674674287159932289060) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 837768496066019380)) (node (node (lf 4228112411) (lf 8265105231896812109908) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 8191029983444245594120) (lf 1679437) (lf 1679437)) (node (lf 14093884494345342271550) (lf 122052099637318) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 1053959967663112203))) (node (node (node (lf 1335435) (lf 85770363666460) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1130485979237498892) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 7453250294686092181516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227975)) (node (node (lf 647185) (lf 954862083894837300) (lf 647185) (lf 647185)) (node (lf 135802505322647) (lf 1130494776941264932) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967029966) (lf 6272586621870053474326) (lf 14967029966) (lf 14967029966)) (lf 3408249)) (node (node (lf 118209782145171) (lf 1008908579166224442) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235375299) (lf 1130534361507938372) (lf 15235375299) (lf 15235375299)) (node (lf 2056437) (lf 828753595599355942) (lf 2056437) (lf 2056437)) (lf 98965375664180)) (node (node (lf 11476983971) (lf 117655797973078) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 882780298319101960) (lf 114912724033677) (lf 114912724033677)) (lf 3293449) (lf 123154362990688))) (node (node (node (lf 10000343173) (lf 8633913990591875072044) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 1130493676355878932) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 76971720097804) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211601)) (node (node (lf 1695919) (lf 98964100399156) (lf 1695919) (lf 1695919)) (node (lf 1515701) (lf 137999849930790) (lf 1515701) (lf 1515701)) (node (lf 195719848542276) (lf 882787996242837526) (lf 195719848542276) (lf 195719848542276)) (lf 954848891969896476)) (node (node (lf 32437673631771) (lf 116556286296136) (lf 32437673631771) (lf 32437673631771)) (node (lf 98530627489893313900199942) (lf 134705073340504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007221) (lf 828755795830571050) (lf 2007221) (lf 2007221)) (lf 1053944576446644282)) (node (node (lf 10847144912193109417990) (lf 128649974825050) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 74772696842248) (lf 6375989323) (lf 6375989323)) (lf 3277083) (lf 128650914381835))) (node (node (node (lf 1368199) (lf 8634040091381441675308) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 137998642118676) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 6789095454835348815892) (lf 8120901717) (lf 8120901717)) (lf 3473755)) (node (node (lf 1812111379) (lf 8265105215404137693238) (lf 1812111379) (lf 1812111379)) (node (lf 12685107381) (lf 1130534359763107882) (lf 12685107381) (lf 12685107381)) (node (lf 9224444023324234498250) (lf 84668301312026) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 94564040146951)) (node (node (lf 156132597514260) (lf 8456552520) (lf 156132597514260) (lf 156132597514260)) (node (lf 12101460469257547055112) (lf 6789068426640514777096) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056379) (lf 101160975908920) (lf 2056379) (lf 2056379)) (lf 1053954470104891403)) (node (node (lf 32438747504683) (lf 128650914381926) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396576851988690042896) (lf 7231790286609372577804) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3457325) (lf 6715425576528734748700)))) (node (node (node (node (lf 548899) (lf 954848890963263516) (lf 548899) (lf 548899)) (node (lf 1351104630041640972) (lf 1130511267736879112) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972369477) (lf 7453178237092054122508) (lf 48933972369477) (lf 48933972369477)) (lf 3440955)) (node (node (lf 81000834017453136398098442) (lf 837768494790950964) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34638441930775) (lf 1130494776270176282) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701915) (lf 8781478922788425629716) (lf 69825498701915) (lf 69825498701915)) (lf 3162479)) (node (node (lf 99516339626117) (lf 102263037689914) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 1130514569895690302) (lf 1564861) (lf 1564861)) (node (lf 1958125) (lf 882795691616272420) (lf 1958125) (lf 1958125)) (lf 954862086377865268)) (node (node (lf 6375858207) (lf 1008922871475208276) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 738665108900970504) (lf 44535388872717) (lf 44535388872717)) (lf 3162371) (lf 6711623691))) (node (node (node (lf 1597603) (lf 8633886968994110799916) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 1130496974353940492) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 855760899175481356) (lf 52232775720983) (lf 52232775720983)) (lf 3457353)) (node (node (lf 253959) (lf 963869282344288308) (lf 253959) (lf 253959)) (node (lf 9076653869361651925142) (lf 1130504672546062372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025212113) (lf 6789149499130388987926) (lf 123710025212113) (lf 123710025212113)) (lf 3187075)) (node (node (lf 117659959222406) (lf 1053944574500454458) (lf 117659959222406) (lf 117659959222406)) (node (lf 55530505183301) (lf 16442392646) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056439) (lf 8191183122324250886182) (lf 2056439) (lf 2056439)) (lf 1053942377423388726)) (node (node (lf 1351717) (lf 1008923972731666518) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 7231952413996934955016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3244301) (lf 123154631475296))) (node (node (node (lf 11074117765) (lf 963864884029227052) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879504) (lf 1130496974890811412) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5973401685) (lf 936825694213242892) (lf 5973401685) (lf 5973401685)) (lf 3375445)) (node (node (lf 3288473613) (lf 98964503199796) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629418) (lf 137999850078246) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808136231) (lf 936831191771381782) (lf 61029808136231) (lf 61029808136231)) (lf 85771236081692)) (node (node (lf 50031738707987) (lf 1053959967663112264) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217821735768159698950) (lf 1130534363252768862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147447) (lf 107756837699632) (lf 8121147447) (lf 8121147447)) (lf 102263037575179)) (node (node (lf 12416508069) (lf 128651317035098) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 936823495189987336) (lf 7449862223) (lf 7449862223)) (lf 3522845) (lf 9060728952))) (node (node (node (lf 9731907717) (lf 1053936877918961708) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 1130493676490096662) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 738671705970737172) (lf 8120901705) (lf 8120901705)) (lf 3318163)) (node (node (lf 10134659219) (lf 100063611928630) (lf 10134659219) (lf 10134659219)) (node (lf 1548461) (lf 16844898352) (lf 1548461) (lf 1548461)) (node (lf 1941739) (lf 909811792090808346) (lf 1941739) (lf 1941739)) (lf 1008900883859898412)) (node (node (lf 10537361557) (lf 8265096220299510841420) (lf 10537361557) (lf 10537361557)) (node (lf 58829979607107) (lf 666607517547266056) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007277) (lf 936849883469054008) (lf 2007277) (lf 2007277)) (lf 112159246762060)) (node (node (lf 90067113590792198824411146) (lf 1103458883646619656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448525) (lf 666609716570521612) (lf 14027448525) (lf 14027448525)) (lf 3211569) (lf 8633886960198017777692)))) (node (node (node (node (lf 1204357) (lf 1008892085283848220) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 1103496267042521096) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531270608053633044) (lf 6272640659568023879692) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277119)) (node (node (lf 112711552966797) (lf 963869282075738164) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 1130507970409906202) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451359) (lf 882786896731209748) (lf 69825364451359) (lf 69825364451359)) (lf 3359091)) (node (node (lf 810733704834072708) (lf 963872580879171642) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 1130534361105285182) (lf 1597507) (lf 1597507)) (node (lf 974947) (lf 90165859631140) (lf 974947) (lf 974947)) (lf 98962757812235)) (node (node (lf 15033663632) (lf 116556689080404) (lf 15033663632) (lf 15033663632)) (node (lf 1495239061920055308) (lf 747672309632122888) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3227907) (lf 9329115226))) (node (node (node (lf 1409359877) (lf 8633895976193365557292) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 1130507969470382092) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 7674674273965792755724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244363)) (node (node (lf 1187979) (lf 1008905279020679220) (lf 1187979) (lf 1187979)) (node (lf 1515577) (lf 1130525563267301412) (lf 1515577) (lf 1515577)) (node (lf 123709958095056) (lf 882787994900496406) (lf 123709958095056) (lf 123709958095056)) (lf 3383707)) (node (node (lf 3825393673) (lf 102263038083130) (lf 3825393673) (lf 3825393673)) (node (lf 117111747289283) (lf 1130517869235929162) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056419) (lf 91265371258918) (lf 2056419) (lf 2056419)) (lf 100064887242806)) (node (node (lf 12148056227) (lf 117656200724566) (lf 12148056227) (lf 12148056227)) (node (lf 8707854107422429315212) (lf 8781478916191355863048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3244303) (lf 9329115236))) (node (node (node (lf 13221798021) (lf 7822338316140471222316) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1130504671472320532) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 6789077440436839301140) (lf 66526426882121) (lf 66526426882121)) (lf 3490133)) (node (node (lf 5436219409) (lf 837769594302578742) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559963) (lf 1130504672948715562) (lf 105016045559963) (lf 105016045559963)) (node (lf 1925227) (lf 738675004505620506) (lf 1925227) (lf 1925227)) (lf 819749699509993516)) (node (node (lf 85232590957989897410068490) (lf 8053801032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852103) (lf 630578717843881992) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798679) (lf 111056580591664) (lf 7986798679) (lf 7986798679)) (lf 123154362794056)) (node (node (lf 1515687) (lf 123153356210272) (lf 1515687) (lf 1515687)) (node (lf 14966972619) (lf 5534689831825006821388) (lf 14966972619) (lf 14966972619)) (lf 3227943) (lf 774704902646890524))) (node (node (node (lf 221195) (lf 1008900882987483180) (lf 221195) (lf 221195)) (node (lf 11363446580124630417428) (lf 1130504671606538262) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1558297154224275482) (lf 7231871355800711905300) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424613)) (node (node (lf 12013723795) (lf 100063612010550) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 138003608223792) (lf 12684992669) (lf 12684992669)) (node (lf 1941677) (lf 6789149506826970382372) (lf 1941677) (lf 1941677)) (lf 94567060668460)) (node (node (lf 86322065875085) (lf 112158239834188) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 6272568599774962565128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941693) (lf 999903577189843006) (lf 1941693) (lf 1941693)) (lf 1008922874092453972)) (node (node (lf 129204227498147) (lf 1103464381204840456) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206673) (lf 6272568601973985820684) (lf 15101206673) (lf 15101206673)) (lf 3375413) (lf 819740902141902876)))) (node (node (node (node (lf 1204359) (lf 85770363502620) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 1130525561388253192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 6789167508031340363788) (lf 121510330671253) (lf 121510330671253)) (lf 3195205)) (node (node (lf 7527046286980976582794) (lf 918833286741590068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642841255) (lf 1130517866014703642) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269340878) (lf 999880487445512212) (lf 123160269340878) (lf 123160269340878)) (lf 3506547)) (node (node (lf 954862087519248516) (lf 102261427224634) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 13624713411) (lf 1130517868833275972) (lf 13624713411) (lf 13624713411)) (node (lf 811059) (lf 6789167522324991524902) (lf 811059) (lf 811059)) (lf 98964099989515)) (node (node (lf 2886000675) (lf 1053958869493825620) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 765686708141637640) (lf 114912724082829) (lf 114912724082829)) (lf 3449251) (lf 123154631262304))) (node (node (node (lf 2483134469) (lf 7527109346167288709164) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 1130525561656688652) (lf 12819226795) (lf 12819226795)) (node (lf 122060220809366) (lf 882782497476739084) (lf 122060220809366) (lf 122060220809366)) (lf 3457357)) (node (node (lf 1433739) (lf 1008905280631341108) (lf 1433739) (lf 1433739)) (node (lf 8120639541) (lf 1103483074916057126) (lf 8120639541) (lf 8120639541)) (node (lf 7181492323) (lf 8781478923887937257494) (lf 7181492323) (lf 7181492323)) (lf 774704907143184412)) (node (node (lf 5972860937) (lf 112158642372680) (lf 5972860937) (lf 5972860937)) (node (lf 112163408068740) (lf 134704133767248) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859763) (lf 855777391849898026) (lf 1859763) (lf 1859763)) (lf 963872584167505978)) (node (node (lf 810742502000967812) (lf 123153356161114) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436465223) (lf 7674728314962298044424) (lf 5436465223) (lf 5436465223)) (lf 3162391) (lf 8053899275))) (node (node (node (lf 319495) (lf 954857687458938924) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 137998641971220) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 7453160227091591118868) (lf 66526963769429) (lf 66526963769429)) (lf 3490135)) (node (node (lf 1187977) (lf 918834387595395126) (lf 1187977) (lf 1187977)) (node (lf 9224227824150620029082) (lf 1130514568553513002) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1630361895557480490) (lf 7453232287984164061210) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 918828887084204043)) (node (node (lf 837755303000948874) (lf 123153758814280) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 44535120437257) (lf 7674476113383164837896) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577642678) (lf 7453367412465659838520) (lf 16577642678) (lf 16577642678)) (lf 9060728904)) (node (node (lf 1351817) (lf 123153759010912) (lf 1351817) (lf 1351817)) (node (lf 1712209) (lf 6272559594774731063308) (lf 1712209) (lf 1712209)) (lf 3195179) (lf 774704904525938716))) (node (node (node (lf 1269899) (lf 94566053888044) (lf 1269899) (lf 1269899)) (node (lf 103916265447573) (lf 137998776188950) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305037) (lf 765693306419363860) (lf 15101305037) (lf 15101305037)) (lf 3359079)) (node (node (lf 7748434236364146507923) (lf 100064014680118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732412989545260630046) (lf 1130514569493037112) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61030076833871) (lf 7453250307880231714852) (lf 61030076833871) (lf 61030076833871)) (lf 94567060717612)) (node (node (lf 12684861581) (lf 112158239932492) (lf 12684861581) (lf 12684861581)) (node (lf 8634004080183119200394) (lf 675614715594063880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735135) (lf 936856480538820676) (lf 8523735135) (lf 8523735135)) (lf 116557561659476)) (node (node (lf 8633913991695816810634) (lf 1130493675550572552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107603027) (lf 7674521151578461880332) (lf 6107603027) (lf 6107603027)) (lf 3506485) (lf 954848888547246108))))))
set_option maxRecDepth 524288 in
private def p27622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c71b807d161238b4121821d1c8b069c1014e2d96122ae4569819b00be010c102856d0ad2159c71680a501622be410e823f0616390e1458e3a9c5b2be45848ad31c6e01f402182050ada15a42b385650a7614e4297821d047e080c010802b1c362a9403b8e2d1c7e035c5a283111b520c2c1588e41887a04aa716c567047e159471b807d0406008471683bb019138fe1158e2180be38a2584ce371c7a2a94584828b00862be40ef8a2101a6016c1098ae7045201e403e8e2d040a0c2418886e71c4203242c883bb0ba638a4718818515a60a8c5454e3d82e22102710c0d30bda092a584ce3700862be40ef8a2101a6016c1098ae7045208142b38e2106160c441218b0915a6067c12585ed0b22174c0e18291151604a4077813d14d538ee1258dd7038538e635785d29c6f38bc0214e338d621712717c56d0ad2159c2b28221044a020411f8dc49c5b010c2b685690ace159405b80bb01b608841128dc58342080a021c5bf15ce010c57c82091482036c2df8ae715f2010c1048a4100fa081c55c804f06222c2404c817914d605045a64db39c462cf46cbcb4f10f70ef42cf43a1870e0e841cf8b35164e2d1403083bf06320d444318b4f07ae128c25384a9085636ca435c6af0c45218e1df8061031202d42d985b70b221664322862707ca12341a348618d6216d2420c5670dd301fc0ae46e78a7614bc032806705623882057c0ef0251010e2df8ae70ace010c421856510de07b437486e7015e01e429c852f108221841848af91c4e2d146d4843d025d218642085bf10c62b9a420ca8b0b7e2b9c2b380431086159443781ed0dce02bc03c85390a5e2be47138b451b522d3c59a84470866218237ec6b70d2d010e2df8ae7008616fc57385671096159444281ed0dfa01e40578af91c4e2d1429c852f1b522d3c7118e29166a21045458447086621aa2dfc5670aca06ce0408e2c8087010c057807903662d3c431822704862b4c57c805f0b7d218e2b3830b05160a8c569805f033e08c40e185d30b2217b457c8841049506ce03c8043015e159c71181b306160a2c1518ad300be067c11881c30bae16642db80b51083032c0328af9019e034c5208a210d37011403841b39c46159405f80c7044e090c7158ad315f22a9402f8e2908e6389c06781b3167917461cf838083670e045a2839f1481010e0218b4f1516017405781b3044e08fc57c8ae700f216fe713859f9b522d120d9ca8b0ace0c2c16281b316110b360418dc4836704ec5a6404395160174057856d0ace14ec2938e2309260b3403d8473154a01fc0b08e33002e00ac07280f115ce29ac2cf830b05160b140928b09050a16fc0df8591157217440ce8271008606ca2cfc07f0ace0574057822715f238a40678171148115f62cd85d8859b123c249848b10f6159c2b285390a5e2cf40418e33088e2b9c431884110ce12f426d86870b3e1a6c1668e2f15490b3623882cd0afa365a342c6b30d0938d62ec80b50b3616ea715c5671c5538ce2b385651c5b08fc0ff47dd9b522d3a057c0af15f1051e03f8e2a815f159c0a3830b051602c405480a50aca092c2f685ef0b2216542e986230b5a1f7406081ff1c5a2b9c5a783d307ae2d1459e80af15a60a8c5458185154a05740b7817114d629041c5803d011902be05880af1c63067c0e147dd851602cc05880af0fba2a940c2818915162d3c15184a71b522b4c2158b4503862d3459a800f06ae0d1a3eec07f1c6238b42518b4e828f02fc0638243047e38b45698af915ce2d3c0cf84a3016202a40528e3104962a942f685910bba064c0f7814d028e1f72718c5671c5f064c0ae4e2d8ace06340c48a8b154a38ae07a81609c53092c05a85ed0d5e16ca713c0d7049617b42c885b3016a0efc59a4e25809a0262711c3cb166938862b380c30615387e2b38e1d81760c2a70dc5671c3301fc0b04e0b9c16182a70bc14902cd385613a86a70bf31acc2fc4e118a8e3842709c557068a10d2708c2610509383e13580309c1b371c01846038d6e180a705c6b70bed38261ff8414852b048c14a4e078d36148a702c3f50a29380e2e586538d52194a330c6610d6e172243dc87b0b1221e2700c47705a219a433886129bff193c6fec6b70cc1196e35b865a9bf7172c2fdc6a90bf537e620084769bef143c2bd4df5805600b42624df38ab6115409184369be30bc42bd4def847e07ea6f6c23d03f937ae2258de987fa104a6f3cc43041a354a6f2c2df1baa378e04081a1047e07f26f0c47d032d377e23f81969bbb151c16382ed0505376e07781169bb3093c6ebc5d30d5e17b2171c56705d20b8a6eac56705c5374e05e84a29ba30bbc2bd4dcf817a065a6e6c06301be01c26e5c2e704c60a0a6e4c0c1018a00c26e3c1a3034a150a6e2c3d70709370e1ed80c89b8311fc1da4dbf877a0fa26dec0df032d36ee6d48daa9b7303bc08c4db788fe0ee26dac5650ace24d26d9c34707ca36c63118daf8d5e1912222c4450a6610fa6d6c4b50af536ae50a8473143d0e66041831f073136a62598da787a6128a6d2c06301c201c21ccc39907a20df26d1c48705ee15ea6d0c5390a560bc46cfc4870af536760d381fa8ceb1acc33a4d9b88fe15ea6ccc36b08f5365e25e85228d6b1adc35a40fd81fa056a6cac405080e00c26c9c1a7047a07326c8c48d080211d26c7c34506c9) (q (ReplayFast.packedGroup 6 0x34c7358a2f1cf639ba73ec5b30d5e16aa735ce7d1cee07441098a0315ba01f4735835906aa2b8456d80dd074e39fe028809c9cfb39dc0e8821314062b747178e6b1cf70d6c57142138ace1594040823f03fe084c7174e7780ca159c2b28e77010208fc0ff82031c5e006473cc0d900e139de0e8882d1c56010c1ba822f0ada15a455d8e4501c239c40ef821d1552066c0e285d30b2217b47398a2f019e39d6106824e9ce701f402280989ce30194038856d0ad6011402381829cdf00d4723806d038a168400785910c460d222e8c3d10ba139b61e483cd1651167631680b50b3a16f2723c5d30bb216442cd85a10c56391a735c1d1042601f4416804306ea08bc55d8add14060f340698e4501ba39ac06385d115be0c741a486230c5616442cd85a10bb201b400281c49cd738ac5488dc900ca159c18580c905160f4c0e38ae51ccf175c0c48e4d8b320a6e2db80b4842701f42b38565047e07fc18582130536078a724c0b50b6616dc2c885990b42189c723ce4700d92bae3518626938f084c0ff492f8bb219bc315482d80be018456346f18332080a29bc19f03890dd60e880430a6e1bc4065882d00ca1a6c1ba4835885a2bd21bacabd1cde2b540cf8e2b1526032c051823900be281c06a8af3062236a40f18af7009e0dd42ca85d510690dd603e8e6b0bbe18d473385d115e2136423981f106ea08141c3809c8ba301f42b285d0905b29d44168a07026e3922416ca7503c22bac09d8af48de314dc03e81d1157a010c7368e6f15aa24bc06386f1105a3932378c19f0472017c41a8e2b152639ac11c805f0bae17642cc859b0b6e18ac05a818915ee36a43788af2925f074455e80430a6e39bc56a819f00fa39b4735823900be159c2b2853b0a5e0c2c162828b0dce036c15881c3019238ac2eb8a930b3216dc05a818915ee0f5c5778af1099e1364497814d138d39be03e85670aca08fc0ff82130616080c16280190042036c03881e29cdb159c2b2807700f22a4c56a8e1b047e00ac1014e4d94ea39ac11c805f016a16dc2cc85d71c9a393e02f85670aca070c718819915aa08fc1014e4d852239261888aea905b38f47274537808639ac0e88abd0472017c2b38e2f146216fc03a8ad50a6e20b472680b50616031c7248a751c9e06344208af71cd3064c2514e49833e08e402f8e2b15262bbc0c484cf15ee07146d48e4915e539360cf823900be16dc2cc85d7106b07142678aee905b14dc71785bf15aa28c40e88abd00860334503831103be2bac518856d0a76149c1418aab04162bbc2678835057220b229bc1d1008639345798abd1c5e16fc56a819f0472017c14581c30bae16642db85d50b2a18d451880751cd614ec2978537016a03345038e6903c20ac2735c3cd15dd39a67158a9300ca38bc2df8ad5146201d429c852f1b52038c57b8e67061203240128e409ccf0f3c1e88af115de136418e847306ed14de29b8e2b152606246d48af69c9b2af471785bf15aa067c11c805f0516070c2eb85990b6e28c403a80d1078602d429b8e2b152606247248af69c5701fc7154e4980ea0f0c2ec859b0c5617542ca86350de20f5c5788aef09b20e2c433c31d06e51bc61e1805f094e10ac57a8aef06ae133c1a6453794ea393c70d80f114a604d457a41d18086159c12185371c5e39340e8830b058a0a8c3788aeb14ea393c420816f1c911bc6052823500f2019c43382090de2092c2f685ef0b2216542ee85ad1c8a36a40718e53019221040b783d102c60224002803d03e213645304e458ad21452433ca35144e0614514884102de04cc51241d18086393429b8e2f0486019c2b3831106160a8c7228e67146a289c43382071456074409b89f090cf289c02e823500f2159429c852f0de2398c51e8da901c628fc06483d1147628e422384d90866219a733c2091c5a0eec1e183cf0de20324071819509462d0a378c5650e061bd427e86f09c8b29d457581371c8938b603c8209019e38b2726c5371c5e16fc0218ad5145e393406780750486159c1888e6706162b5c1518a731c5a04dc1068a0303a22aa2726c5371c5e16fc121856706160b141518ad714e63934420816f155d399e1e183cf15c236a45724e6581ca03a470d8a909cc7035c1e18e289cc302241258e5f8b5a397635885ee9cb7020c1e880c89cb3170472bc6a30b6d14de0e9853684a3094472ac59b0be5394e7288aa3031a29b2728c18503122a22723c007069138b61178e2900ba018453f4dc980ee01e45484a4781ae034c50c4537848601f45848067008615b42b485670a7614e4293821d1c5a0c2c14c82a30506036c0648e3d1c4a03fc7238a471b9239441388ad714ee2bac54a82350a6d394629d853901fe294c5218a45045e14de0c285369b931594419882f09fa20b229bc077077601f429c853700ba38a406b80d31ca204cc5808dc91411394603e85390a6e27d45318dc9808a0f4404e8dc9074e0ca2727ca93030a29d2726ca91030a29ca723c56d0ad208747128e4b1c8e291a725ca7515d639260998a529c4b01f40bc8e249c8f01f41038a7315ae391c04c804d155d391e0bc8aaf8266293a523c56d0ad2087403e8a6f155e391c04c8179148d391e0268a478266291a722c1d9140d38de21981248b8f1a442e34e2d8486159c0e4830a9613159c2b28e44808715b42b485670aca) (ReplayFast.packedGroup 6 0x27e41ac80610d4600e42d2806c967303647394b0181e2386a515c5650a1a0eec7144a2784b6289a430c0b510c2177a2eec6af0bb9166e2cd8a2b145d2abe040823f0ace15940ff82051c7d2a1e2b2838114720e1c01a808a9217017c718890b038d29ee05a8a3590ca38c2437c6a30bad20be5398a4f0262280a3f0c0d3019e27c22cdc20d04122aa22ccc6a30b49164626c8ac886eb017405a8e59024907a62c881d110de2b24021837503d22b1c1e68a7100ba1f841178213018e08fc72f8abb00f2165605a8e850b6516462ca81e900860dd411781d10aca14ec297805f06221b9c1588e1f042602fc063823f105e0e1400d802d062e0c7c70d859114fe29ec53983cd099e14dc2ec859b0c560d241a98a868b23372402f822f0b222b5c57e8a95033e0f342678185038a38b42eb8a350b3217442db8b0111a7035c05a45918522164409b80711405164602f822f0ace38c42e985910bda2abc06b80cf1472133c46981eb049920be0e881e9062214bc29d82b11c3e1b9c02f886f00860dd41178a8115fe20bc148819f0386174c2c885ed155e034c0678a150d3628ea557c22f04a5289e1398e0b05a1182e35b860a91f70d6c59c487d81a6033c52385d113e116560f481d10b2a2abc2ca81e903a2010c47d887d157523ee2b2853b0a5e0c441588a27047e2b7456b84cf052223ea513c567061520be43e8ade8b2b21bc0f4804306ea08bc0e8853b0a5e01e418882b11c3e20bc5408ac915fe01740cf82911c6217542ca85df03e208141048a3b1c4a04cc530482f83a207a41888213018e02fc297853b0562079402183750aca0e140168e1b144e20bc5384a278a5e14ec15885690a2a0f7c2e88da91ca6289c7378a3916660f3c7164e6f8aca0f342678e2d11f60a4451a4a2794fe289c1e68e2c94731594041838114720e7c596486f862221ba735c19f163b22e40f84b0583ba0872557c87d14e522e62ef8e5d049d21be7358043079207a41ba81d10aca14ec29782b11c3e084c05f80c7047e2abc5398a7709b221bc7168a271c7a29b45828205040e29bc02780990326128c5448473117223b2582c07b1cdd22e62b685650a76149c0bc8285057222e2437c04303d20744109823f155e29cc26c80c706ea159458288411c7a064c7178a27094608245448885092e21ba582c1e90ad239e2557c1d103d2084c0638569155e06140c68b05163a39e67298dbb9b52145258ece1b108203c40c984a3026629a2582ca95163a2c1a557c1d103d2084c11f852f00860f241ba85650a722abc56b84d91c5a28d471e8a951c8a36a45838473160a110421789a4955f07440f48213047e14bc29d82b11cd6017c02183c906d201ec1ba822f0aca0a4409b8aaf140613647168e3111da27c42eb8e3d0b3227ec2db8dbb148e02d2557c213047e14bc29d82b11c3e1b9c1e4856d0ad215940ef821d0d3639dc55784d91c5a20dc515c207145539de0238dcc9cd7010c0f4837503a214ec2978a7110fa2aec26c8311056220be560882f026e077c5004e5f830a06345478ad1163b39a4420482f95822aec2b685690aca14ec293821d154e0a0c103882f057220da43ec23f0427159c29d852f06220ac418541e983a2159c2b281e9010208fc0ff887d042513fe56484cf165107a6715804306ea08bc0e885690aca372458e81e909fe2b2404187e10a2a17441e88399145a0e04562820900820e1c12788739cbe0232422c6b10b591f8606b80cf1596174451644ff8086074471587e103d2399c58e8dc90086133c0cf8375045e2ca44228e6b0086133c1ba856709fe13f472285d11c5e28e4439884b019e053471f48458086133c1ba85690412211451c4e71851638c20f4ce2b0fc2074402181e91ccf2a3c2678a9a83d3010c58e837503a239c47158dc909b215944168e7709b20f2411781e91cce16cc2ee81f103e606740a68aa7016a077c0698a0083d313641e4822f0ace15941038aa703be280406982530bda16443478e830a0a07a47404e7180862c7426c83c906d238ac6e487e106ea08bc02f819f099e39bc7388e791d063a162c885ed04a53a0e2d985dd016a05340fa4e818b1224ca73cc5651ced39c61028e2b0aca032c06b80d3019e28e45968e711cef273c2c489cc9ce336ec7388e729cdf067c26c822f1cd707c42ee8e678b2217b41264e5789921bf629186fd0ce52c763f0804303a22aec485c4cf15b921f67178065008a39e2436c6b10bbd219672b85d690a3017c29b47e180860dd42b485671cd6214403e87e1040a081c28a80dd0ba2219426c81eb16522acc485804f03be027450a83a706aa2c72432c56510c921162e885148fc315a428a8e6b0fc221440e8882d00860dd42e8856d0ad2079410e822f0aca077c42284d910cb27a42c489e6908b2b2450a853701a637623f0c8511cd601e40e88e2b06ea010c2b485670aca21b4422887d11021364280851501ba17445648a9d029a052471f87e101a639c46dd485186ea010c432885107860f3c1e68b2d1c8336a4599486580ca14e429780cb01ae034c0678a3d13e236a403880171c8121467178e6b03a20dd402185690a2a20b4715822f0a7214bc6d48e67041221b44408851087a21fc432849308ae2d22733c079145a28a451f8e670a6d39ae0e8882d00860dd41178e7704262aec56e8a03079a))) (q (q (ReplayFast.packedGroup 6 0x2b7a748c4d90b0224d21b7c23305960034007815706de07d2724c05b1c9139b621983749b6739b46d94e8f8b6602d2745c5d1161d3a26002806c9d03388c1168ad89cfb37245488e6f833e1aca735c3cb161938d671a823904762b0a71acad3046e2c5a359ce3503891a6635986990a45203640685d89cc716642f84e4b885612a42504e23846608a45764dc584762b9a584c3cf1c45219643281c6860716141814b0595da0a4c53a45e38b7607bc33785e295af15942b38aab15aa02046e246218d461882316c61b0c5929de2c4880494b339f405a4a4595aa0b2c5764a2981021fba476c13114ad16be2cc85ae917316344af48a98802123423b4867891a275241bc07903dd1fbe2b285670fdd1ae635c860d8d661832406c66f0b611fbe0d3823d04051d1e3a388a9020a1fba3a3c103020e2032398ce8f13d9198e35986628deb16ec05a46f1952e38ac53c465194da2c04521459794ee38ac54a45278d66194217ec25b04e905de12d82d082bb05dc2cb815d05f9125e0f08a0a82bb1bc424b8aed0aca159c0b0815d1c7a00ac0788163146e296403a80cf007a02242d686b10bde092c113822904062b6224bce2b0ada15a424b86f5062a38f40ee8224892f14ec2978e8885fb05dc2cb8a9710ce1bd4549822d0ada15a418a82fd152237243a3821d151e076c0cf89fb03e2034c45c42fd8ada165c54b8867062a0b1c24b80c3152605dc2b585270aca14e411e8241151e2a9402f883705fa2334481829314da04a40778a45020e108c4cf42fd845a159417d82fd0b0a1cc45518e6311ab36a454f4867892e165c29d852f03960b141564837954a15a46da85851b762a8a24bc59702ee20dc24b8a8e906f1bc42b68b090e8e1f2e16283148e8f2a5c2b685690dea0874397c1cf06291bd62b28567106e211a24bc1770de2165c2b68315058a125a378c56d0ad21594040807d04421bd224bc05f1526165c54b822d02ee15943a387cb0e5e240c39888ed0de2174c35785ed0496032c06b80c9153e125c6d48aa50b0a2a8a3e5c7470b2e2a5c0bb856d0ad215942b382fb052622143e588668e8f165c54b81770ada15a42b28567108e1d1c46a829310cf29b4094802b04062c12378c05f0aca159c71881c30de22a422cbc17710ce2a4c2cb8a8f0456017c0538e2f00fa07a473c85650ace0c4437380db0616032414583d907aa2a7454f807b01ae39ac1258a910be2080c35181990bae070a2cbc0a71c5e01f473c8b090b2d219e73c853b0a5e15942b3807f1c562b5c5808e1b062200ac15882030b2e392a41bc88505f620da0bbc1770aca159c7408db48f9b15a40f3c3f30a2905de102853b0a5e1f342df8e8b02ee38ac56b8e65056239bc56a820b03a62aaa0bbc2050f9a16fc5488e91040a1f342df8a9103ce3a2c73c81770ace2a3474b830b05462a3c02f8e310bb219bc31c82050b7e372454886e71cf207a45498209145201f402780db013a03241c383bb07b22a744338a9a9d2f39e429d852f0ace0c2c749c1d305613a2e18887cc9d07096c13947cd8f9a2bb43e68a97040a2bec56c82091d2d05de3e68e8b1d320a2c56b820515f62b647158a79052205dc1058e9695f701fc2b285671d2505de57d807f040a15942b38ab103b6282c5768177146e082456c81a1040105de7158a7902ee3a0a74cc28b15ae2b0c74c81d315613a6670d828b15ae01fc10285650ace00ac1008ad9040e2bb274bce3d146d3a362c488ca95af159c56b4e8b85161f342b38a9715af39e418547cd840a15942b38e8b1d1a0a2c17d87cd0f962b5c54882010056069c5478293025229b256bc5650f9a08142b38e2b15ae3a4e100802b1c352b5e5398293051e2aec0eb8ad69d1b0be42b68315058a159474689029d173a2c74981dd05f23a562b683149d272a34748c20715253a2e74582fb00fe15942b389ed02ba064c747c58d13b93a2e17c856d062a38ac7458565058a3a362c489009d1714ec297856512063a2616282ae9d0f05840788e83826229620bbc07f0ace03c40bb815e9cf3091c0f44e6f9c7a28c2732ce2b0a7614bc2b381e9048e0c4418582b11c7a074c2cd4e5984be0bec1684e2581b638926d5ca9109b22a7251ecdab13f5125e1dd83d907aa0f6c24b8e2901ae2d0c59b8473153d125e0a684971545192e438849310d1029e2b381e9048e0c2c2df83110b2e07a412386e70a7614bc14582b11c563724554882d0c96032c05380cf01ae396472f80c107b20f541ed8a47159628f454f8b43166e2cb47188045013a0c7423985d9070e19bc31c83709cbf15942864e59945e2b8403e8e2d87aa0322554c22904562aea325c82d1c56372412585f10d46175c3258aa91c622a3c2b2850d14560f6c72c4aa9905a2aec0e1819b03be2aa2325c24b0be21a8c2eb85a5105a37243258e310386280c56e800500da14441ac8ae08c97092c2f9866f0c9620b45478ac71c5a280272cc18915a138b67168511159538b61df83591c520fac0c484a915a229be1ed84a28b2f07a412385650ace0c2c14582a30a1a14441ed81d303b2291c53782550be21a8c2cb85c11c6e08a47164e3780ba2b9456e8e65031a38da716c05d048e159428683db07b201e45158e53031a386c5998a1f156e2cec072819d0072387e18e801094df291c5398229049a2a0c53f85f114de) (ReplayFast.packedGroup 6 0x62403b8e9d1d6f034c5784eab9cf22c3a74ec05b0aca159c04087ef04062b240cc823909fe1aca74bc05b1c61053e59e82cb031208d40a5c5850601007603b805b0aca00740a7814b01060f6475e838516662b9418f8b2500760d5474b8b430ba228fc0668863044e091457b8ad10412067c0f7806d0b321782431c08307b215944314e9780ee016c06a83bf1cbe089c1238b15030e3aa20a5c511029e2cec03b805b168603541de814b044e091c57b8b15030e16520a5c14b1cbd29ee1de805b063a29ea742c05b14f70d641a4414b829e2cec5a180d500b6159c06080bd16660c741ac8e9d162a0c2c145814b15ca29ec0588e5105462b4457b8ab79c623a142e94a7b86b2053c59d80d5003a01dc02d8a7b077a3a5a53dc22915ed052e2b3830b05162d0c06a807700b615943f7820315a206640d08ab7007201b42d086af0b1e00440a58a7a9d3b053c5998359017a03041de80d5003a01dc02d81871d122b941198e97816a16cc2da86af0d6219142ef83e7070e0dac1c4838b03e62c9451f8e7f840a39fa744c05b0aca159c3f7820315a2068411b8ea7156d053e288814e8a6f016c1e58e4d0a6d39ae06980cd146114de02d86270bae0d241aa8537158915ae0c4807700b63ab456e8adb019a00d41e58e88829f053c11380c7017e11cc0c4807700b615942b58381070a0e1c18b831f1cd62bcc5968b1f01a60f2c74e4e8986aa3aa2735c18900ee016c06a83c11d7202d458d85b306be38fe357864507cd17ce1aa8e488ad7016c59b8af101aa0f042ca414f88e6062403b805b029e0f542b5891315be2bc4069822904a617cc33785bb016a0f2c59449138aca244a0a7ce5f029e38fc239818900ee159c1dd83d916522c3c7658b3706163aac06a828b01d210cc1ba822915e138fe23981890aca143403b85650ace03041dd83d9166e38fc56f414f8a22053a489c08310c70e140118e968ad715942b3808104060084744414f9d76053c1198e6b08e6062400e807700b615947558b3701d203541e080b50b6616d435786b10b4219142e285df02a2143459b80d5018202f45948359122615ac0f7414f88e6062403b8565029e218c04183d900460e12735c473003a15b42b4856700ca39ac1ea8e891d2e2b7c57880e3019201f451d822104121b6a74bc56501063b1c1c04e898ada15a42b28567010207fc10180c903423afa735c065003a218c1198ebb0aca143403b8473166e03540c4805b078202d42db86a30c4e16d435885df0b8a16cc35786450b42019406080bd16520d6448981ef0ad60544072800d1c3f0d1c52cc42b0255244e02d8e888ad7058c2b58569040a244c04c809f00a20eba489cb37078215ac2b48567076a28ec0438913091e0f92431c473031201dc0a78ebd1d6e2b720a7cb3707823ad4594401d829a053c7608863003a030c1238e1f16290076544801d162a0c4409b8b06803b15942b382cb1c3e2b94010801d0405218e0a4814d00ee016c74b886307be3b0c113824704823a2c56c8e6b15da033401a820914b2022257fc0230191218e74b80770ad615a42b28aff01060f641c08385070e0c5c18f83b9010a3b0c11382471d16218c5864ec395fe3aee1ec8e5e95ff3a5c2398ec11d562c3c188813715fd3a5e23985650ace0b2c75d8021003a008c06180c504063a5a760c14f029a15942b380651d86387c58a824706160a8c5688ec107aa1432760c2470ace0c2c145805b0ad615a42b28b4301aa29ec7668b3a94f72d0c03b83bd1d8229ec5724ec196860ef403b8aaf15ed387e03b856d0ad215942b382cb15ca02043f7824103fe3af41018ad1167606640d08237156e00e470f8b4307aa3b0270fc05b01aa0ef405a85b50d62164c70f8b329d8714440328ebb1d922c341238473029a01dc2b585690aca3b0c7658ecd81060f641c0838501920c7c06d83b89d972cdc1e08eca9d873b240328ebb08e605347618add07823af459b4ec98a22053423980651d760f2c76480770ad615a42b28ecb01060f641c08385070e0c5c18f83b9010a3b3411382471d723a2a766c5690aca01dc0a6847307963b2c04183d9070215ac1c2831f077201947624ecb80b6159c5878b37048e0354185828b05462b2453dc23114f53b262888ec29d8f0fd40644ec380ca15ac2b485651d86020c1ec83811d7a0e1456c831f048e0ee4762c0db01913b0e03b85650ace2b7c5878b37010208fc71fc7ef03fe035456482051c7e2bc275dc47305963aec56e8ebd16513b060648ebf81ba089275ec567010215941208203005e0f641c24ebb859605342888eb7879611cc03b856b0ad2159475a808307b20e041c28387005e0c5c18f83b91d6e036c75c80c904822b8275ac05b0aca159c56f8b3701021fbc12080d51d693ae603b886381aa0d644314eb78aca159c113822d04062b5275ac20306b22b240d0823715663a9e05a80391d4d3ace29c852f088e2b645398ae515ce10cc2c289a89d6328fc2e88b429d5f29042e88b449d172c545888a3708e63a2a756cae5145e2b8423985d115bd16f62de80b49d230b2c2b285671d213aae544847315013aa605a8ea78b661abc2d0806c9d4b0e1c1c04ea3870e0f92750c05b006601b274fc433150136ae0ae8dab154937161198dc49d3b02d474dc5b30d5e168402d8e9980760d540364e97870a)) (q (ReplayFast.packedGroup 6 0x129c21580830aca0e1418f831700460be402d88630fde3af471a80b50b6616dc35786a30b42189c74d887b150e2b1a43dc05b068e0d3c1aa84cf1589218e1eb84a30952020c2b28385063e0c5c1c0838700b62b7456d891306aa188c31386af0d4619142db83e5016a2b8411388631b8917ce00e85f310f60f0c1e4891b9b522cda43dc5f30476061c00e807700b602d42d985b70d5e1a8c322862710f628a456f8add1452016c18e891307a62b841ac83eb1c960d1a489c05b094e10ac73d834690f717cc00e887b1226061c03b8ac70476016c05a891b01862a1e04085b70d46175c2d986af0bda08ec02d85650ace2bbc5168205040200ac0cc81c305160a4c0948a7e945b08ec12749c79b522cb248dc0810aca159c0ff82050b661abc2f6823b04962bba489c081047601dc0c3805b016a16dc35185d70c4e15942b38913159213fc0e281c70332003c145829304060d3c54080c31d75244e03b805b016a16dc3518627063a244c4e380c7094e10ac48d8346938f02042d986af0b42016c2b2856704060684553803900da246e1ad8ace92270c74040805b016a16dc35186270aca159c267834f0856129c063820303321aca43dc23b00ee061c02d80b50b6e1a8c3138adf15762b7402d831d099e0d3c53d842b15c20f4c25345f3803a052c59e887b15ce02043f782f91c6a061c03b805b016a16cc2db86af0d4616843138b35063a17cc30bc35b169917ce040805b0aca159c1a3806d085600d401c84a714822ae406389c6829715941ed814b0ba30914286414b8a6e052c2b5c56b16520ef42888b2c8ad70f141df8511166d14de11682371579052e1ed818700ee016c2b280b50b6e1a8c313814b15ba053e120850c82970f6c253842b00b61594047831d068e0d6c286824115c5023e2888eb4803b0074047814b029e14dc0f48b148a6f15ac03b81870a6d15ae06680d51d6114de5a782350aca2ccc1e6808300b602d42d986af0b562bdc4858b430ba20f442b58a3e829f00740478b4f02962ccc1e6808300ee2b943f78ad10472133c29b814f162a061c2f94537811e14da2f9c5f31c922cca2f9cb3306aa0d6459283991685052e047814b0a6f034c57b414b811e2cec0a58b15003a07a20a7c05b0aca159c04087ef047e16fc56882030616081411c81990516070c2e986af0bda092c57b414b811e00745a783c900ee061c02d8af704761652047c01d029e023c29b814b0be6033406a81d11d1517ce047801d029e14dc0a58043046a020c584818900ee016c2b280b50b6616dc35786a30b56191431381d115da2c341808b110be63a2a2b5c2090ad50c06041805b0aca0d6418043a186b2020c02d856507410c061f583e7091a0e1c1a383170705052e0c480770596246c1198b0900b602d42dc86910c2e052c18043a19d0a0d3418b848d1d460e0a180cb090466016c05a85b90d22185c2db86a30c4e16cc35786450b562cd457c891307420c02489c0830aca3abc5a285f384120f442b5cea50b7514de0a7891b003a053c047856b1226010c0418565018e0e1418f8317044e2c240c4807700b602d42d986af0b4217cc29b84cf1d322b12489c1e505f20922485c56907be14522f9c1e9161915ae00e814f0ad214541e889128a0f2bfc1c243a180b60d6404185650926123c1a383e5062e0e1c1c1408f803a023c1d08a2903a22b621d0c01d011e010c0a780831612062403b85650742141c0638227047e0e145868ac315da0c7c26780d30be62c2a283c3a1003a053c2b280830ace3ada021c043162d0e86047814f003a2c240c4807700b62b9c55d8ad90472141c75f8e4d0741141e00e8ae7157608e456e814f010615940638381070a0e1c18b831f1d7215aa1d0c5d70472159c185828b1215023e0a78083003a2c240c4807700b615941d080c7044e0e1418f808f14522b7456d8ad500760d540698ea8811f053c04185650742031c1c2802f044e159c2838201011e246e06980d51cd61744579408f840a00742978565029e020c1c2831f07022c240c4807700b6159c29c80b50b661abc2d08e9b0b0a39141ef85d1011e0fcc494848d087a246a047c07700b602d42d986af0b5615940418381070e05240478a87145a133c74e4e9b80b62cd474c8b268a0f053c04185650742031c1c2831707020e1c113801d15ba2b9c75c8507019a3ab21d0c14f003a2c240c4807700b63afc1d08a2915ba371405a8e4507323a6c56d4ebf810615942b380cb01a6033406a8ead0406008406483d115e50e8600e82f91c6a15940a780831612062403b805b0ace02d42d986af0b560e842838eb7840600bc1c28eab87a239122ddc0350119141e2c2801d161201dc0c482f91c6a016c05a85bb0cde1a4c56e8abb099e141a1d0c08300ee15942b38ae703fe080c102802f03420e0c55c8387074200e40468a40829f11cc0a78eab08e63adc56f814f044e007459e8b09031201dc02d82cb0b0a2bc406980b50b721a4430b83009d7710ac0974eb7803a2c2403b8189029e089c02d847315e2034c05f87ef167a08fc587858509fe3a7605a85bb0cde1a4c283414f803a11cc59e8e9d15be08d4584818900ee016c0a78eb70169053e00e8473167a3a7456f82350ace16dc35185d7029e2c3c185828b1d2e0744564414f8b721a4430b814e9d3b00742398b3d1612) (ReplayFast.packedGroup 6 0x38c4036828b000e14341a380c30856048c0978a78801b01dc02d8e23016a16dc35186270b6a1ac42e281e5003a159c522874102ae039400680e9068e296453a414b8296055429b822b158505560a5807700b616520a5caed15aa3af40a58b0b15ed023e1ef8569011e1452092c01d00ee016c2cf408f8462031c2b383db011e2c8c2f98e50811f0f641ed82311452031c1ac801d00b614bc2b285670a72023c185828b05320a8c2238155024a08a42e189a503da245a092c35900ee016c05a85b70d46189c2e081250b8618d45838137151118d631a8e9e8b872bdc2198a7482ab2b9456f8a73063a38dc21985c30c5a0d1a047c3d907b602f40608359003a01dc02d808f1c4602d42d985b50d5e1ac42d086450b8a3a841f583e7070e28dc59d8b1507160b2c51f815502c6026a51bc35909562c7c589408f87b20f6c1188a2906b201dc02d8ad915ca023c56a423187be15a41188514906b2bb45a78af88463031c02d856707b608c4058818916462b4457b830b0516169455b8ae48b4b031c06085650ace080c0ff8199040a38ea118c3db018e01dc02d8567146e0c2c145823115a22bdc11580b5146a36fa118c5a503ca20d45548231157920d62d280c70ace28dc185828b07b201dc02d80b50b6e1a8c2eb8db10c6a3a5c564463580ee016c05a85b70d46189c2da86b10c6a16cc357864506b2007418e8377068e10ac51581eb07d612a448e45a58ace031c51b83d901820d6403b805b0aca2ac410181ff034208146df883504562a9c01c806d0b4a1a8c2f88254906b031c02d8af115ae0c7401c806d0b421abc3118835068d36fe2b280c70182159c55881ff040a016c05a85b70d46175c7148db1818e159c185828b0182393c55e4ab180b62b5455d822b0b2928de1ed80c701820d6400e80770ace28dc58a8e8915ca0b2c4844a37818e03041ac807700b615942b38a371b62080c0d08b0b15862bb4558822b1d4d2c2e1ac807700b614dc05a85b30d5e191425683ea946f0f6405e80c106b201dc02d8e23016a16cc357864507d60f9c58f8387161e2bb41c583891c5228dc73f8b0a9b630f6403b805b15aa2b64047c22d016a023c2168ae2969f159c165858512492d361ea8b2c96830f6c1ea8b42964f110c2534125868e003418e8125150124762b38925123a124448b4b25961a2b7457f8b329647061c0c48b14963f00742b3808f05961244492486590ca02d258bc2311c612bfe165858312492b6e3588634959f020c1c0490b87822cca2cfc157000601b224dc05b016a16cc35785a100da001435941f38b0a126a047c05b0b6a16dc35886a30b8a189c1a38187003a01dc006831d02ae0b2c047401d803a167c0f945d18a22010a0f9c5d103d2242c0f98b0c8ba307cc2e8890b161a2b162b28a39848e1432485c90b03e6007451c81e9145928e648585d11471185e05a85b30b6e1abc35185a10c4e185c1a34a3983e6007472f8247145b36a4588490b803a174425184a9094e10ac0f9890b11f70d641df805b1cbe091c2e98347062e0c7448d8b0e8be70a8c185434d879a129c215805b0be60c5c18e891b09fe23ec1a6491b8aca1d2604183848dcf1b9c06445f3879a129c215805b068e0d3c1ad84cf159d174e6d883ea8ba300741ed874883e700740f9859f81aa034c1f6cda915e507ce0f9859f0106159400e83d7070a0c7c58d84a309520e041c389c70076016c1af806d0b4a1a8c32483ec8b3f246c00e81f307ae17cc2b283cd077e167c2e8858f810615941eb8385063e0c5c01680231b5208cc03b805b15962c7c0cf803b06aa01b42d086af0b1e174c0088e3101d20a2c0948a828b3f167c00e491b803a07cc1eb84a30952129c21580830aca0e1418f831707020e1c2f98233030e01dc02d80b50b6616dc35786a30b561914313891b163600ec5778a2d147208240464a2d86be0f9248dc05b068e244e1ad8355164507ce00e81f312262ca400e81f312260ef44e34913878a0efc48d41f38be607cc4898e911651244e0f9801d12262cd45438a2d16512a1e2b285d0945b007448984a3095217cc1198077030e016c05a85b50d62177c2d986af0c8a0b2c563819f03ea0dac6df89c692270f6c59a41f38be60b2c2b381f31d2223ec2c0890e8e9315a41e985148c2f001c036436f89fe39ba0f9c01d0aca1d240f98b3d07b617420f9c5f3046601dc0c3805b016a16dc35186270b6a1ac42ef85c5003a0dbc0f980c7048a185c25347498be608cc03b818700b602d42d986af0bda1d24431c25315e11d262f9823300ee061c02d80b50b6e1a8c31385b50d62177c2e285b30d5e191416581e505f200741b78a2d10e6244c253824908560d1c1ad8511168107ce2f9823300ee061c02d80b50b6e1a8c31385b50d62177c2e285b30d5e19142d082cb003a15942b3836f12260d644318347070e0dac1c5842b1d421d240f984a7040a02f41ed809d1481185e2158617068d28b602d835910c60d1c1b5842b03ea129c0cf83db15a5244e02d856510e6129c215834706b614345a6487387a60f6c5a2486380b60d641a38e4b07c917ce0c3801d00ee15942b385f301060f5c1c08385070e00bc18f886310f63af4100820512262cd45778b1b078600ec51c88731459244e1e683bf164e3abc74d803b0b5e023243dcadd077e36a4570486387ae)))) (q (q (ReplayFast.packedGroup 6 0x20d471583750ace01fc0b080e50a7614bc15a85931b6600441b78afb01d7081407543758a7214bc223807b167a2a0459d84ff08661e121b7caf1160a29d42e1807b06e9004641a8e2b0b2636cc02d80110b1e1f7403c836e90f715942b380c704061b9a41acdb3001a15a45528a9d151e20d46dd814e906b133c03d800d1526034c02d86b310ca066c1468a8d03ba2a521f5c081001a016c2b28567018e080c0cc86b3038a053c72383590b39010e021808f00fe38ac2b381ed82c203c40f6404380862a1c02183eb1c56174c2c9856700fe05840788e5f0482004418045d3801a14bc29c8b27029d164e71e8e6a80230c741e2807b0a6e159c03f816101e238ac02d80b50b6a16dc35886a30b26175c2e980110c6b29c40988a4a8023159c03f816101e20394715805b033e004401b8a43052638c22e9c56700fe05840788e2b0c690fae021800d153a0c741e2800d1526034c1f58aa1094612a4253842b001a016c1ad83470ba623521f5c00d078a01ec11680d300b6053c2ca40438ace03041f58e2b02c203c402181ed94fe04c452f40438ace031c06083eb02c200ac71580c503da010a2b5ce231d022b520f6c53b0a5e07340eb82ae8087159c06083eb02c203c471583d50296010c180414b8ad62a0a021c31d077614dc00683db029e0f54021805b0ace031c2b280c107d6058401582031c5603c431a8079016a16dc35186270a5e14e4223884102ba0d640f6814b068e0e2c2e18a2b03d638f40c9891d147d0fae00683db029e0f5402183bb00b62a4c54e8a9f15462a6c116807b06b202d42d986af0c8a0fac2558aa0905f159c03f816101e238ac006815d09b218d23f7ce3d145d1f762b3807f02c203c471585a48e8300346d5459d818e0304006815d0aca159c1e9887307ae2a7c59b816109b200ac1018ae08b1f2b942ce858e8dcf00340ae86350b4a1364180463580d220ba047c00d153500762b380c70aca03040b0802b040603c4715800d02ba023c1eb801d03162a2c540823189b229ca00ecdc5001a057400e859d0462133c2d2ca8b074304c4535401d81aa0eec00e8301950204c4530408f9c5614ec29782b50ace031c2b280c102c200ac1018dc501e200b41ac80d507be0eec006805b029e0f741c1838707420c047598079011d0e86544813114d10c066e280d500b60e842ce8079016a16cc2db86af0d46191431383008b3b2b9c2678aba8743371406a805b0b1e01e41d0458f95ce2aec5398585052623fa11dc00d154a2a3c267823b01aa0f7c1dd805b029e0f7455185850f8a0e8605a85b30b6e1abc35186450c4e0e822b5c13114c507b600683db029e0f641dd80c10ace07b454e8b3b159238ac0b08a8101ca0a4c7364501868e0fb643585a083db00340ae836b0295053e0c5818f151238ac551414b80f60d6402d808f816a38fc2d9401d80b601ec2ce8a7a801b003406580d301aa00747358af300fa07a412383d506221b9a00ec00d01aa034c00e808f02960fb441a8af68297007400680d301aa023c73583ed15aa01f43f7814b15dd023e00680d501a607b2021c0d501a62bca006c04303d200340218565077628e2021c00d003a15942b3814f0b1e2c242d280430596248449285010fb9010e006858f1612023c021856b1629163e288858e8b830824421458f829e023c5888b2d001a0eec543808f078a0f2c59b858f1685053e006814f161216943ee83cd1c8116960068b09011e2d145a1856b879a271a0a7c00d01da2b741e5887b15c903b675e856a801b03b400681e881d3016c2d2400d81da091c0478567061600340a782290b821444145807715960a8c5438a83169a2d0407481851cd91706006814f045203b42cfc5670b23091c185828b069b016c55b414f81da091c006808f0a22159c185828b00b6159457080810fde16fc1018acb040a06641158e3a81db03b4514808f029e01dc02d800d1d021652118c59115a503b604780ed029e01dc02d8e35016a16cc35785ed04a600320a7c187145a2c8a076c14f0a22388c006808f0ada2c440c380ed040e2ad40ee8314829f1444006808f0aca159c5658ae1162208dc040824103fe061c0a7400d801a07a400682f9011e2bcc27d85d0801b2bbc576818700ee016c1188af9047602d42db86a30c4e023c00e834d145200321a6caf915e6052c1e9834c8463023c0f6c51115e5003656a800d06b62bd2047c08f07760efc1e18b35158a0f0c1df83bd166a242c1dd801d0aca159c5868b2901060e1475e887b063e0b2c58d835f1211023e1ef8569011e14520a7c20501db01dc075c05b1c51023e047856701d6091c18580ed05320a8c57e813714fd03b65778ac50ace091c185828b00ee016c1ed8ac7166608ac0c48aaf016a28d456e40eb811e00742b380eb14522a1c1ed8b2481d7023c0758187161903ae0478b0d011e2bbc27d801d00ee016c2b28567045a02d42da86b10b8a053c1658921124a055c07680eb123e12fc2a8815589a21a64340414f811e2bbc0aa8add0aca053a0aac07700b60f6c5918ac7161a08dc2ca408f87be15a4047851482972bb455e8af915ee04962c284cf1395023e04785651472023c5438125030e2c8c25384a3085612a447d4125811e0d6403b805b0aca052c71180b50b6616d42db86af0d621a8c2d085c50c4e175c09282cb1586) (q (ReplayFast.packedGroup 6 0x76450140eb83b2282a059c86103e9000e001800d024a27ea001c0030ada02cc18a40e780963692059c00d092d000e03b81870a6e000c0598da901ce2b245788b3d166e017c1e180d7016a16cc35785ed10c5039e00180b31b5214dc0c380770ada0c5407383c902a607840068a01148e017c2ca40e79b5200345108af915a62d1406f81db077a035c55c816101d6290410282071ce62b9c0c980e7094506660068a03147a2d3c50f40b38ada0c5400181e10165058655c80cf041a03aa0a9c00d03c2281a076c207108503ae7108ad281cf017c04085650ace031c43981ff040a389a008c05f0389000e2b4856d0aca000c04082410ace07fc10181a1044a036c0108537030e01dc07680c907aa20b400881250ace09042b2808103fe08145238e28802300340928a06800714dc0c3807700062b2456f805f033e0b2c008800d02962852008cadf15e215b42b48567044228ec10480cf108607bc42585df0d6216d405a8495167636a459b83bf1651000e0738da901c6000c0a980eb0022018c34d40119b5200340088a1e81d70b2c29b818700ee15b42b485650ace08840b080eb0412033c42186d9108e11cc1b68ad1016a067c2f14161801a159c51e85c113e1054e16580e31b5200342b685690ace281c57b806308e63a540ed821d1556210c105869b1461000e0718da90a6e061c0068a0315aa2aec572806300be0f1c2398e950d3600345018da915ca038c03b8a2f019e02d42d985b50b721abc35886910b5617143368003032e12a424c8ae3085a2b72001c0cf00ee058c0a981db0006166c04441518b7202d2073c12501cd053e1de88d2829701146e6407180c601c2092c1e11d2903ae2b685690442159c5188a3f08e6210c2cd81db1d29039e29b818700ee00345008a191406281c02f80d7077a0b2c0cf80b50b6a1ac42e285df03de0814104820713e227fc03e804f1c4a036c4fa809901ce058c0a840e987a60322059c00d140228845098a3d024a287a047c43312e5010e2978539164d0046239800d0ace2bfc505400d808600340478010808700440068a29016638f4717814f001a00440e880b300fe090c03388410ace0c2c0c880c907b60a8c0218a75031a2bda059c011001a159c121830b054628a40218e53003a1d02006c0110aca159c0598083001a38ac0b0802d070a031c109400d8166020c02180a50162004400685650ace2a3c54980eb152208fc1858203051600bc074838481d700345498a8f002207a402180a50162167c00840b38166052c00840b3808602940588011001a016c2b28567151e2a4c05980810b7e08fc10182050616066472140b3801a010c05280b10022159c3a085911521010e00880b30086023e04781d0808702cc04185650ace010c0b0802d070a031c0754043816600440068a8f152608ac02181e8829f399405340b38166053c58080110ace090c185829903da04dc47641ed8022159c121830b05460a640068651027a165a0a7c0110166159c121830b05460a640068a95026e29b2059c0b30b26034c0068a92816700440598227029e38ac109414f801a2a3c1158a9281670044059814b9cf203ae7158213002102ce00882f9001a2a4c54e8a8f01660f241de85d1153d02ce0068a9d00f6004402d8567016a2abc2db874115221a8c12385d71ce20c2a008c00d00221bc454b856700fe3a1a00ec3db150d0046006805b0aca0044041801d00ce28a42b5808f01d60294059814f07ae129c251891b0702174c2158317063e0e1c7158a9b122612cc1a38a9f0c4636bc11d40eb8aca020c00685690ace052c54d8161005a03ac1c2414b8aca020c02d856703da08c40b08593005a03c41c2838307760f441c3814b016a01e403a87ee829716cc3578645029608ee1ac83e68463003402d8a9314da372455280d3079a02d42db86a30c4e3aac48d8317063e2a641aa8347085610cc2538aa283db003402d8e2b1526372455280d3079a02d42db86a30c4e3aac48d802d062e0c7c54c83551c3d03ae1e88514811f0f64543401d8022003402d801d014a02cc0a783d7094e246c2e9842b062e0c7c7158a991536244c01d850100d900760088083001a159c00e8a9b1c5607b200ec0110a6e010c2b280830a7614bc2b38539011e38ac0b082b5005a0e1400e83d107ae2a0c5658b451686111c1498585086623aa047c5370086003402d8aa515262a3c73383cd01a639f4047891b063e2a641aa849b1c8e00240e2408f801a2a941e68e67151e0f441eb83eb153e08ec3c84043801a016c1ec8ebd123600b418f8e1b15322a4c54d8dc900760d54069806d0b421abc2d980b5077e144454f40118086004451487410ace01fc0b080f11c560c04021801114521d042b3807f02c203c4715800d02ba28a411840118022023c71580eb031629fa075c011011e159c03f816101e238ac18080431c6a0044047836f01d60f1c1e48d9681d72bec2b3807f02c203c42c98e2b06ea01ec075437594ea04c4529436f8ace01fc0b080f11c5620bc2d240118086004451487410ace01fc0b080f11c561b9a118c23106de13641d0436f8262293a118c23115150046021800d1c6a20d47158011029e174c00e859c8023010c71a88350ace01fc0b080f1005614bc715853910f62c9c0218e35106a01fc715856702c203c431a80431c6a) (ReplayFast.packedGroup 6 0x1cea529c0250251293e2c6874494973234676816518712916028809c886b145c28e8434835306a40d5854293ff27fc17b809a94870f2418e84cf069d29066b1835f1add28fe0d081fa947b01240384a3b929216244a34a3780ca111251ac4bd099528c650c80c900fe3752517c38b07122f9a516cbef02722f5a515c0e301b62fb2510c47306e1287e1b1835f198d2876029811c8a0b13642824a19810208fc0644a15971213645c0483780ae00c2125c2ef09f2024c11040ed8452092c076883683e308a40ce820703e1284e13082f50509283e0be857a85bb0c1413482dc941712ec2644a098b4a19ca503c4bb1cad280e23e857a8f8b11f4210411f81e2057a08dc11f002e046a0b5ce0302d51efe3e287be940313bc2bd491f84f2147c2654343923e0e5219dc33b00360d0a4ffc0dd013927ee2eb827293f3098c6ea49f58a4e19d4263851d082527c62ae8446939716dc26f49c78806108a4d2c2ed0af525ce1768284924b16b42f249219c160bf2171c1f905c5247e2d6863c8c8f165c323491d8222109a48bc2e90af5244e0898286921704240b548fb8ba6083a476c60b0b9123ae0fc84e891ab07e416e48d384b60b5243dc1a103f921ce03d807910c91f162c487c490cb12f426f486387fe11ea430c05f0c562bac2be829b00120042423c07d1d89210e028809a906b2b3c3a4831f1b6d20be42286248fdf035406680d318610fb61a483ed00d91f8607180e88fbb033c1c6804101191e4662684cf18891e1623f815b002e026a3a0c04501351cbe07a81288de303d40af46e781e205bc0af46d981a201041c7808c8333130c0cc46b7890a15ea1d4c62d068d08ce17a8282816701e411982cb016506061d4818101351ace20184208d63182433284748d5f098414146a999e2133c67746a389e213b2350c06501911a7e25d84ca84470bdc27b82228d3b0c641a3469b8a1203220e2c06503891a5e10c83408d2b0a9c15085428d27091c6e1469189de13b2347c25b059d1a2624184228d07144c2bd467f805e0cfa33cc4ed098606fa33bc28b05920c2a338c4830af519be6e381be8cdb1664036421f8b1e17da10dc0c70615085e10f8577043505fe02780db042e05fc04c4669848e03222e6c5cd0b25197e06e83a7013918c6104822900f218bc00286308caf13cc110465184a2169a326c0e3032d0c860bf81810af5086619183210a85074610c81d0875b0eb42bd46458452092a320c22b0c7f033c01f820d0c5d18ee07183f88c6b033c71c85ed045639d2159c0cf0456066c1068dd90385053e0268179029d0aae1558535056518ce0e3892f069118c61148b1c8c5f01d4730462780be1aca311c05f10c90d36115834c879f018472341f3879e07ca30fc4871bbd18762428de08c37159c6f24619877e3a122ddc0750b7518560068a3c80db016c03641c380be070a046c075011907c603c81f082af01dc0ab434b80c20d2a1a4c0610691022603a808886e701ec1b9434780c20d1a1a7c061069d071e02f81c686e301ec1b8408b80ea022a0fac07903e90dde03d83768c131aa470346018d5219da2f5c6a30c11179e3578e8e8bc71abc34745df8d5e18ca2ecc61d0c29175e30e86008ba718742f545cf8c3a173a2e8c6710cd11736338865e8b8b19c432b45c38ce219022e0c6710c6116e633885cc8b6f1a5434445b58d2a18fa2d9c6950c5d16c634a86788b1f1adc2c745ad8d6e1a0a2d2c6b70cfd167e30d864c8b3b19bc349459b8d2219b22cbc6b10c3d148e35085228b271a7c29145918d3a148a2c7c6970a4515ae165818704660bfa29bc05f162d14be0408dec8a0302046f7437d81060df2050c07d0141027603e809c850f151c143437f81060dfa1c1c083070513a62b284e8839b019c0e642038102080a0fdc08103f507f604081fc83ff02040ff44ff81023672100c08104010b7e2b382de8847151421144ed8aca13b2097c065025d026e03e809a813301f404c409f80fa027a096c065025904ae032812a8853151421444258a8a1092210c5450841109e2a2842689d7159427544e78aca139a142c54705090a262a382888507151c14142e18ace0b8216ec56705b903f603f80fc82b701fc0ad415f80fe057a24dc5471b95125e0338d92892b003450f43eb801a28721d0c00d14310e160068a0e870300345044375801a281a1b7c00d14050db60068a00860300344ff423b801a27e2118c00d13e907be00689f083db00344fd41d5801a282a0e8c2170af507161238e2c815f01940574199898200c20b0c6950bcd053e06d807d013602640a784f902a70bbc10e414f81b601f404d8099032e13e410b8d9a82530194094412585e613e410e40ed9cba177a075c66f0c3102d62bc8314803b186c31d40039d2a000c715800d003a28545878af1150207540ed853700ba2b2455982930336070c2ec866f0b6238f44208a3b02c601d4067820d007e022200ec1e1001a282c03d884102de058c71e8e2b001a281c4fc87e113e227d4116805d031600f400e80890b5a1ac42da814f016a28641e38da9143d0076006820504122bec5014003801a000c00e81d913f50076001800d01d6000c0ec81250596000c514856d02a60074397800d140e15b42b4856713fe0874076401d801a007451e4153801a15a45108dbb033104960018a29001a))) (q (q (ReplayFast.packedGroup 6 0x8c00985450682296a1b9c0c501720fe428887eb153e326464280d3073e0dcc649839b0e750dce0338c77099e08e41e6806518b6031405c83f9070e1fac0618059003e008403d831d06e6135c26c8c7d03fa08141748e290af60614243815b18d10e7e0338c771932133c11c83cd070e030c010839f19260c741b984d709b2080c63e439f80ce31dc64280d3193208e41c380c300420e6c1cf868317ce0bbc0fd8c7d0412214440685ba953f0e8c4fd868295330d546b04a9789f2025c1dc4a9383621332545c023002613d419f4a8394ea2ec21f6c00f000a0fb253fc4bb098d29d61ac835f1ab929b6011801306812986033806306ae0d8c5cb4a59843e09ca529c73d098d1d5e2c98a0a8eab1d5c3c0846b0ea91d5e22a84590ead293e032806317a62e1c2188bc893f702e4404c2f1032d1fae06280b909ea0fe23e9c3a30af51ebe2bd8485090e0cf23d5c5570b9a384a1e7c3cf00211e9629e854103591e7e17482de8f330c641a983468f2f066c3c6c23900211dde24284208ee30f94336c66d0c91188600d8023005200bc6ca842486e30ef41c48371066a188431b45f3848617ca3b1c0bd0176143231cc31f06f90dce1b985030b3a18e23a8c2eb1b3d055e23981568e8b01740c686f4864f0c9c2a1474387b21384193837e8e1716dc33342dd85ca0b72356c5d70d5a158a363c6c70206041c40446c78fd6041445246c18e161b0408386c68e170414081870a8e77159c172857a8e5b100c38ac55d0a8509de19884190caa19642d885d70996147c13b47038662146e25e84c68a33146428d8a788ddf0cbc26343918976131c1c886eb8b8619ea36dc55d08791b2625e86730b5a136a362c4bd0992164e4fd867c851f01f404081d78372085a05fc0bf0d921d3205fc6db03261b142c981d70df61b3c35f8a53017e01f403f876d010e1e5c0a48bf518160a3c1858c0c8db7164c3e946d785da0a0a369c6d317fe0e245fd46d387160e3466246c58e6e164e2c9873a8d7f11fc527459394a62a2c0eb87030b1a1afc2c986d30b121b1423e87ae8d8b16243d78589017e01f4013807f149e1dc404386d70db51afe54581d70e0616342c986c50da616243d781d714a6162452787990ee2052405f807d004e01fc35f46db839a1b6a372c08300fa00a400a84f10ea11b6e6058bf50522301236bc1490f311afe04386bf17ea0a440e68c048d8b15e4362459383261cb436d81930eee1cb412f854f0106020415e84670dae15d424387630f1a0ffc2c987a503d60dac6a1459381060204276879f09720ccc2c985c508251b5e0c9877708ce1cb415e82f100fa009400a807f030604742a386d7010207ac6a346e38b8a164a36dc19305e201f403f8545090a060c08982bd0e2a005404080270f3e06fc0d88cfb03d61b5e2bd84ef0f491b5624383b48d8b075c05f830b06291afe041807d0052005403f8c0b19d60e3419e8ce883af294c3d581d70db61cac36b82c70daa097c15b86bf0dc61d142338a7e8d7f1d0c37582c70daa01fc35f86c50206052462981230dca163438986ee8e0716243814a4f89ea2a4a3a8c341076d1d161ff86ea8e87064c530473f89921cf62d885fc8db7075c36d872b85de1ca603e808114d91c1e12c810304e91c1612c82748d8b009400a82c7022d075e3d58a5303ae1b1439446c98b121d42362c54f056e020c012801501020b1c38382590d92045c362810304ea17dc2ff865b0b8a16343a287050e7a1d0c389873f08b6048c200843718aa317c2398aa28e2711f44e3470588ce10541ff87428d93064c52741d78f56294c364819314b20b1c188870500fa0204389872b03ae29d41068bf70526305a53accb305263472395c07d010234fc1068c208e270b1c188870501021c4c0eb8a828e27081400a8027037d1c16102807d002a009c38282cb153e06fc54b4705840a005401387128d930b1c10287ab14a6005401383110da61b243828713953206fc53a4705804a005408b807d02920b2c3898be50412320a364c311004a005408b808100fe1b24382810318c6052439546c9804a005408b807d010201fc553814915421c4c5ef820d0d911c4e08187128d931b2463d8c6d0526073c6394aa7980e329c6708ce30526083466d81cf19a92a8e03e807f17b208246324aa180fa020460e816518f12a7e1058207185d2a6603e807f0416081c6044a97982608246804a93810601f41f983b4951b12f42644a8b817e020c1858002950733f4654829319e929c625e81eb09b929a61b584748e1f118470446c994d20c4462c46c38d860414081870e8d871b0c08386c894d331541658c52852b156c14a47ab8e9a29a43d58a710d9d1eae39b825f00fa020417887ab14da1bea3d5c2f1056e020c03e8025002a01fc16387210622064c00187ab1506060c080811d04ea15142fe857b0b6e1e5c27a84ef0f6e1db43e48a89897a07ac543c36b09bd2a0e242877f0f2e2a061ff846114ff041c53cc41504ea29ce2eb865894d30b1c3908a6914e61bec53a81b10f6d29d603e808100fe300c66a820919ad29a616387210e6e0adc0d78a69144d29ce03e8081042d29c60a487968fa71eac2c587d294db13dc1104a6b8b6e1842534c2fb0fa5298e2d884c694c3163437746d38b121b4a4d2c5471349297e247847694b31634396473b8b12) (ReplayFast.packedGroup 6 0xfec23d87108f07150415843ed81ba027a1e7c3ed079d1e061998a348eab11f421147418aae15342a989ea828305045b146c192ce0cbc4c046bd93320ccc4bf4647833608dc0e1462581b21d02297c7d90fbe0ccc3ed44af86160b946ea4457834e14ba217c4f109820dec273439f83f208721b9c05101310d965b7813718c10b5e1ae838f008203441df831905ae1e643128aeb0b2e192419a846107c90b5e1ae838f008203442278455066a191c1f2423b88b626420c0c04b00e100de267878c801b031405c806700ca018c00682d708ae0e7c11d836506b600dc1aa83591962331c6678181180232e4066837307f214441c38cd3099e0774655808d101a1e5a1b9c39f05ae115c1b2835b00ca0d546638a8b06e62a14031823b15410d960328063047627dc5c2835316fa2a2c257842f06ca2a8a352c483084d188e0b8809a8b770ffc20945b380ea01ec60d439f801a04c41cf442f818a01942518444873f003409a806314360fac22b82d7001a10bc5e08351179e0404189839f018a02e41fc87eb1b3e065a217c06314360fac05c8023002610bc0cb89fb15161eba217c00d0202115c21780c506e612dc53689c7094d10be0318a1b07d62a2c21784af86e62a82217ca8b018a02e42174457801a018c22b8131026a2ed222bc2d700ca018c5bd835b197910be3e983f8874f06fc0f142d7801a0b5c0988065027e332a0c0ca610172004c0c08683074e27fa1cfc4b50852064c16386c085af018c0068bc700c6019409a8b7e82e7007c0b982d702bd0dce011801308fa2aca1b2c45108ae1e9a13fc4830806109a046c20d011905fe145862280b3066c0e140438a8214d4223402180422ec41b08d5c80430d6c1a98bae801b0034011801f0026008423f848108fa0cf4021811902fd010e00f80130232018c0218b6b06c23242021c35b06a62da2010c021001a010c2458a37018a02e41fc83a300b21d540bfc06316de32741aa8c9680b301640064021801a16cc0108059817205f40cb4021803e004c240847d02310036021848b146e019c0328063001a0d942d9802100b20f2c0bf8bad179e2e145cd80d7045610cc35e81dd0e8a2e442be819b03860a4c1888bb882ff122c51b84b70ea90166031848b146e01945e28bc716fe12ac21784b70f0100861b2806500422aec352848b1aaa07741cf84b70f3500861b2848b06b60d646ac81dd1a3212dc54f400d80b21eb4006802106aa0d6c55e817f1556325a0bfc35b06aa2af400687ce80b3010c3d6802100b20034032817f14fa332c62e836104fe12bc660417f8f5a0084006813902fd0166006848b146e1d5402c817f993a2cbc3e74059891628dc3aa800d06aa2af4341827f06e500863d68043091628dc03280210a2201641ad8cbb085e2a8a02cc48b146e019c0328d67197a34b46ba8433099e1e0a010c7ad001a010c2458a3700ce019403180590046004c5588c8d1ace32f46968d4d07960d54527818d086608ac0698d630d7a179c0f185ab02fe008419f8c39040a0e1c2dd4ab180ca0d6c09c8cba8f5b010c2458a3700c61eb45d88bb5085a0d4c5d78aa30046004c1f9833e8f5b2ac413f80c5004614443d68683123607a40014ab180c608c45b58b6713e62dbc1a98b6915572a2c5504aa38f0211a43c44aa1862615ea2d9caa1156216ca550c06315422daa527c36506aa0d6c55e8d63095f2a2c6d6436595560d941ad83591add0d966b3828186c63592021c3650ee6010c527835906aa0d6c1408ab71b0212bc6bf42818086293c1ad835906ca1dcc551828104fe35ba140c3650ee6010c5278aa306b60a02561c19f0c4d0a06259827f1ae500860098021050206fa55cc1b104f61cf42664aa386aa0d6c55e8ab915452af65308b2095730d6c1aa800d0af62a2c2598d8095470d6c1aa8359001a2cfc55c8d7e949f0d943b9804300ca293c5518abb86c604e46644aa3801a359c6c18b2f06be2b0c6bd4a4f8ee60d9402184b3001a361c6b48b3106c20d8c6be8d85149e1f3e13f868280871dcc1b280630f9e010c5518aab157a2f1c5e2835d1776018c55b8a1115752af655580630f9e010c55e8a1b179e0d445e08ac3956e2aea55ecaab00c61f3c021835706a62efc55b8063142e2aee13f8ab9951615ea13fc01f002609fc0bd8116956f008c009841f156711fc19e4aab80c62ec45da835717652a8e3b984b30f9d010e06280650085298601180130a8a0d02527c02300260e8c20f833c8f9f018c5e98a4f146e11bc3c447ad803e004c2a3854502391e865e5838d16bd10d621a84d08f3702e40cb816302f2190462347738f9e1e9c2c487ac8d4b019c69b8a611a690e7e68b83631a290d961cf806316d60d942d9cc9b06c632721b2c39f193e12cc3e7839f07be018c5b580c501721e9c1fc879b0f420d941b0846308ae32443b987810746271a1b2c7a70a96158c35586a50b66196c1b2832b06621dcc241842707f6100c7098780873f2a8c1aa8aab15620e7c031823106e52ac61ad8aaf86b2328a555caa306b60d6465284b319452a8e3e7806316e22a8c550806300ce2d942888b73099e1e82551c06315452a9e2b1858f0d492a8e2598aa196de0d5c5b647cf8b1a1f3a54fc0671a7208ac05c819702c605e431f8c4e8f9f162c3e747d393f61f4a52dc483138d214627c8dd0873f)) (q (ReplayFast.packedGroup 6 0x15741628a4e8cbb17e432e4adf809a026256ec4f70f7d1ebe24787ae95b326fc56bc58b13a12b56249848f13592b4e6ea82df047e07f2568c54509ea120c39d49ab892626aa565c25915930ae41394ab38bf6180413c8ab309952b1e2c487f2958b015419f4abd87e602146db4abb8656108255bca6114692ace1958101084d25064ef894113ad2ac627b8514946f0ff44d345b58b6a16dc3c08a3707292aae2c689d4954b041c20a47518ace1d42193c3270fe52a8e4b689f58b1625723ecc4ff0fb11fae19989f48e631cc42c487ea953f11fc25b4a9d810e05b254dc33115092a5e06d80989523041420a4a8f8e022b3a545c1e510c909de15c846504ed2a1608488191469106620c867a94fb228c2c488a094db09641394a618e7a09ea3efc5b30fbd293e22b870c948312f439f4a37841621924ffc3950dd6132a4fdc3df09f61452050c04f0141164e2c98780939f096415d8272864f16243f84325864a0c9a4e5c8870b1621d24d1c5ff12cf16e40b34941897e13f426d4925810e0e5227fc58d09fd24762c488c4922f06c4043820e8b6716342d948fb92f2162c4c248d393ca162c4e948cd85ca09a418282de90c3013c04d481b8e7a09e240cc67b0cfa175c2e2880d84f2148420b40dd81ba026a20cc5c5083117962f2858b0b1a2682263c333098d1fae2c589da8fbf209c2c588188fb3233c2c588be8fa70dfc380c3d10e011f3e0a284788cc3198443147bf8ace245a3d8c2ef04491ebe24889a28f3b120c19c891c8f371a1c300851a82bb273c0a4815c8dbb11fc36e4793818e1d223c8c02d003604723c7c5b710c91e3608082748f17382c3474785882e1dee2e2867a8ef30f641208203005e1d223b8c53d0a6210f23b3c6a70bf2149c13a85210829114e22984691281104e1ff88631bfe104a3b2c40b024e27c23adca4117691986330890a8e5b272c333471b8a5a1e7a384c3ef0e030f6428a46f38b16163449b46e591a6382c74146e1866237aa36fc2bb0e091b761f984b68d533a34466463d8212059a318c9d50b12274a317c45d08be25820d3c1a7047a080a224c45d08be11244a84619837608922f2c9910b12264a2d9c589103513fe2c488c0873f15242a7888c872703543b840b3830e02ca1c8c0cf0c5d0dc618d8370869b0cbc1c8434381ae094a0f9c0cf0c61055e069834c811b13cc1cf403f807e0232062c18902ad02b62a2872c815712043c240a9831e07ca051c487152d01ce23f86e4804701dc03d8a9d153601e45488a29151e3af43b38aa4801715940618065004603143a480670426000a004c23d09fd0006277834300ee01d403d8001181e01e4613878b18961c2427b8009018e07f40ff81a105b6305461d850f001500263c58343000201d403d87090bca1b7c039800907be0e4c370863c80e701d403c807b184e13dc22b86a8801731342c287bb03621c02004c07500f63124622807500f201ec61384f708ae16cc38480a3001602b405480ab001230540d081fd037e0904024879116ba218430c40098b6613dc03d80750dba2d74031879b00ea01ec03c8c2700e61e72000c70909ee0d0c36f838701460024000807500f21bcc3ad871b07a20f646148c2b184a1d9460881df16aa0d6403685a11c7200dc0e98c168ecb01d403c8c2900ee301c36e8b5503c2307c138816f17bd1b761ac86dc8e370d0c03c80750aea1c2436f838709ee1d6c2bb856f0ad20dfc017801b063e06fc6118c2518221a0c03a80790e3630a23adcacf018e07f401783828e370d4436ec75b03621b72379c7090f1613dc2f2807700f601d403c87bf097e137c34685cf0ba605a438d85890d991bb626783ce86871c243c586ed01b60d0a370c07700f601e46fe85ad10e6137c3c7851d08f50d0e2f284f70dbe15dc2ba8387013e01dc03d8079068605c46724343870e027400c81fd040208fc1c3809f013a013c02686e1148a0d0c213854102e20b7a370c07700f605c466c434380f601d403c87bf097e1b841a184de8ddb1c2406d86df070e13dc3c9809c8dc31b843ad832d0ef11b860d886e08bcb1b7c2ba807b00ea01e437987b10362083c2f285e91bfa170c1ca839306560ccc1ef877b0f1a1bb421084030ec91eb603b807911a51e4e00d83828f1b15d425b478b8e1201dc03d807500f2122c3c586f30f6206c410785e51bfa11e43c9478b8e121e2c3c684f700f601e403a8c2701b601e403d8075184e01dc67286df070e05c404f478d8f161c2427b84570f1a1aa605d81fd003201ec03a86a90b66143c3cdc7910f7d1aa636f838700ee01ec050817119be143c35487be8f1b1c2427b878b0f1a1e6a3d1c3db0f3b0904064479b80ea01ec03c850f0f7e313425f84fd09be1a342e9871a8f1b1b7c1c3809f013a00640fe80c71cd11e2e38486df070e1e1e1eb8ace8eeb036c04e4767899e1efa379c4f70de51b8619986e08ecb01ec3c38d910f251c6e03a80790e021eec38bc1b1041d1bb636f857500f601d403c87a309e61bb43ce81b1041e17942f48dfd0b860e5419583330eea108403b807b07f611ec3c546df8dbe13d43b246df89ea1b7a388c873036223ec34646df89ee01d403c86df09de06c43b3820f124a21ca386c26905591c2638b84ef0e3621cc3438601097a13d438484c70d1617442ba807700f60cac199870d0842) (ReplayFast.packedGroup 6 0x1d963b28e0f0159197e028865e934f09b401849a187a60fe24c8c491134d261e4c38afd1321264e49984fd1261262e089828891d31574205826d0a85117620084931c25114e22e88e908a51b5604b86d493131b6c2ae89418a820ab222ec96d134211744ef48e988c6117c4af475f8b121d7a473c4f30aca15ea291c5490a45234612d825911a102ce0cf80b2911b152c4db4835890215ea3e7c3070191113e3e78465089d1f3e4c584591291113e227895286f31f3c232844f12a10b366e0883506f20b3240dc46708de21321cec39d0af51f3e4c48459128d1e9e15e888c8f1f04a422147818aa226d2396c87f0362231a385ccfb1a161364682468787e20fdc51844db897a136a283c3d90a0d199e006875c8cbb1a9c2b1465384b22c32318c5b50505114619984508b9b064c0ac4553961e0842291c5530aaa23a226fc4bd0362096458e4451866224f2224c3ff0802262212bc70b1b3105660ac86310b1a234c0acc7310a461124242845102b209a412b854109be162443b88f503620aec33345938cba09ca291c449090a12f4228815904c6095c2a08875117e06c4559868715a225e44df836b1281112626f844908a20564134852d04ae16242f2887711ea2c940d882bb0b2625ea26fc15904c61f62228c4510e61115e0d8881b146911462c684510892056413482631575114625e815904d2095c22b883910d221c42ad845088af056412b826304d212f4224854108ae12140d88ab30cca162c56c89bb1b222b441b588fa88af222c459855b1176114624684010b9905663988159090a194c22884bd08ae16242918403160a21dc15f8ad103622bbc4bd868706d6137c0f282dd11ea0964333cb1f04e5148e22b8589097a11440ac86670a4621da333c2dd119a07940a289af160a2b44200897b06d61cb46cc45238ca606c422b84bd08a2239c2c489af160a23d42008a5888af12f40ac84850ca611441758875137e06c422b840313be2b444bc836b0a462acc12c8a4f11e5148e332868709be136c0f2857f0f9e375222bc65308a221d40d889bf097a26b4200852311e6156c22b452388a205644df89ad08020b7446681e5028a277c56a8ad108ee25e4333836b0f1d115e12c85230bae2b220acc73108920564209c4670bc9056625e84490ca611440ac82eb0b121794582841310ee2c941ff81b10a4a115c52788f50a9e2a9a22bc449135e153452c88f505ba115c57046538ca616243d384510f0223023d3c65308a20bac4c988c10a8e2c942338412866f0cdc213465388a222fc22882eb0892044c14384850f4e2bc432944518b1a11442248a5f149e2aee2c58403090a241446789ed110e096415c84bd036209cc2fe85b11576132a577c6010bf609ec13981010a3e2c4c2134a5f85d6297c56bc3050f95297e2c58ad708a205641758a5f119e05144dd88a90cca27b420084bd162e241252fc61b1baa12844dd88cf13da221c4828457091a100425e81b104b2156c0968cf90a4632b42eb829104e51146228878185d6044c16382848ca706f40db8d95084516d60db81bd006111462c6844991a6179422485b513be276c43a88bf097a06c43c0826911e6114432947818b6a21d422488bf0362276c25e89df0bca0564228865311e623340a28b0b05ba115c577465384b2155429185d7020e09e22dac9cb0bca11242da852d0fb21cc40d88b2511f60ccc3c0867b0cfa17142eb8107101916d62f2844902b21f64398858b03622b642da8905119a051458a88fb0ca6297a58ac2dd08ae2c94577c525149e2b822dacad908921f6454085e48893179417585470e62272c25e8b15164a25e41998b0506d611240a285b515dd2c5613187310a8e1794175858b13a22c9458a898496172c944bc8aef0ca72c2c3c045df89ea0ee22dac6650cce18042da444984c611444ed8dd50c36079414384df02021a1c32984488b57177c2d5479b8f362c42553c25905762a9a52cc25905762962593c1b110d12c9627a8750963f17f42d88abb14692bde57b85f6843f087c13c49dd8dfa1e02209c41313b91dee3bd878094f3041c2328a788cbb1cf451a443784ea197421b449982a2166c24c4413938225ec209899282b30bac0158158963b163c3398a8c8a0f020c2834b1b84b20ae40838274962f09642ad86088b9b17346f94b1588c2104a589c32b09952c4625e84dc841f06c4549820f161f174c33e4b0d83621b12545c70b09b52a0612c82b9150116ee0d88a6c88270dac19985bb082619540a285b715163752585cdfd0ce52c2619985bb160f1dec2664b059382162456c4b0184b20ffc53c4aff809a047257ec46b128d2bee07c812c95f30da419583ae95ef37f423b47758eea2bd602881828e1f041c3874aef92f211444df8d9913b51dd63ba818294bf297c431898506d627b252fc3ff14bd261e230846512b9114e4c98469129110fe057843e88a326fc1ff89908893105c4c8423b847611242298450847708ec57a8aee847708ec4c34af5889a118c4a64af387ea0ed2578c07f004e2b4a577c95d089626b2228c98908a2251a576c5490a9e152c47f48af915e22f424688b4915f124424788ae82b305645694ae788b611bc4a64ae580fe01f40c148e78a9a153c4734ae38eba1ccc15c800c8f1b0fec290878d084d2b86182826902560ad2527c30505ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc1268bdf0482020406f806312822fb466080c8849b077c5ed82070499336e14580df17ba2f8c1488bd70252005c0384cd997ae0a8c5f24797885610cc3cb4cd798fa2d4214cc29917c62f5c09d8bee99ab135c1014ad58b122b52664c3bf17d120de10c8836998f050c5f74cc1833608ac06b83db07b22fc45f5807b077e018464d8cc70c562bac2be829b038606340c4828b17ae1cbc5ec4c7d99362f8406b803900da16844358c5d17e60f6c1ec8bf117d610b45c04797825a2f5a074c3cb01d22fc2024cdcd01be06045f3843100922f6c6608c7d099e18ac2be8796998f10c45c04cc183b22f72218c42b086233045eb443188622fba660c12b002e3732659c0d500d932b6103824e885b10b45f74ac380f22b0a655c4cf079a2bac43783491953003c01b4ca7993e32860ef8b50993f035c11c83590dd903a61e283bf17d62fb404180e898bb2f8411780d706b21bb45ee81d317b600e462e806c99370d5c5f74c9996a232161ad8bee990704a407a8bd9030e0c445f24c7d899e0c641e6834e924324840bb4c7b98f62f041ac8d7e98f70d441aa8bce930f104c4c34c61939620ae2c487db8b1a21da3eac82b0fb6041c3ea482b820604144154a8b88022a2a517ca2f192919b63368ca1071a2fb2336c38f07122faa1dec0d50cda0ef252ecc61167d0ef61c483bc8a0b2cbc6278a5c846b08d4282480b896a18ea3f6c80b020e1fb2637c107020a1fca5cec53f09c612ba07dc0fb02bd03860708b628ec3052470047598eb2162c3b04b8f934a0bc408d4ae5890a2b92548c3ff15212c7e3958b1f02b214fc5c6422380fa02041114b7780fa020432b4a8b86d62a2c23a420b841608246374b1f85ca2c7a5abc4f91b450a3e173828f017d0e5e043839696ab01f40408b5396aa2ddc5a9820716ad2dde104820b171d285650a8b76971b020c040869093f3150429a843c85c30b9417042e7810201fc17389f896ab2d545c6820d173931de2c4889c98e7037c51e41c18382078a634c30b0486078a631c72b017d31861ac8b2e98bf08ac1294c5d9cc6094a375c3970dd61332629c58b1209147e28f8272989f313c083846718a5313e2a285e50326313a62dc5891291313e627854708ce041c08287f0989f15142a38c4f18b6040c237889498b7313c2a28c5988de1ffa62ac0930449263e1c583928c5f265431789d288d3118c234494592b618bc4a2446988d2263a629c54708ca226a627c5450a8e22ac081880e989b203c08387f09897162c4f5419d81ae0672624c25b03d60b52622c2c70629024604882248d6f151417b86b68cff006433f4c3b86be354a618c05b00ba01845bf40d98aea15e41104045808a0362617c91b063e000a615c71308fa30a602a8420984f0bec12f82ce984b12142134941810209045a049098a662502376c3cd0dd9241e0f5890706d62422611c241040528ee1a98a3a98431edc37d81b10e41307e0158116983b00a419f4089806a022260dc3d70c7119161048644982f21040f64c07802e305a168c25f05a1165603c8077180d0676117859481db067410380ec982f00b419f4c1580f208a41038e288cbf08a412943ad80a2197c04c809d07420bc41d64c1381ea04aa313c00f0c4d30461778314981b052c0f1415389ee054a605c0ef0259302617287cf06293016084870497ef034c328806c87cf2fdc42c43bd877a0f9a601c057037d2ffe080875497f7044c5094bf78b12216a5fac30906292f26380850909cd2ee61618e108d5f0b0c3574b9781ae0f047144b65897a16c42db8b6509912e4602b8b0497131f8421e45f580b63aa22cfc59f0be903a6070806301d12e1e040823d01912e061e2831d068d06ae0ff81fb0356139a5b9c30f0af52dc6069806c96db081404448a9829222a25b5c4851be10ac603380650a7e14c41584b6984c237725b2cb11035e079410e4a0f8136089246ac2e911a923ae27988ea868708bc1a1477989ca1de2046c2e9011900fe067803e86cb0b9c1b2492f81de04aa1d9c2f1141d0ec61d985750761191e1468646838f133c521892f038d2d8e023807096bf0bcc0dc8282969f10040a48476969b042417e4b4585e615ea19ec05506792d0e13382849683038c7164b3d9c2e37ec17e4b3b87fe041420a8e031c2d2cde0998c8d176a04c465e46419a9a342461c86411a592cd60938442966714d422140d981b20272227c1eb0d1d0abe29f8531055d06b60e481ac86f30de42c4844e8f0315243c04b2d87fe105a1fcc3d107f1047602a811c93232b544c889be96531024194488d8e8222324b7c46d12dd07be2858514814f0dd405381ee906b159c1758834964b0d144dd4b1f80fe02046ea4b1d982a340c1048cfe962f34f467d820d183d2c566a38d4d041230e2582c08316092c4e1e984a4961f07ac16745bf9a1230e41068d4c814f16fc053820906dd0d96131828482670d9409e813317092c2e25186da960b0c7c0184afd848e0c2a578c3ef0a292b9e11f820295c3232c418491b9236000a564c12b05611e063a0878094bf297c443471584c21c5251bcbd31a92356c0ab8d3a8893112451b898c957711b45734ab3856203e42a14aa79a9a34241038d469197223c0f588ca94bf27b40f5893694b313b428581fa949f042c0184a3184ca099c01849a784d6269a4dbc7630a29) (q (ReplayFast.packedGroup 6 0x1245a881d300da2f6c2d3820704a1063603382ff17da396c5f5815197d20bfc5f68067031a2fc41e98b8717be14445f984d90a222fcc1e98be100922d446428151049906360248b51190a0f1403d82ff17da2f842cd804916a214445f9822f031a25042fa418d803a063c0c6812917ad0bfe5f48be103a62f6c0248b51007208dc2d38e550b360c0c17f8bde860708a465642ff80ce01245a88c7d170d0b2e01d835f07790aa60248c988533320c5f1423786b232ca062cbe917ba03145ed823717e6327c21840c58456018434e83bb003a329c5f983d907b62fac5f8807b063a326c14c86f50bce0a6c2be85a115d60d1c3cb828b018a328214cc01d031a2f5c024842d16a22e04315862d0afa16a40bf80c4846f330466b418f831a063c66c41f18072032c03641c5845600742cc886f01ca28b40bfc28b0251054601c822f0b361bb40368bdd0b42019c2ee822f03e21bb45ef8b8717b903b662e8be8803b007421840eb89ca308a00ec01d14590316062806c81cb2dc4062c005038502ce0248628803b2fa400e80c517e609145ee80b304822f7c5f0824717ca14dc1468be301ea2f64165859b03ba03b45ed40b3803a03145f9824517ba017c07a8bd9048e2f941208bdf0596067c5f0859b0166031c03b8299005a1754437886d053607d41e284d701c903160628be081cb1d245f540c5818a2f7407a8bd9003a090c5f2823d17be0b2c2cd80ed0499031617f859b086202cc02f80f517b201dc14c829b17d2321465540b3803a02ec07a8bd90532007c01280a50312061c5f88be50d2601241218bf316a22f745f480a9990a1bb200ecbe901522fcc012801f003a03240758bdd0532032c0248a2b19361bb45a840a9804a007c00e80c9019602a45f280eb17ba017c07a8bd900ee03e407b8299144a288c0a884d701662fac062834f0a86138c5ce8bdf0516067c29b85d510de21b456d829b03ea05342c240c5803a288c51280f501ee03e40548be502a202cc5f58025003e03240658bd905320394153830b05922f8412985ef1c6603142538bf08167138427280b30a85054600e80a914722f92059c2a7095d00765f4817f17da03ac5ee80b3003a2f7c1dd80a917ca017c07a8bd900ee0a6407281c517e60f6c1ec8bf117d606240a886f50b8e15f406286770a6d07160cf83bb01ea2f6414c8037099e176c561862d031208dc5f8831d07ae2faa0bfc0b3003a2f7c1dd80bd01522f940758bdd01ea2f6414c8025038a0f4c5f48bf317e2133c0c48ac28167012466a8b50803b0eec0758bdd01ea2f6414c801d03122fc41ed83d300922fcc5f48bed16a2133c64d83ce803b0eec0758bdd00be03d45ec80770532054437a829b0b7a171c2be8aeb003a02cc5f9817f07a22fa45f684cf195208de1dd8c9b069105fe07a8bd900ee0a641dd80eb17ba017c0a885c70b7a00740598bf305362bac05e80e5002e00ac5f5817f04060b240628bf107a62fa45f684cf14f601c45a8417f97e60eec03b829900be1bd42ce84d717d2133c28140b38776039401583db07b22fa45f88beb08e6031418e8798815303ac5ee805f01ea2f6403b80f70532039401582f9030e02a40bf83030b8e02cc1dd83db07b216f45f48bf117d6007423980c5063a0b2c11b8376816702a4154817f01ea2f640758bdd01ee03e4012801f01920d3c286805f144a288c26b84a70a86138c05944a78876129a154c0a902fe03d45ec80770532061c0758bdd00be00b407b80f9004a007c064834f0b7a007418185c705f203940158bf10ad62fac23980c505962f7c154858589ae0ddc18e8be88ad72f643a4805f09ae1394059c0b317bd0d3e1a78bf107962fa21a7ca2514462fa41df8bed069e0f145f5434f87ea0fdc3a1854308761292181c0a902fe03d45ec818701d62f7402f80770532054466480a901ea2f640c38077053203ac5ee805f02fe0544012801f077633820bfc01f004a032c34e80c907aa2fb2054c0f517b203ac5ee801f004a2fcc0bf80cb0d3a03245f683d307a22fa45f88beb08e610b4054423789ae0aa45ef40a9948608dc054417f97e603d45ec818701d62f7402f807705320bfc14d8aeb02fe10ac5f484cf0c4e0d3a0bfc2ff17d204bc0758bdd099e03d45ec80770532061c0bf42ff879a2fa2154c2030f3e07f2075cbe919b60a8c5f2812701ea2f6400f802501d6032c34e80c917da0f441ea83d317d62fcc5f884730b0a10b44d440eb97d2018407a8bd919b60a8c5f2818701ee03e45128a230552150c145807705320c0c5f98b4117da0efc37a80eb030e0a64015856b05fe2f7c16484e318452d0607a8bd919b60a2c1518be517d20c0c5f9801f004a2d02181c061030e01dc14c801f004a0f3437a80eb19be0c0c670ca2b01910c0e5f6818705320f4c1818bf099bf076462e8b5099b700ac0e64cd581a62f823ccc3770592335214cc22700561e640e6879917c208b45f282a30531250601c824c8f332f741158be08d3b0354218464786a21a720d4c1a9040518a65168b508b37034c218c04916a109360e98bda846f166c31440e988fa109a02ccdd70a6d01265f4804917ca076411b8bdc80932fbc0f081d903be2f745ed8cdb17c208ac02c85db0c5a01245f9824701d210c406f879903022f9a11bc1df17b607845f1864710de17c45f082370092) (ReplayFast.packedGroup 6 0x4c08b801080cf019400682b700ce0ac41a9800b0b3a1e220c7c00d0016162439c82bf0e46064c5b4818f0a8e0bb400386d10f8606bc37f87b9044e0404505876f0cf61d7e04385b902d91d7603380630f3d1c76571871c8ccf1d7c3ae400d801a1d7c33344378246096421b46018c02172a3d1c2f7012e13e4112479f8372078a3ccc11305ea30942a082848f130194031875d0f121ef422c8345178e04dc66540b989ee02e202ac05515e90316339867d0c16174c2eb80c48ec310043b047978b1224a23c1c48508511d462c48aaa86070c0c452832d113d1c264578709116d06761e1819c81af1d4461b80d718591d4606780d11a951d2643a858910ed003e0078cb88e8701d403d8c0e8da7162c4f2400f9aaa354c6ad8d571ab2339c1c4800e86931b4c1a48bfd071e333238ac08f07b223aa36cc3f70a29176e2ed882f0db10b6604087a281f70b6407d46ed819a1bb2384c8c1092622c237ec9ab13a91bd6247848d12a519c62a286708413001463f8209190d113645a844d1159082e10580048ddf0afc41946d590720ae4418404f809e2a5a179c2f303720a2235dc543050a03cc41b445588562aec22a895c8d6f0ccc20c84c68d5f2aec4a8846b13590dce1da8373075d1ab60fb84bb0df907de25d86ee835b07dc26181ac8d4b0d142ab85770ce619ec2d285c1085a27ec6c7462b8c5617fa34ec6ad05f91a6e00a8c1c8d33119c62c44639022118c402467798de204408188ac8c8f009408b4645823616f408b463d824e03fa31bcb4d1bf618f2319c1b5037600c2316c4030f8918ae2dc8e168c53313408281031155189e233896e842f069c10b4623980e109a30cca7304f106a629a852d0a7615040d446178b1626ea28fc5230ab624121e4c99113a10f1e1e3851e846b0f2411a45e1819e19122eec4ef1791176e1df8646866f120c19b40a79c5e029a2eac193163d171e27b87b0852705e4149459580ea16522dec403185516a623e84288b4f09b455945a189de29620e3c239038d16762a3871483df13bc0f745498a9222322cdc4f50e1112464a58959092225522ccc0db1085161606d86228afb014c7064089841202222b5c24109ca21ea1e6c23907990d4e299878281db03b463d835b06ae0d4c5df40ed81da15ac1b0835d178915ae6bc8363177503b60768d7a8aa72a0c6b2453f88fa12da218c4bb089a10c2298c4f70d6d147e0ac84f90ea110c62188de88a07097c14a44dd880610f2257c4f90f7d129e19d8c96886b1514501443194c61952216c4bb09a103b60768d8287af132439e83d0879b0f34267863287a7110c077878e87a3096c13c43cf94c2282a1e5c1e30487090c0e643c789e21d421e2c2fb10910ef612f8698875306c433a85f90a3e13221ccc32b0202115a1bbc17f098a37d400c8116869f155c32d85a508690d2e5df838b17790d263698cc2863b0064015811886072264449833311290bfe3f681050206229a167c0db013d0b0e3a483b085530f441be429d878e288214dc4dd14d60b3a06ec04d01b90a66078815a8527036c146c04d013509462c6897a849b26444ef402f805e07ec1008241085d08f62a984c8844f13d46cd420789ee18620f8c56514010716285869a83870ce4352419f85da2da40298bb8831f0bcc0dc86ae831b0b0c18a417f805a006c08b417381060f5c06441658aee0c520a8cb370022054462b813f16f5054609c813516cd05366e784a4828307ac58b4133845e18fa076cc7b06be2f1a072c0750452082471440c584b606c462481eb0e2e059413c40b98a8e2d12059c2f5122502a60f58c26811f13cc0fc84ec809313e436a401d8a7e14c41564011826604ec0a18140801f11cc047400785da2ee2002c0b317d22f840a68bdd045603b421580050b4221ac71c82a9000e02a4008800f0695001e076842b000a168443582a917c205345ee822b1c7200745f683bf068e003c0bf81c2800b0074094804916a22f840a68bdd01da10ac00280cb017202dc00e8a2514460a2c2ae800717e210e45f7835b03e201b45ed803b018a371c41b8be6800f08ac0248b51000a0f2c5158c9b046e039400383a90bb505360248b51003a04a414e8cc717c503b600e812a800b00145f440c580922d4400e814302520a5c5f140a9899e0312002c00517da02a4062c51117e502a60248b5117c203b45ee822b0b3602a2002cbe101da2f74115804916a2166c64f80c506b20efc5f9814d17be020412080c900ca2f5c0a886bb00b60a6c2fa861710de001409181c282a3062c0b98be4829b03b45ee804916a22f8411583bf06b2327c5f980c5033e05445f28247031a05cc5eb86a100fe020c5ec8beb063a28e40e284d70bc218dc0fa814d06ed05ce123801d144a288c0c28bd900fe032428781730af605d40ad418d81da2f740cf8079077e01245a8835917c208ac2cd805b003a0a6c30b886f0856070c091818c82a303b45ee819f00f20efc0248b5106b22f84115859b00b600740a8829b0c2e21bc21581c3052606360958bd682a30efc0248b5106b22f840768bdd045600740c58bd702a2070c2ed8e390b422dc4003812b08560ea20a8c18b17ae03b45ee828b051a0a62076c04916a206341228bf302a203b45f6415197d2063c0a8839917d5063e0c6823d17be089c5f0804916a22f9c01d83550b36))) (q (q (ReplayFast.packedGroup 6 0xf64483c8b90b12030c49e45138a2619366d6864c91d730ec6ac43f987360fe2474c265079523764198aa286bf2e6c699835f1a71234e5cd8d3706b234e237ac0bb032d08e658a8cbd1ae630e46b38d6f0472358a248c2ed025a09843c4448f891e124437a895e917325244b1893f16122562364c6c9151913665d18bd509b22f3245bcc9f19a522c65e7813b17050f2e1e58314915f029c18a45e1915e0d5c5ad8ba90bc22e7a457cbd1179613645d048a788b221a208aca3d00e2045414448a59cee0a2243acbb50aa735bc1ac8d6686a3154c1a88a99176511ae2358459135920be6b88d6b09b23512140c28117660d5c5d8428186b60a022fdc5fb05091dce3b98d628fd3041420cc33108321c0a3d7c1eb10b90d4653a8351175d1e26141828500a636e23b9cbb506aa359a370c331160e1b8235bc4bb0d6d1a1622d89b28a3719d4342851b15f2136a166c3f3059a1b72218c33108611dbe28e84168447020403e82208123088c04880c8881f103c28d40a381461dbc0244743820a041c3f441c1843a089424b8c0c80d301a40e040c1818e0302383c4f510e915b627a8e048a3f153428f4089819a02221a5c56d06950cde3a888d281e7107407940678aca019a17ac2b90e0d0b6e1f982da80c7121403142f380ee1d0a072c405066d033e06780e4818303043c4426785ce1dca0d4c54f04b238542b1412d981604b41338972824b0b1c1798115077a04940d4421789ee10d20ebc4f918a906a641782c703720bd408a81a9042e036c04d4125837204940d381a996be06e40f1814b00e2075c05d81a8867b150c10c841d06790bd617a898a8a070bec281459d858e0bb42a08407080a167200fc567003d1a463d78690840f0bdc04a8206913f00640da8a0e91330bbc27b8708912f040c59e47bd87fe29a222fc467132d047e233899a81f703ec08f8284831f1e0c52287bc821f043c0de81b7031d08ce47a845f11c9043e17a82330512043c3ae418f85ea063c3ae8284850f099414347f58b1a1fd2384c7090439224e06d8220911b1c4c0bf861a90f713e4338487589062bca423c11b0009172e12d85ca908716242c688f4906f102c3df4811890237c2079c0f302390c36186857a900b0f6c25b47bf8aba2cd2384c86104410fbe1fa83ef01911bf66fa88e88dbf0b9456b4427884e3292223c403088d1a4637e89bc835706ac2754427857e1c22023c047084d17ee08a85fa8cc70fc406446379852108a30dc5bd067e18b230cc46f12a518163df82fc8bf7043401845a78b4e2b222e5c3fd0212186221fc26305ca377416381bd0c360d940788118877b098c1638b5e8247048c4b688db077a27d4401890d12da258421f895704be0bec0a48e590c2616e423c89510926100470044798e2604040b3443f9006251c4ab825f0aaa05241ff8e590c1e182425d8964877b048c4b6819313e9048e09182bd1021048e2c4812285a3100c21f87128247204441b890f0c6e22e42a2890f04be201423e812305a20be422d895308061c4c421862d020210fc4ac848b093a30bc0b385cb0b9217ec6fe860b0dbe11e416a889d05da02e40f8822710aa241c4b542d1900a243c22d82d112a5048e402890f02460be41de8713108604040b385cb0bf61b7c30243bd92c6254c4ac8805077a243a302c86b11390ef62a781490802197412f860d0cc60ef416a847b097212f40f283690d2225aa091c805121e048c168c7131086040416889670c25048e487880512a6097c14a81230c0a17e4383889d058e04bc65e46379292119c4028949108e0be4435889d108618da435c2ed1889211e402854f0cba183416888438292256241bc1931067162445c448f8922123c249894c8f6330343d8431d863a025c3de482f858e0bca408c58911b91ff62c489628fdb0cac3bb47eb82061a723f0c2590ead1f3e2a28b6a803f14c42a28485003d1f0e1fd8bfe84af095c544401f85d6007a3dfc14915ed16b633985ad16211ef62428423080e1ee221bc25b16190d262ad82b9086d030e1a480c3026e1e863de83898f420e2c1c48c328f43357c1c78c348187030c3d08389071e2d723decc371ad60e346b047b99c32060a18ec485084610a420384051c320c723d9c89b08b6225a18ec055067d0a1e18e828685b30654064400b80160b622bec00b0af91aee00586ba8c67002c3194173801605ca0e2c00b03891e7e0058b908cd3002c334478980162e223b9c00b18111dbe0058b048ed3002c3e7476580161d923aec00b14611a1e00586868e73002c4d345b5801616d2399c00b14311c8e00588468e3b002c3f0469380161a4a064c00b019100c600580308dff002c6ca46f786661ff2376c3ed0a291b462a382f503e11b2e27d84da8d5f1fac32e466787fe041c30cc619154905ae548810502d518c64a3845112c1176e2a18199801606622cec00b0c61115622a86ae869715dc5c742db89ea36da158c2db0dd108e621985da831f002c0878a4e81870d2c5ac40b384721bb2033c4f108fe2692032c4f50ce1018e08980b30a82108a00fc1f102b1004627a89a4801b119c08286b680171dcc0068011057a00441458667001a0adc00580c30e3a151c1768315044e064c3ae830b0ed21b2c37b8365010e1ef43d9810103ee004e300816c8023063c3998067001a064c0328063003e) (ReplayFast.packedGroup 6 0x256c584893a81330cbc198885680770bb4163803b0a760a0c0dc82ed058e00ec29d8099050900ee01d82c700c60bb405c8b690a8e089c2ae826101e218b410c861a81730bb4163803b032a0a3c18a8547044e018c05c8861037206dc0a6851301f61da424e82d1087e13bc0e2851481f70bb4163806d062a03ec18585010246091c2ca812481870a142a08b3281731b5c29a854105da0f4c14440999c4a22ba01dc2c700760bb429d8285050606e471280a710d500ee03180b904c2067c0038b6900760b1c17680651b72026205cc03b058e018c176886b01720d9408680c2817313d405c8a6f15e2128a086c21b094503c63c48e92818702e44fc8284817302bc222403b858e373c031803b16d2001c0cf8261013236e4059c403161502662ae8e9280770bb416383150dea00ec185406d815e2d0c094403b858e126c17683650a8e0ef40db803b03e2026201dc2c706ca15d401d841f067500ee17682c71b9e18ec28a8197016e0d9424d8053036e074c1de80af04c6032c37a8723007604640788dd501da15ac143403b858e0d9424d8053015e098c176840d021a11ac0ad84a3062e37542b582f3007601b405980c3127a11b449d40b3929608ac1298e5501660d841b18d61026e3312059c0b306ba2df45e183c10e8902ce4588bb280db0a1c05c835f0eb60a4442180b2807709f4140813b007604e465b403b807601b42d1859701860cd209dcba502762de2140cd53175a35641658d5684fb09f4140836106c63542140cbab06ba2e9a13ec8eb175907f640e89c312562cec4ca41bd8a1a1452096c66d145e324a08ac81b08ca2172085c02d0681018e08582c700c60bb46398288821739dc03140b9999e287c5c24067920a162c47940638172019c176812d0216044c03181150845042e05c837906760fac00840bb8ffa258205cc2ed058e04b40338799032608ec1f589a50a1e151c34180b9017607c40338799032603b40ac823b02460a2c003810b0eb216d40e9831708a902ee1768b69058e02ea096c067058e05f4509812d02a1019e1638066822b14e4202805700ca0cfa04cc26305da0a64569406780ce0bb404c80df0229026603382ed0a8e02642b284ef03e2019421a861d121e373c31d849f016e06e40de81b70a2a167423581d3005a1304219812b02a209f420f8543065203b42af856b091e0a2c51b41c798260aaa0cec4f1076d04960928143850221d2092cc31028622c40ce81251709067609d8bad17162f540c2819c828713b40a181371972332c45b8cce824b0d5c5bf409985da02645b480bb91d21b5a059c3b1063d026603381c7024a0bb42a380b303fa06f40db886b032a16742358099014e02ec3aa827d0abe0862121c9071725053643581b7048502ee0e38067024a02cc0fe859d0f8902ce03381c7024a0bb42a3826f0516001c0cf8261021a38941f4841d059a19fc19f869b01761e7c4358195062e0c8c16e815f125e0c240538543019210d415283bb07e2143c0a682c1016625a422d894e816702cc4ac8a1502762ec41e68bb6858330c40598488829b0b040a6846f08b226e20a6cc3111a60534244cb8b17462d845d682e717090b0616084890ac20a02244c8d309b205360a681370aa50b062448281058217ac2f881430bc1122646984d90fde122416085528913181c2f58e390be214dc62f8d40859b13d416643e9838e019c13085470f8a14cc29c853d03a6169a143c0c3050d0b9e0c280ce84cf167c1f441fd85ce02fa05dc1fd040202ec063826684cb192c44341c7838e2da436b826505da0f2a18fc0c311bd071e03384890866071c17681b7037a065c05b846b005a04ac0a882ed036e06f4235832307d6151c13e855f0d75071e0e982ed00ce06dc0de886b032e02dc2358489063e00b4095843307d601946e7863b024a378c37a828b0a1a244c0e38bb5129a35ba244c06710d6065c05b859d05da10cc1f580651b9e18ec21085751472145222ac4a101da123c6c38d8d079a34ea0e3c8d30942071c4a68137199d10ce2198454824b0494033446b8eba17ea219cabb08d50ede24183b6885f11f46e8406780ce0b1c17688a503be019a143c941127d019e16382870aca0bb42a3849109de07c448781bd0c9a14540338151023200940e281950911053665c81571969019e2a3828709de0b1c48781b9037a06dc21782ed0aca193428a80ed0a161424391837903a6124403383b1029a123c2b58d7319a234ec1488a36838f2f1c5c28bd517a62f342198291038d25665cd8b9302762dd2059c4ed12b2259c09c8cbb17f202cc65f49679872359c0598d7492b3050c09b8ccb19a602cc60044ed89da34b409c8cae89db050c09b8cb0885f0cec1a0831f09e210bc01684c109da09044ac4963861605924acc1fb02320d924a6c359199604dc6b3494b92962e641b08d3092970d8c1ae8b94921f2da4277856505da151c24d83150c9a07bc18549079a4e0d64695428785da241c14382c711490a1e1768907050e2da416383ca920f31cc16381b906f20fac0d782ed0a8e124418a8de30a2606f40e9843f121e15d427a82cf06760de4076812305160c244898195096e05cc48349418b1224f2489cdcf094a123c51b490f85da0c5421f849106f20fac28a89a5048e243c003830a921f0464712802d068203b43b18a390c3e)) (q (ReplayFast.packedGroup 6 0x153c23185628133056c35f83f308fe1624354839f03de22f4129844d013212da129c8ad0ac61a9c29386771c1108d62c487db036208d2128c3f3017e13d418f424185de13e41f98404835307e446a871504961da20adc0070351023e13182e3011e00b40ad420f8e562ac46088509032a19a2062c0c5151906a610782bf041e06a400581af048209643ab8589130109062c488e0841f11540d4c58905da06a20fdc2bd111106a62c481a9041e07ea11ac58d108609643ab89d8842319fc601420f801606bc10788ff14da17f42d886c10999083e505867d0bae040c13d41fb8b12232400581af0a96282c2d886ab0ac611bc44e41a9958e16240fd800b035e2b1c2c481a9041e1fd412c87570b1a205a107c00b035e1fe412c8273001611f40d785fd0b62133419587c50852101c0298116835306a40fdc2bb0ff106a600581af0ff229b42fe85b1079a13320cdc493151505361998416801b153c34e400b80161d44005800d08de20ca082c00711910036082800d0016054c2e387df08360adc16281030352210a082c00b0b1209442c4800b001a16343ef88770362021c4af832f1526083c37586730cf619f41f185a50b86174c2eb83950422273c32f85f10bda21bc2f189d90a6e08d42a582528157163446040698b1a1f7c2f282f30651003600387d90017002c0068b690156037415b82bf00d211bc3d940698a92162444e88a3116a117c464832f068a19cc33d84bb0b4a170426a806906cd02ae006800b16d2223405580dd857e2472055c2bf0ac2162433b88ad11461adc4644099893a0b62006c00b0dbe2da4006888d0a92026448e8589103e1a143f5892c8133002c5b4800d111a02ac2a48589077a11a432e400d80160b145b4811b001a1b1c19d8c89060616241bd400d801602ac1628b6901320032055c2c509ee1cac0a982ef1822065444f83050e662b9c0e283f11561026619d811b0b1219dc0fd8c7119120c8c0d88099109900360058b690b1222b4451800d0fe500ce2ff81030ebd002e003800b001f1624176400b8792054c2e380dd0a22003c0ca800b013614fc00b847a801f0374288824109f62bb40a582ef0e5613dc102856303360a4c0ca859907d6002c0e28507013610d425b8017006602ac1438129001e08b45fb8bcd17822dbc5e78b8b17a611cc0a6810506e1066e353860d0bf219d435581e509ee001c2c4845b08c22d943478db5086a19dc0cd81f912062094602899e83371c1446c40dd82960bbc27b800715621b641f880dd0136005c00d819b0e660fc417784f7123610d4259847b825206e20cdc49707d610d46d68b4b14ca2b340cd850488db108c31b8421180e045a222c5770a290d2e215851e863b15e41a5400f888a003a17bc2f7063911ae003866e8793001c236846b000e0f22234c67508d111ae003846b15da158c35386750b1211a622f83a908d111b619b841f8b1216343ec884310ee107c4ec4469910211a442a446b95da158c35385f90b12116a234c1f710b51186003845f88be23221e4c2d1111a0f22086c6870a5a043222fc007114607dc44e445b903e231417a88f888ab1624451435586aa2c8221fc5890ced107e0d887e0811f023c38a837c883730446e780db0e6510361f88514880b2ac41f4c4fb16c90f562a2856509e610ba1bdc99708be0dea1e9c73d15250f36199832f12910f262c483bd88b618620e3c55d038d0ede242801702221ee21bdc10706450d962528b1307b614521aec403138e18dc1ae41bd8dea373c31d81bc86bf1c4c2de840306bb1efc08b4335860a2b9a196c4a11ae6359c6b78bb506b2123a194c109064714643b38562863f145418bc19503890bce46082bb11e90bb615f87a685bb0f54402419b899e0bfa01bc19b0c6a00da168c58903f50b3604f87630dd907ee23784671291003600684670a2e1aba061c02d0056030c27482a903de07ea15ac5650bb50ac620d854281ff0ad415880fe859725f44e1836b13c50b1e2d68a8c81fb03f456942c192f211844b8429990d2021c4ba4291964a25b2147c0b700e10a261a2811881f703ec31842878a2203b2142c0870dd504e609c89e2850719fc10c84c4833f12ec1ff819e850312ec0cf423789d213ac260837c807300e411b427d841631b2124c2490d41071e0e382de84c30c8c26242538976134a126c14908f503c627880f0848f1d8c36c41b9888a0de20dbc969127a0dac4ab419f86661e14263414d8ffe1bdc400413b8d6610ca09cc92b03d621e209bc3ff133904964c98936823312ec2688a09099101b64ce87af122900be260802f00d9044e4a284690c5d043625a868281f703ec0868994821f282c51a89e6821b0cb4198897c81f70cbc198897081e3159433840c389de168427340b990ce2712036c37b0d45018e47d858904a100ee2c589d68023264412683c9091a26ea003c2c7000e077c00382ed1149001e01d819300da00ec163800700220bb40614011807601b41638bfb130e067c13080630aba151c34b8b69035e001c176817d00221a0c07680b880db00ec0c982c7007601b429d82ed050a030e0bc88ae80db0a3c036803b058e018c0878b5f005a102429a878e80db0b1c01d806d06ca05640be86d080db0bb4163806d00c6048c06182ed0076151c089817d00221a0c19d80ec817322e42c589551286) (ReplayFast.packedGroup 6 0x361c6a48cf31aee356c6c58c5100c20efc0c380ce81431b7c15d85650a8a016415b80a10aba100c075830909de06b417788e70c9a373c391851501b2138c34a8442835b0c2402c80070fb21f7c47d89cb0356374c4f880cb0aca135c34a84b903e906ae27780c9038a1c040d540eb856e016415d80a1016a001c1ae40a18aca15142508011047a0c24277843301420bbc0d688e70c9a373c39180d911f614546c58c5101d60e2c6c440a18022128400387d90fbe23ec4e581b1010e346c0508c50847b00442508c110dea373c391843318a21f7c47d8087139507d604381b1099208f433e85d30bae245c114865f0bde21b4081827907a209740fa41ad84d606b202ac485022201546124147890a051c095892f080e1dd461242bb8a8a121417881f0855b001c15642b5910e27b441388cf018a24da156c19306bd0a463bd814c85031a2419f842484c7001c07d8263113625444b2893d100604241fe828084c70a4453f867b0cfa17142eb8deb1166204c0848262818b06c40624291936a1cb43704263882e20341fe8b2684af275c49384bb07ad094e27a83ef136e094627a83ef0192093e2cd8372836b00ec4f541ad836a06b2101c29113d5047e14f81e2820b248c45d844f139902ae46786a9118e232c127405980b2001c2c4820280b3001c2b080590156162415f87f3117a22b454886550b622274198811e8157064c05540598ac20afc055847d00b20adc0c9835f04a2162445a86ef0fe622442a688bd0292100408286a904ae228c1f984f5113a145427d88c90a360d14340842c820b22d423e8545020a07c427781ef113a117c451832f0d49094623e85450e760c140b2405380a606fa127c4fd0f35084e1b4837283f7102c31e4199812a0eda051c2ef17ea0322048cae7034e0ab202cc2b70516001c0fd82ef00b213dc394819503261b7c608835f02360c2406483f1041e056c3d881b503be2b9c38485890cee08c41138a5113e629240ab8a4c80b307ec15b80590122054c2e387a30835024627b8c1106121cac1f7851505de157400381b50376077c04889870b1220dc1f58633143a028c2048dcf0cee28e42218a6503321a52048c06501e222bc3b18097032d016615b8c11061213dc36f82ef00b2002c0a985c70f620244514832104a6056a02cc1fb056e016441b8c1106121cac27b855d0c66102410981910192030436d8a6f0a29084e395863303760cec27b82ef1b9e06f4391863b0332195c28a84e51651016615b84f700b2002c0a987b1145214c202cc1fb0806151415b8c1106121cac27b86df0aba081414581b50376074c0ef8213024e0a8415a81bd15ce14c41ba836d03d20dbc2888a471552016412742138a8a084c5b9861d1ba6111a101c2bf0e4d07ee101819304a207ea129c5290bb9094610182b70dbe304417b853102f238ba101c20309f20bbc00382b70dbe1cac608830907de08cc08d83790b1219dc5328a67044e0d94213423389f2145439582ef040a21ec07886e91c5e008c3b1815b02961a4c4168c17074212541ba836d031208ca101c00b036a0adc36f872b18220c2405581951132032410183f1041d02ae0038589057e02aa0fdc5890b1a179441989d9086226ba0adc1d3034e054a04cc3050e1901a6003815b00d2163415f81fa80d30264006806905e2064427a80651b421e743bb807107020c440018701185d09060ee8c10846b0d54597423384562e5a034c0990a8a0034178848503e2056c00f806909ee14c4547815d82ba000a034c00d0132056c00f854505e212140f8806882bb07a410d8a3882b7064c0064099801a2bb40c985890156210c04c84130ac5026635385f916361792034c58901561f6c04c8730801b001c00780070b12056c0ae800d00d213e41778ad102b6120c2a2858d0b6615ec494884104662702034c15d02b62b440348235001a026441542358b1202ac006c15b02ba120c2a280690b12003427c842f095e08d412882590a9e1b140d7854509f210bc24184bd04821f340a985fd0b2213ec0f2878d06561e6a128c54509f210bc4208483095e23643fc823311e108d642087f3112222f4119c14903da078454a400d84660574034858902b6094c568823504b22c344258855020611bc0064235907610dc46c423382b6057424180690b120e7c1f984f50a2a227427d846f0a3619720aec15d00d209442f28589046608d42d9425189fe0576131825100d216240ad88e504b22c340ae885e84c709440ad80690b12098c3fc815d04a5098e2c482350575094e3f286530ff109462c488ad0b120e7c2338253117908d612c854f097a301419485fd0bee16c4207858e82bb19dc38282410bf90266586858d11a101a62c4815b013213e40348483046a20945688545126a05746e8423580d202640ad82ef01e101a604c823500d216244cf8263104906a62b284f908fe01cc6e8852d0a5206a2034c58902b602fc229806884671fe4119832911c908d604c86a902b61f6405fc72b07e60c5c558409984a208d404c815b07e6094456880bf09ea162418f8903110a09640d8875713d1094604c86a909fe056c568825085b313d40f7c3f3063d047e53f88c88133107c04c8589023e1f94131885e823f16241d481b10d4e07bc15d854f04b2158c3ab811e85772394131c467065107be1d486a70ff2)))) (q (q (q (ReplayFast.packedGroup 6 0x11e6de82c50866008c0cb80e3065900be0388181008d008e0038023005e1c640178023057e1eda017c007005d04e640e892b13860b2c09c814919c9055621f8628824f05fc31040c391261c22017c127032605ac093802f0046258436f82ad132a11940fe402f82d6030c0bb802312c2230c4d884f7056e0bbc0c98c110dbe1d040ca881d13c20be4184892b0192040c1a2825b07e200bc558815b13c6028427d87b1097e21840aa8233089105de01189d300461b4a061c0c302d7008c06e414784da07ea061c023024e030c0c982ad0dbe230c495825b12c220744ca810910f2046c23289c30dd2199c0a48c65041a05aa061c023024e064c40e89b1118625844f080c3132a0ff4084844b082a193c32d89e508ba270a061c02312c226c44f08345024e064c40e887908b2030c167814712f9030e0c982d909ea091c0614147810e311a09ec62902360822093c023066d049640c84cc821f24cc41189b9139a096c3b041059bf605b207fc99902122082075c85d02121f8a072c84f0fae20a442685cb107903161f7859b076101fe002820b041a31e202ec2f1062a064418481aa80b301f400a8081004e308437d81bf04f9008e0038059004601fc466874d00ba1f2439584bd0e42308437d83d7018a040408386cf0efe0bc4572405d80ba03661778b7680bb001c39080b7002a009c61086fb037e2e3425c83d700e204f45aa404984560e42011c00700b20adc01186df03260124314854508fa01741778c1109ee0f546e881950142056c0f485110f6208cc430405d856e008c0c9800700b2012431482ad00ba036405582710206209c41088031026208c3c084fd0511036615b8059004601240808193000e18a402e82ad08fa1b7c0ca816501860b3c07281a703a6076406c8831027a2d4a06cc2b7004601240808193000e0164314847d055a059402e81950dbe030c07281cb04e20362072c2ab1212188c09540d9800e03241f882b50a2a1e0427d81031042204c1448802818711f412883f306e601543c940a382061f8a02ec47d0a8a15942778b730039012615b802303261b7c02482ef182213dc0ca80a307e21454107869302b602843d886dd10c1012615b802300b2017402480c28157064c23e8309000e20c436f889b04a6228419780aa8187001c354889b018622ac23284188187001c44d86a90dbe223c0c987f1119e0ab445988bb118e0d1422c8e17092613f41a785c880bb0adc01186df00b2017442481b100921b7c49981930ff624340618a9b1229030e36f890d126e0ab448c8781024a0a24498405d856e008c36f805900ba036417c8309013a03941e885fd0bee16c4305868f00da064c087845108fe094a04ec2f904b61b7c04e83d10bfa17dc2d8860b02ee064c00380c302920414438409d855a001c04e40d98326059406c80e507a217f42ff85b10b72043c061832b01f62af40b640e58362214c42e8883022a106206cc25b0326001c156809d07a217f42ff85b10b72030c70b8a0b1391030e5058820813b06c4396885310d2099443884bb114e10043d5405d856e008c024c6df003a00f618481950355007636f84ef032a07140d5851503960fcc25982ab003a2624061812a805f13cc01783d1035e089410e808503ca05b4476868e805f17dc2ff860b0b721a3c0b681e5010a195a011c00700b20adc011802f00920bc436f83150612017427b80a1012e0a4c04e803c80bb001c04e805c819f041c44d409d8fb2041c2f2405d800e1f642f28731139606c402e88fb06660a44290845680bb001c3ec89cb03621cc427a83ef04ae14542c584fb14be0b1a024c02f056e01241778c1109ee0c246e78723014101260118059005e001c36f86290fb2272c0d882570b160ad2017c02300b20adc01784ef00920bc40c88315038a0c2428a80c90e3a1dc42ee4049800e046c3148049007b261c01e4049930e001c314811b14ca20dc36f855d0aca057c635805d182201246e784a30812130434a844080bb001c31486df0fb21f7c4e58ad90362052412b858b126d0126177855d032e092c0eb81bb03a618cc39c840b024e03fa01ec0fb094d00be0118059056e0124250823b00222d1c17881630aca064436f84ef03e20c540e283211ab605f41848d8d18a208bc01781ab007a08141c840498476001c08d8629094200be0088ca480471b7c0178059056e008c024848300ba0c241f7823304a501762418c110dea094a02ac17f01c90126011800700920ad43ec87310fbe272c2c580c5124d012627b81bc80471514178848503220c5418480c90046019427a83ef0b3607a41da8049075e29bc0b8814b075a125430a84ad137d008e0c882f1062a0c24064805d08560eec178831503220154298819909ee07a42888e2f00e2056c5478a6f02e212541d0836d06ea07b4523882d0c2a008c0c484ad0456126202ac4030aba151400381b30fb21cc447d89cb15b206c41b580cf03d21bf470c805500e2027423581e3163a0a7c1928382819f13ec364405d83220bc418a830901920eec00884a10866356c5a485310366051c0c78d4919a205bc149805d19e60b9c62840a1844208940d08334805f016415d80a10dbe13c424185650a8a2dcc2a2848303e20bbc01786e909e2159437a8dcf032e1c8c07184a30ada1c1c1dc84e10ef20ce43b280110866) (ReplayFast.packedGroup 6 0xf6c288807e825b1f0407f80ed126202141778769147207e406d8656810b03fc27b80ed1262159c60881dd0b8e021441081710e360c82042c0ff000e304409681dd0b8e0214463817311f903b6076818f13ae272407f818902ba15942988999025a2a0447e418f832606264e480ff02ba13cc09688fd04be1f044108149031226641ff81b513d6155472c860f0c2618242e884b910c60da418b84e6831303fc0ae83d50369057607689e702ba26644f08965025a23f4381867d0bae2c6a0aec12d059203fc27b8189151e06d42a2815d085d062607f84f705de04b447e887b090614e44f582fb1896275c1238007005e231c15c8381062207520b9c103020b041417a40ff836a062409688fd000e231c12c89e10e5a063c4f3819901fe05ca0ccc18f13ce001c4f0887f025a23f44638259033e26d40cc89c8833f1c4c1cc862c8333156c20084de831f063c498800713c21cb409688fd118e09640c48821139205240cc8103104106664d18278831f001c4f0872d118e0624172818f12fe03c44cc80ff025a23f413b8964831f0b9400389e10e5a04b447e88c704b206240c7854508fa07c20c7c387133203fc35e8279103217fc26585c50edd06260c981b4825b27ac01d81930dbe24c400388c71042008c08182fd0bfe16e40b381491391049639185c681db001c46340eb800e226a074c6c700d218a206cc5590aa2241204dcafd062901fe0038041896e120436e84a900fe002c0ef809b01d2036407580ed000a04946528c9719462dbc02083c1071e0e4a092c4b709021b7403f800b024a0c5c2bc85750102005404182230cf1049607680eb01d2036436e84b7090201fc005809b0aea14fc547812d08ce24e2076c4b7090214fc08d40eb8dba14fc19d40e98dba14fc19d86dd096e120403f800b03be0a1a06cc53f096e01fc63b8c5b0902042453b407f80fe06bc25b84810a7e1b7406c80fb01d203ac3b6880712e22a1418b898281d703a429f86dd01b203ec03f81af096e120431480eb01da053428e8819099503b64a380ed0cfa175c13d82790046096447140ed83ee2662075c6550cb216c42eb891e81d3036429f86dd11762284455889b01d20ffc0a686550b6207dc46340d981b2230a074c53f096e120431440d98a7e01fc0d784b709021b7407d881d138626541ff8109082e19642eb827b04f2008c12c88f681170424092407f8dba14fc19d84b7090215e42ba80fb00fe022c06c8d1301da189473b82251bce03ac64b408b80fe03ec19d82871aa234443128e7703c208946208c950116358206cc6dd0a7e12dc240857500fe03ec19d857906ae353c0768d0f0c4a39dc0f08225187e32446ae808b841a09c4418407f9136258449e8803128e255c4b28109033d01ce18d838d053a16ac045405980fe09f2014c019183d00964c38c8c803b009400e8309058a00a401ec20f032a198a014c0250dbe00f400e4025800e009c00a80250052064c08b80d9037e1afc5c6833f001614f407486c300b1007600e82c5000e1594004802502560abc5c6401d858a304400e8007004e0b146088015037e00940c98023055a1b0c08b807318e2002c61040eb81d620c204cc30505ca09a40e380988223044437f4185857e008c15c88da82ef1e2c17e4173948209e20b5c40109261ac209ec2fb053504e64a9858912a1043e5578c9c8217005414740e590162a8401040d38fee20e454e88de8173162444782fb111502ae2c483c51071026e06d886080230044034809b0d2226ca04ec1b1013902860d8869e813b001c445409b8d2202e2044c39b0739017600b810a804300843b9402d82a204ac00b802d01f20a041a0404f80460a2c0a581df187235341598d08808f0b14608400980ba0c2402382c50046064c0ca80c90012013c0a58c731cee01c40258017018a04ac005835301d20de402dc0fb1ac5013e023805d0612065406482c500120fc4187819303c6013c27b820f156206ec05083db0dba026a027c2c503c606bc184819501920fc40c98305004628fc027805b0aea11f423f851506f20cec143808880b728fc0d780c907e2008c128821106a2016c1bc8089962a039202dc42908da24bc1a9400980ba011c0ca8193060a0b140118009029631cc73b80710096005c0af85a906f216fc6b18a4b05b6171c297400980ba0c24023819501920c1416283f10012083c0ad4009808e017418481950192008c162819307e20c142f980090356016c2ba847d08fe12c41bc833b059a08e202dc1d300ba0c141848047032a064c0d5800901920fc416e84b700b609440b9856f059e002c374813901120de409e826310b9022602e83050dd200240e9800b0272011c25b848b0be60a9414f82f9058a008c23680ab0a7a043c0a8882f0e16040419e83890362027441f405d808e0654162805d00e2005c09581d90555017602382c5182206540b280b500b60aac0f1812b0056005c0df405b8396032416e840c808f10cc02382f10f960c240b182c5004606446a680c900b62ed40a58c73187234242e3863f00ba08a46a3405b8776008c6a683051606034c02d8d4700ba081429884f716ae095419d83210e0217bc6b18c391ada21143ee405d860a01740d9405b81a6016c0b18023051601e40ab82290cbe34b42f785ed0be621142f38cbd0112061461c817119d9)) (q (ReplayFast.packedGroup 6 0x64c1db8044809f013c18a8165081a2022027c10b03d20024063814b018a0a2c01a8099054202b404d86950706013c21c898707e20f7204dca3315d20acc55640998aba0d4c221407d83be052c2e38dcd00320804037810b03b201f404c83090191026612482aa80fb3734025801b0296077c288850f05861f4c3d08a39007f0c54178803d801601f2007c00f05720af401f400f807a003c15f803a807b003c15f802311ee12ec07c81930132040c01e802311ee0adc18a8c1105ca02740c5403d801e0adc07c81930132040c15f80c1004623dc25d87370136159c17283070162085c01e88e302622402058c2b70326008c47b8737013a02c406986011415026e01188f711ae026c177818e8137008c10d8e1d11ae0adc0c988f701361ccc09e80c3031f02741eb418b87ae235a07cc00f057e03e40118c52801f003c01f400d8176003449e40c389ee030a0b8c55d0a8a0a0c05640838296089203ec171100d00c626084c30e5200c2030c08300fa1e841a88752808b01143d080610c8104463c187770f4a04420c4ca5514ae15ea0c3c0a31061060e291834b137505ee1fd87ec82f30f4c2dd414d898e14740a64173808214520b8c8a112ee225c488416f9cee037c0e1807082bf226c486889712ad05765678614827f0f540d4413d89ea079a09dc545085d00e6071803881a3152c06840fd8a8203f209ac13b130d04c623287e8825b0ffc3718b2c825713fc45f411d84b606c474185fd0bee16dc3058a710b022c3a07cc0f9007d043e3cb892681ff0a6440940f980460ae4479409d813a20e207ac08702e503ce36f806881b31a6406c40e1931a11944ab40d99006119440740d58d5213f446740d18aa2155c4dd40cd896a12c403f8514808312c4020409d813a23da01fc007007e230a058c47f05ca065418a84f503260fcc1278768807f0334172803f000e1c8415b87d9032a064c18a8307016211fc12840b1800e1f64060803b019a0b940c98099032a008c01f86d50162027c0fb8087065e02bc33d854508fa170c0f889250d520dac45d40cd819a001c39084ef01a207bc3ec40d1819a00ec2778023000e222c467888f05f6097c2aa80b1018207dc35686730d6a182c72c8c2703ca034427d84eb0a2a0da41ef834c81a3233c2c384711175033601180071116233c44782fb04be00fc3548ae1097a0a6c27e803a807f032c06682b7032630440ca84f71132079c05f803f0db9033615b8c11000e230c17788cf0046079411f830b03f21aa427b803b038213f40d782c68197001c3ec400f8046003a060c185113502c601188a10572237a057c629108d026604c82b9057a001c3f8409980461fdc15f80070fcd022625f84fd00a101ce497812b01f21092028c1eb04be04f2026c54b01b100fe1ed8a38807312cc4d04035807e2b0401c8d2b00a22e4c69684ed027e31d449780af0aba00d4404898708060304032863a806b001c56080391a5601445c984ed1a5a04fc63a892f015e157407780b102f62afc0658163013212cc6978cdd009a306401a80cd0f22047469280731a52022415440cb89661372058c0070c8902660b7809902bd02960038009025d014601c8d2b01ce349402880a518ea16a469684111476349a052c03901c234aa028c0391a5601440708c7480a300e469580e71a4a00fc0808dbd0f06014424380a507f234a2052cd2d009a30641c680618c4e0b02028c1011a5a04d46578dbd007e2024026818301ea1cbc04c87b8809b052c5c98d2d09da04fc0268c74807300fc06880cb007201445c9861f0c49014601c80cb01a200fc0cb847f1a5a0a3409640398196349c1df80d107be2afc56080f30952043c0308b930486029402880cb00c202940588ac1157e03440878d27040a074469086510071018607984a90196349c1df80d107be2afc560810f1726090c06a806100a338941678a9718ea0e1c00b805102620f946928caf0c920c640958aeb08560d1a030cac1157e0344065810f1726035469383bf00c207446e88cf7042a03fa087c62510a22ce2079c0cb007e065a065c0d102f231d407980ca81ff348460a8d1e81e7052c068404d809a05e40038dda8197032c5c940d181fe349401f818101fe349408780071832034455f8ac11726078c01a8cb300ae168c4228d2d09da04fc63a892f015e376c079855d02c62db4235410f807e06045c983631a5903fe60c810f1a59032e09f8d2c807f038c695803f077e349a01fcd2d019600fc06f8b9309da04fc15080af18e9032e01f8d2301b6306406f8b931a4208b469680cb030e062c66e8caf027e1cbc63a82690dcd032e5c9803500ea03fc06585f4807f057469680e31a5600fc692810f85ae349a01fc171016e043c06f8b931a5a038c6958abf158213b409f8c75125e03bc21d8439043215f401f8d2682e3043c0718d2b070e0e2c1c78d291836349201fcd2119ee00e42d7803e821f038c6958d2f021e12ac696410f9a5e036c60c80df02e2043c694417181be2e4c01a80e31a560f0407f839301c634ac05e8387071e18e46924039972600e467b415d81b63062096c13f18e9043e5c9803501c634ac1e0898f01ff038c6958d2d06c6037c5c940ed8e861ffc0818894810b043c5b7403b8f8203fc076893109ee021401d8ab11896275c36c83f10ed100ee4f5803b025a) (ReplayFast.packedGroup 6 0x3014401870f03262572018c0bb097600ea017c02d005e0ba427b8567086a2372017c0bb10a6236c4b6855512ae001c44d8259036200bc4b484bd006224f40db816b027200d44a3819f11b900d625e83ff13b900c605d8853005e25a425e8007113606c446d825912da1554016895715a217344a3880307fe042410f402f8176001c44d81b111b609644b68555005a255c277803b097600bc568894707fe281a017c8dd005a159c17288db000e226c12c896d0aaa255c21a894701f6033c096402d8246001c01188dd02be064c401402b925606c444740299086019a013c07f15610096003800480030004714401b80362c0a00bc007002d008600389d1000a0b1403489c48037313c52a4019852e03dc094400d939a208c4998b4f1371002e45087f1010e20c2000c00d000201dc03c800b00d203cc01185890e9e1b940038724801b000400681af16d2005e1628004801b01a4005c0010b121eea000c7b5001a00043e3800b10e61a3434585d9002e1be401280210e961df42b3813a802f006c00b4001802e009c37c807500f209bc000801905ca1d2c3d6861102c21c5c3da4019804e1be4014856500321b34005807700f601d42bd847d0f2a19843be402980ea01e42a385450e3e1df43da80210bd21c5a013c01900160f543be80210c2600943a5813f0ed61b3403b807b00ea1e54431866b0b9e242c38f808f011a12e40d787b5066627fa012c2ef00ee01e43d682d305aa1c7c17c825f031a1cd2010c07700f617444318794803701d403c87108033064c0054017800e1c7a006c0070001002e3e8858b0f5100260348750800b003c004800500160b9436f8567002e065c6e78dbd005a036c032800d0cfe301c1e5812900ae045c0a8400d824e0df40a187a10019005e015800b0dbe058c00f83c7004e0cec4c38d630eb603ec03480ba80170b9418a83070dbe038c0cb81630baa007c1f7833b130e358c07d80690176009c010400580120b9418a83070ace043400780090ace1b7c172800b032a064c25480170aea13d427b850f013e001400c802916c6014c1e5401985ca1c4c097815100e200bc00c80fc800b035c08d80e9067632046458c8f000a32241a183c3071e099a00bc4350a2a046c074804114aa37da005c19309de10d408d80e914aa06246d681728013005400d8009003a005c1f883f307ee002c60887331131005e63184ef063d002e00a8009003a048c00d800f07e60fdc01281df01ce01c45b1800b002e00e409485a90372016a012c00f002a13bc004851107e20fcc01281e304220082012c01d092e08da004c00f0036005401885651b9e065c05b80090166046c0aa80248063006c007802d006202d470e861c8063003c00d8123005a36f40158031007e108a018c40315f6008420e8150805b046c0748024804f077c0ec89870296190200dc2f1062a06440c9801509de1594007801b18c6071410d851500561ccc34183f909d5006e1788315061200542b284ef0f9e06440c9816309ae003c0158987064207c46a68c3902fa05d40f98d4701021ccc00481ab0bba051c1038030802b003c00d8015004e0a2c01b819305e20c54016898702a235345da82a105460a9c01a81e302ae351c0d08090805b0bc418a800f070214c401680650f06084408f8170806f009c007801b002a00dc01e802d002a0d7452d8575037900b6016807302a100f601b800f00360054013835f005a16a201bc00f0036005401b803d008a03640a886f101c2319c0a4892b121a24540988932808b003c646403d801e0b4464640378036003c31482ff01da1d1c363854b08de158c3538675151a06bc0f181a702b62a9c3ea40278246318c007801b002a009c0a88381014a04a4389805d0041009e0138c63001e006c00a8dcf0dea05443508963037a14342b64027801e006c00a8381032600ac0a882f1062a064c01b84f716ae086c51c863b0a2900561c080150246009c187803d032605f401f802b8a8a00aa01fc123004e0c3c1c08b730d0613d427b8c69042204d43ad403d8052046c1e58ae700ca030c029402787020c5460881650ae60bc4014817f00a6078c0e680c7048a1bd4222813d158a039200ac381007a009c18a80b502ca0ecc18e801506ba002200ac0150c8d00f62a2811b032600ae4c38b02804f0c3c1c0803d007e2dcc27b8053004e00ac0d281a3001202b450e403f8aea05f4326811b0a2a1d8c30e403d8702078c0d382a5053e053c01e817d06ee0ac408d403d83c60a7c152830f07022dcc6fb868309ea00f408d81630326261c61c8d091a9a04cc6ba403d83920e0401e841d08060184004403d8a8609842104037825200ac00b85f3074d006e00781d9006a052c0ef80df0302006c30f85df05b604d42888c391a12359c6a680371ae9006e0ef814b0b8e037c03880190402006c0c08e77007a003c01f812303b20dfc022800b0096013c418885910f2028c1978c88809f003c58b80590206232a025c8230fc605043fd40458296171c0858163032618ec0888044807b003c01f81df0296171c08581d9018e02f40ff8181007a058c0c98111130e190201ec0c70296042c0628dbd07e2258c38087a1007900fe0a5810b03b2077c6e680190036012c03784c500fa031c062804f0a220f640a5804b0f4200fc187814b00961e842e3803d02c6))) (q (q (ReplayFast.packedGroup 6 0x2240528ad114fa066c00d40858102040c03c4083820605e40194039818e00e4024858f080201fe06780b480e702ac04d407180de1cf4050406b95aa0244246809480bf29f4017800880bb0004167800b00ba02cc040805f0b060164628405d80021b74005888d00b9017e000805f07be01d419383f307e20fdc040800914fa002c1f6802f072e190c2e7816d02d204040aa80bb0e26006c0598149092602943b48c3c80bf000454f853f0016017616780ae80b701cc052402d88ca00b202cc4590059013e1a2802c802b0b1400a404181160104047404984b6096404540418ab2096400481b1001a12ec00780f51596164c03d8333010600fe2fe85f70b62163c0bd84ca800b0f8401640018e560004002807107e604f401f8e2f01261a4c03f403f8002001403881930006001c60881550236078411840058002000c27b80bf0676001460880cd009e07841c240058002065427b80050a2a13ec00180bf0002064c00482ef0e561c240f2879b062e0032002c00103260bbc27b83f107ee1ccc3844001800613dc4c3803f02c6000402d80bf067601646a98007000a00b410285c71886076c0e78bc11a6601ac024403f800e00140018987005a0bbc27b81550236299c020803f192e0cec1d583a30b8e076c042403f805a00fc00440558b1602d2001c05f000e0bbc27b80d308fa085c02e80050622000c547870100aa246a069c0d301ab001c188800481a7017c37a82411b9e0492013c6f3021d002600480268073002401c4031801200c2067c0090c2d0086004802080570024015400b8012002a064c009030d031e0048182813b002404e40c5801203fa061c00901a902be00480ae8077002401d40c18012080a05fc00901f501b6004806c817b002452f40bb80121c8205bc009123102d600489ac8167002445940b18012237a056c009100d029e00487e2814b002444740a38012222a04fc00910b9026e00488868133002447940978012261204ac0091375024600489de811f0024488408d80122122045c00911ad020e004891481030024467407d801220e203dc0090ff501e6004882680eb002441840618012204a019c0090fed00363988009000e1aa400689330036064c03a8822801b0024006899d00360ffc00386a90066096401a8a79005900362b3800d05de085c398404785ea040c4d14033801224041828047001b006c00480070d52220c01381b1006624cc01a8e830bfe16e42fb8dfd00c21cc441189ed0292289c2c1800d08ee11e409b406183261cc2019c007001200cc2e688228067002403c89db0dbe240444180090d520b942b38061004e003c4c180330b7501e6004858b13d901d600788968013001c00282c5001101ce23f804a80bf14c4000c0730ad20bc404180730ad20bc410e8a29044a02543d1820506ea01d41b6805f045615941888585000607b4567878710fa2c8c000407383be01cc03ac3810046006c2b2856703260bc418a80a70436025404b858509460572039c311048100061dd8000804f0cdc0c98075004e24ac4f2881d00f22654084801b02920ffc01a80730b06181203cc01b00ea09bc00780271256207408182fd0bfe16e42fb8dfd066e27940a4892108f2160c6fc89b0804f0cdc0138007118601e440e810310f2159c172806112fa021c36f810511ed01e6029833680ef173c0b6405385d6120402e80530b990116178805c804f0ba42b3833700a613dc2588045004d01d600388c280e70424490407189f211fc027406f836209ea008c011154101a6008830c80cf004440840618022089a02ec01103e1016e0088b5680b300441904057802220d2029c01115b9013e0088dd08097004439d4045802236b2020c0110af500f60a48920807304ac3f8888f115222ca01bc011078d00d6003800e8063027447b83cf11150086459810310250026016846f001201a400380dd0042162447c854f0ac61a9c2fc82f50326207a010c00700d2247200dc01b15b2064c010402f865e00b2010c017005e008400d89c315b220544c6803110e206c40458331005900c640a810911de001c17784f7001e30142fe85ff0b6217140a68977017e04f41f489cc8043006c008802f000e205447789c300622b64007847d15ba00844918103000a0bec0bb81e503ba054a018cad910e206c44778259000e00842aa8031139a003c5864031802211f4277873b0076248c25d83d70f86281a017c0071176006e2c48020802300c4008802f1cee006a018c1e1002300d4018802d00220d6c1b1803907e62caa01ac0310a8a261a008c031002200dc4fb4011806a00442598031005a048401e8a0d0a8a044c01fc3310bc900f601a80310a4a1514295833b07e6110c11d4035806200b450b8357142100c650d802d0a8a00c401a4039805a151401ac33b007900c6597802d06b2004459f83f31b4d004629285450a5600c401a802d007210f401e833b07e6005c008403d846a0d841ad8b1880732d1c016803506b62cc201ac5250a5600e450d8441006900e650d8037940a15cc2a2856f0a8e313c4f980ef15fe28744f7822513fa083408a802c806b15141bc40318062286c52e802c806315c425b85250a8a14ac21e823a805f151c007402d817600b400b8068805b00b436f80eb0062236c4b6855512ae0964017894707fe06142c785f70c9e) (ReplayFast.packedGroup 5 0x340248b0c803f00d4004888d0fbe007c08187d8803f31843ec806100c5006600680a300ea020405280c300a100460c980370326007c003800f0002064c0ac8019001213bc00880cb0076008419980628043041c03840198326004e0008c608023015c2f2400b802e006c00580310022007400681930066001c000800f0042004c04685ff0b72385c044816c8027008402d82f900421c1402385fd028a16dc17081e5001212f45888a870b02025a005c031003a064c01980070002002c007802101aa006c00b803d0bfa17dc2ff85b70c0616e400982e5062a05b40b3804d028a096414a82df018a0064021405b801202c404e8066807b0bd404e827a802700c400e81930066001c0078021002600f404740138062004400e800d0326001c000800f00420dac0128009058a136c432808d017a17dc2bf8dfd002500c602e801d802200340008007003a01d4040802509ea0214004809300b500760008193002200340ca8007001e008400b801d0e0a17f42db847f09ea0fcc1098094803b001c01d8021006100462b28011003a001c000800f00be01760c9800b000e0172026c07d010e02c2019c001000e003c01080a7064e00cc056804d001a00240d88067805e2ada026c007064e003c00e805e806700cc0068565002313c423f8011004900ce00383270002029c007804d00f61b7c01986530011013603c811d0011002e0008025058a001c007804d0016017e0048021007612ec02983e700fa00bc529870480a706c439f806e8027002425e84d7000e0dac54387bd08ea01b41fd847d08d9002e004804d004a0b14003802114fa01d405180810026003400d836b0016014c0528a8914d602a2005ca7d00be0c9c005839500ee190a009c00700be0024010856509de019c01d83270016004c53f4061805e2ae202cc0b9010101360c9847f004a0b142458007001e006c000813d09ea012c27d803b009a01641938081014602940a482fb1cb21ae42c34059801212ec0268021009202342fe85f70b62163c1ff806100b229fc264832b036218b404f4061801202741eb808a80b30084030809b00b202da030c06100b3100402c8348813700843158704812b04f43658008811b012413a4089811a021c04740218042064c0038154810b001c061803a8043064c01282c50012026c0038095005e0214080871300420004064803508fa00ec0448a7f010613bc33980a30096180c28180a48137009418980f10111025653e81030159024e25e8051058a028a044c00d000e00d40448103002e00cc12c800100122c340644089800e02140808713004200040648017001a00ec27e84bf0146)) (q (ReplayFast.packedGroup 4 0x1c01a8017003201245868c60801f13bc005801d000200ec00d806b0942003c01182c5004a35a2007c0070fb2007400f8ad10aca1f3c01d8007001d00a600e800100fd003e024800909760074000800f0fbe040c13a85f71bfa00e400d401f8aca007400187cf001600d400b800900c6001c00f8026804b030402780548043013c08c401d80161794010810700390086003800b0fb1007600b801b000e002c3ec85e5004a0adc014802d1601000601281dd0016001c000800f003a002400b8403004a007c0318ad100020c4c188806502de008401581d4803f001400f8098804301940b78300803f00bc002812b02f21d2200ec007003a008400f402798c2018c00987df005e0a12010c48300420e9435940218906005c201804b001e00c4195862d04fe0404241800900020fd43ec801318c201245868aef0042014c00686650fbe2b7c28e819d00360da412680268063003c24180090096005c00083f318c21f64010808315710076003800f0062001c004801700660074009801d00122b4455a8483006e003427880691a1a016402482730bfa16c4505803a806f1f6402486c4805702740048073036200ac17d8080806700c40038d07003a0024009c7d90362004a018c007003f000c0048035002e007c242801103263184010c0450fb2) (ReplayFast.packedGroup 2 0x74005800318c2003c00b8007003a000c000803b01a2003425f8009000a004400a8035003206c40208049007e3a0a002c0070076003c005801d0052002400080d1001a004c00284fd0012008401d40058016024400b800b00c6002400e8003000e00140134017803a00245688003001600ec007800d097e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27622 : (runProg 6 (evenMask 217) (s27622,get4 s27622 0) p27622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h79 h80 h84 h88 h96 h99 h108 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s27622 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4996 u100 100) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1074,Z5980,Z1074,Z1074⟩,⟨(R u57 Z2095 57),(R Z6913 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3570⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5306 u115 115) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1331,Z6212,Z1331,Z1331⟩,⟨(R u126 Z2390 126),(R Z7118 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3786⟩,⟨⟨Z440,(R Z5504 u124 124),Z440,Z440⟩,⟨(R Z1577 u32 32),Z6552,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2839,(R Z7513 u88 88),Z2839,Z2839⟩,(R Z4251 u127 127)⟩,⟨⟨(R u80 Z693 80),(R (R Z5746 u115 115) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1921 u109 109),Z6758,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u64 Z3220 64),(R Z7812 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5049 u115 115) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u88 88),Z6028,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2183 u108 108),Z6973,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3635⟩,⟨⟨Z298,(R Z5371 u124 124),Z298,Z298⟩,⟨Z1379,(R Z6280 u108 108),Z1379,Z1379⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7158,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3841⟩,⟨⟨Z493,(R Z5562 u109 109),Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z6614 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2947 57),(R Z7578 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4308 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5788 u124 124) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6824,Z1957,Z1957⟩,Z3351,(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5226,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),Z6100,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2238 u108 108),Z7011,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3677⟩,⟨⟨(R u71 Z326 71),(R Z5402 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6412,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u121 Z2550 121),(R Z7265 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4058⟩,⟨⟨(R u12 Z562 12),(R Z5663 u100 100),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6676 u108 108),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2963 121),(R (R Z7639 u88 88) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4390 u109 109)⟩,⟨⟨Z917,(R (R Z5822 u109 109) u127 127),Z917,Z917⟩,⟨(R u7 Z1986 7),(R Z6859 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425,(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5277 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1265 121),Z6148,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2255 12),(R Z7049 u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3733⟩,⟨⟨(R u71 Z367 71),(R Z5463 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1497,Z6476,Z1497,Z1497⟩,⟨Z2757,(R Z7332 u88 88),Z2757,Z2757⟩,Z4215⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1833,(R Z6727 u108 108),Z1833,Z1833⟩,⟨(R u64 Z3090 64),Z7743,(R u64 Z3090 64),(R u64 Z3090 64)⟩,(R (R Z4512 u100 100) u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2041,(R Z6890 u88 88),Z2041,Z2041⟩,Z3521,(R Z4932 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5015 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,Z5992,Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z6921 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3583⟩,⟨⟨Z268,Z5320,Z268,Z268⟩,⟨Z1340,Z6224,Z1340,Z1340⟩,⟨(R Z2396 u109 109),Z7129,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3806⟩,⟨⟨Z459,(R (R Z5524 u100 100) u109 109),Z459,Z459⟩,⟨(R u96 Z1584 96),Z6568,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u120 Z2854 120),(R Z7527 u108 108),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4271⟩,⟨⟨(R u7 Z720 7),(R Z5759 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,Z6763,Z1925,Z1925⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7837 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5196 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z6040,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u108 108),Z6977,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3647⟩,⟨⟨(R u7 Z308 7),Z5378,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1387,Z6356,Z1387,Z1387⟩,⟨Z2454,Z7203,Z2454,Z2454⟩,Z3861⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5571 u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1706 u99 99),(R Z6632 u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2951 121),Z7591,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4316⟩,⟨⟨(R u65 Z854 65),(R (R Z5795 u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1965,(R (R Z6832 u88 88) u99 99),Z1965,Z1965⟩,Z3359,(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5233 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1177 u88 88),Z6118,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2243,Z7022,Z2243,Z2243⟩,Z3691⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5411 u115 115) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1447,Z6428,Z1447,Z1447⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7273 u99 99),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4084⟩,⟨⟨Z609,(R (R Z5671 u100 100) u127 127),Z609,Z609⟩,⟨Z1788,(R Z6692 u108 108),Z1788,Z1788⟩,⟨(R u57 Z3019 57),(R Z7682 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4408⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1993 7),(R Z6866 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3451,(R Z4716 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5283 u124 124),Z141,Z141⟩,⟨(R u121 Z1274 121),Z6160,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2259,Z7060,Z2259,Z2259⟩,Z3739⟩,⟨⟨(R u1 Z398 1),(R Z5479 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),(R Z6494 u88 88),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2767,Z7354,Z2767,Z2767⟩,(R Z4222 u109 109)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5703 u100 100) u124 124),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1871,Z6740,Z1871,Z1871⟩,⟨(R u126 Z3197 126),(R Z7751 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4546 u124 124)⟩,⟨⟨Z1028,(R (R Z5865 u115 115) u127 127),Z1028,Z1028⟩,⟨(R Z2054 u56 56),(R Z6894 u99 99),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3533,(R Z4940 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5020 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6002 u99 99),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2151,Z6947,Z2151,Z2151⟩,Z3594⟩,⟨⟨Z287,(R Z5339 u127 127),Z287,Z287⟩,⟨Z1349,Z6248,Z1349,Z1349⟩,⟨Z2407,(R Z7145 u99 99),Z2407,Z2407⟩,Z3823⟩,⟨⟨Z484,(R Z5540 u124 124),Z484,Z484⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6584,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7541,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4283 u109 109)⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5772 u124 124),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6802 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3318,(R (R Z4631 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5206 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R Z6060 u88 88),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R Z6987 u88 88),Z2198,Z2198⟩,Z3658⟩,⟨⟨(R u7 Z314 7),Z5383,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,Z6368,Z1391,Z1391⟩,⟨(R u80 Z2484 80),(R Z7223 u108 108),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3868⟩,⟨⟨(R u12 Z548 12),(R (R Z5579 u115 115) u124 124),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1726,(R Z6642 u99 99),Z1726,Z1726⟩,⟨(R u121 Z2955 121),Z7607,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4355⟩,⟨⟨Z882,(R (R Z5805 u114 114) u124 124),Z882,Z882⟩,⟨Z1972,(R Z6841 u99 99),Z1972,Z1972⟩,Z3378,(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5253 u100 100) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6126 u88 88),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2247,(R Z7031 u108 108),Z2247,Z2247⟩,Z3708⟩,⟨⟨(R u7 Z338 7),Z5424,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6440,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),(R Z7287 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4118 u127 127)⟩,⟨⟨Z620,(R (R Z5678 u100 100) u124 124),Z620,Z620⟩,⟨Z1819,Z6713,Z1819,Z1819⟩,⟨(R u57 Z3029 57),(R Z7707 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4420 u127 127)⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),Z6877,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3488,(R (R Z4731 u124 124) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5290 u109 109) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1302,Z6184,Z1302,Z1302⟩,⟨Z2308,Z7085,Z2308,Z2308⟩,Z3763⟩,⟨⟨(R u65 Z418 65),(R (R Z5487 u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6512 u88 88),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2806 126),Z7387,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4236 u115 115)⟩,⟨⟨(R u80 Z680 80),(R Z5715 u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1893,Z6745,Z1893,Z1893⟩,⟨(R u126 Z3205 126),Z7762,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4552 u127 127)⟩,⟨⟨Z1046,Z5956,Z1046,Z1046⟩,⟨(R u120 Z2064 120),Z6898,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3547,(R Z4950 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5040 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,Z6012,Z1121,Z1121⟩,⟨(R (R Z2162 u46 46) u58 58),Z6961,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3611⟩,⟨⟨Z294,(R (R Z5357 u100 100) u114 114),Z294,Z294⟩,⟨Z1372,Z6264,Z1372,Z1372⟩,⟨Z2423,Z7151,Z2423,Z2423⟩,Z3835⟩,⟨⟨(R Z488 u76 76),(R Z5557 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),(R Z6602 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2940 57),(R Z7557 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4292 u114 114)⟩,⟨⟨Z811,(R (R Z5781 u115 115) u124 124),Z811,Z811⟩,⟨Z1951,Z6813,Z1951,Z1951⟩,Z3322,(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5220 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R Z6076 u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2228,(R Z6997 u108 108),Z2228,Z2228⟩,Z3668⟩,⟨⟨(R u71 Z319 71),(R Z5393 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u12 Z1397 12),Z6400,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2507,(R (R Z7244 u88 88) u108 108),Z2507,Z2507⟩,Z3882⟩,⟨⟨(R u12 Z555 12),(R Z5653 u100 100),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1756,(R Z6660 u108 108),Z1756,Z1756⟩,⟨(R u121 Z2959 121),(R Z7623 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4366 u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z5812 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1976,(R Z6852 u108 108),Z1976,Z1976⟩,Z3386,(R (R Z4690 u114 114) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5266 u124 124),Z88,Z88⟩,⟨(R u57 Z1239 57),Z6136,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2251 12),Z7044,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3715⟩,⟨⟨(R u71 Z361 71),(R Z5430 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z6460,Z1485,Z1485⟩,⟨Z2735,Z7314,Z2735,Z2735⟩,Z4197⟩,⟨⟨Z631,(R (R (R Z5686 u100 100) u109 109) u127 127),Z631,Z631⟩,⟨Z1825,Z6723,Z1825,Z1825⟩,⟨(R u57 Z3033 57),(R (R Z7723 u88 88) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4488 u100 100)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5846 u115 115) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2019 71),Z6885,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3505,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5301 u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6200,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7107 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3780⟩,⟨⟨(R u65 Z428 65),(R (R Z5498 u114 114) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z6532 u88 88),Z1553,Z1553⟩,⟨(R u126 Z2818 126),Z7498,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4247 u124 124)⟩,⟨⟨(R u80 Z689 80),(R Z5736 u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1898,(R Z6753 u88 88),Z1898,Z1898⟩,⟨(R u126 Z3209 126),(R Z7798 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4567 u114 114)⟩,⟨⟨Z1058,Z5964,Z1058,Z1058⟩,⟨(R Z2078 u100 100),Z6907,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3564,(R Z4965 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5000 u100 100) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,Z5984,Z1075,Z1075⟩,⟨(R u121 Z2112 121),Z6918,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3572⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5308 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1336,Z6216,Z1336,Z1336⟩,⟨(R u126 Z2391 126),(R Z7119 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3801⟩,⟨⟨(R u12 Z452 12),(R Z5505 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1578 u32 32),(R Z6554 u108 108),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2848 u56 56),(R Z7516 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4252 u127 127)⟩,⟨⟨Z703,(R Z5748 u124 124),Z703,Z703⟩,⟨(R Z1922 u109 109),Z6759,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u64 Z3221 64),(R (R Z7823 u99 99) u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z4602 u115 115)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5052 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,Z6030,Z1127,Z1127⟩,⟨(R Z2185 u108 108),Z6974,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3642⟩,⟨⟨(R u7 Z302 7),(R Z5372 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1384,Z6284,Z1384,Z1384⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z7163 u108 108),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3854⟩,⟨⟨(R u12 Z503 12),(R (R Z5564 u109 109) u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1695 65),(R Z6616 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7588,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4310 u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5790 u109 109) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,(R Z6825 u108 108),Z1961,Z1961⟩,Z3352,Z4659⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5227 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),Z6104,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7012 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3679⟩,⟨⟨(R u71 Z328 71),(R (R Z5406 u114 114) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1421 96),Z6416,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2551 121),Z7266,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4060⟩,⟨⟨(R u12 Z566 12),(R Z5665 u100 100),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6680,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2964 121),Z7646,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4392 u109 109)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5826 u109 109) u114 114) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1987 7),Z6860,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3430,(R (R Z4706 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5278,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1268 121),Z6152,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2256,Z7056,Z2256,Z2256⟩,Z3735⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5471 u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1498,(R Z6480 u108 108),Z1498,Z1498⟩,⟨Z2758,Z7334,Z2758,Z2758⟩,Z4216⟩,⟨⟨Z652,(R (R (R Z5697 u100 100) u114 114) u127 127),Z652,Z652⟩,⟨Z1836,Z6731,Z1836,Z1836⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7744 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,Z4528⟩,⟨⟨(R (R u84 Z1017 84) u88 88),(R (R Z5858 u114 114) u124 124),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2043,Z6891,Z2043,Z2043⟩,Z3524,(R Z4935 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5016 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,Z5996,Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z6922,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3589⟩,⟨⟨Z269,(R Z5325 u124 124),Z269,Z269⟩,⟨Z1341,Z6232,Z1341,Z1341⟩,⟨Z2401,Z7132,Z2401,Z2401⟩,Z3808⟩,⟨⟨Z472,(R (R Z5527 u100 100) u115 115),Z472,Z472⟩,⟨(R (R Z1605 u79 79) u127 127),Z6572,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u120 Z2855 120),Z7530,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4274⟩,⟨⟨(R u7 Z722 7),(R Z5760 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,(R Z6775 u108 108),Z1928,Z1928⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7843 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z6048,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z6981,Z2189,Z2189⟩,Z3649⟩,⟨⟨(R u7 Z309 7),(R Z5380 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1388,(R Z6360 u88 88),Z1388,Z1388⟩,⟨Z2459,(R Z7211 u108 108),Z2459,Z2459⟩,Z3862⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5575 u114 114) u124 124),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1712,(R Z6634 u99 99),Z1712,Z1712⟩,⟨(R u121 Z2952 121),Z7592,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4340 u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z5796 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R Z6834 u88 88),Z1968,Z1968⟩,Z3372,(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5234 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6120,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2244,Z7024,Z2244,Z2244⟩,Z3694⟩,⟨⟨Z334,(R Z5413 u124 124),Z334,Z334⟩,⟨Z1461,Z6432,Z1461,Z1461⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7274 u99 99) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4114 u124 124)⟩,⟨⟨Z612,(R (R Z5672 u100 100) u109 109),Z612,Z612⟩,⟨Z1789,(R Z6698 u108 108),Z1789,Z1789⟩,⟨(R u57 Z3020 57),(R Z7692 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4415 u124 124)⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1995 7),Z6869,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3454,(R Z4718 u127 127)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5284 u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u121 Z1276 121),Z6168,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2260 12),(R Z7064 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3741⟩,⟨⟨(R u1 Z404 1),(R Z5480 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1536 126),(R Z6496 u88 88),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2769,Z7356,Z2769,Z2769⟩,(R Z4224 u109 109)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5704 u100 100) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1879,(R Z6741 u99 99),Z1879,Z1879⟩,⟨(R u126 Z3198 126),Z7754,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4547 u124 124)⟩,⟨⟨Z1032,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1032,Z1032⟩,⟨(R Z2055 u56 56),Z6895,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3534,(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5027 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R Z6004 u99 99),Z1108,Z1108⟩,⟨(R (R Z2157 u46 46) u58 58),Z6950,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3595⟩,⟨⟨Z289,(R Z5352 u100 100),Z289,Z289⟩,⟨Z1358,(R Z6252 u88 88),Z1358,Z1358⟩,⟨Z2413,Z7146,Z2413,Z2413⟩,Z3824⟩,⟨⟨Z485,(R Z5541 u127 127),Z485,Z485⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z6588 u108 108),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7542 u108 108),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4284 u109 109)⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z5773 u127 127),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6808,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3319,(R Z4635 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z5207 u127 127),Z35,Z35⟩,⟨(R u7 Z1143 7),Z6062,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6993,Z2207,Z2207⟩,Z3661⟩,⟨⟨(R u7 Z315 7),(R Z5388 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1392,Z6380,Z1392,Z1392⟩,⟨(R u80 Z2489 80),(R Z7227 u88 88),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3875⟩,⟨⟨(R u12 Z549 12),(R Z5582 u124 124),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1729,(R Z6644 u99 99),Z1729,Z1729⟩,⟨(R u121 Z2956 121),(R Z7608 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4362 u124 124)⟩,⟨⟨(R Z885 u20 20),(R (R Z5806 u114 114) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1973,Z6843,Z1973,Z1973⟩,Z3382,(R (R Z4686 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5256 u100 100) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z6128 u88 88),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2248,Z7037,Z2248,Z2248⟩,Z3710⟩,⟨⟨(R u7 Z340 7),(R Z5426 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6448,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),(R Z7289 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4120 u127 127)⟩,⟨⟨Z621,(R (R Z5679 u100 100) u127 127),Z621,Z621⟩,⟨Z1820,Z6717,Z1820,Z1820⟩,⟨(R u57 Z3030 57),(R (R Z7708 u88 88) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4472 u100 100)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5841 u114 114) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2012 71),(R Z6878 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3498,(R (R Z4732 u124 124) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z5291 u109 109) u127 127),Z194,Z194⟩,⟨(R (R Z1310 u30 30) u58 58),Z6188,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2310,Z7095,Z2310,Z2310⟩,Z3775⟩,⟨⟨(R u65 Z422 65),(R Z5492 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1544 126),(R Z6516 u88 88),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2807 126),(R Z7392 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4239⟩,⟨⟨(R u80 Z681 80),(R Z5717 u109 109),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1894,Z6747,Z1894,Z1894⟩,⟨(R u126 Z3206 126),(R Z7763 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4562⟩,⟨⟨Z1047,Z5958,Z1047,Z1047⟩,⟨(R u120 Z2070 120),Z6900,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3550,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5041 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u88 88),(R Z6014 u108 108),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2169,Z6965,Z2169,Z2169⟩,Z3613⟩,⟨⟨Z295,(R (R Z5361 u100 100) u124 124),Z295,Z295⟩,⟨Z1373,(R Z6268 u99 99),Z1373,Z1373⟩,⟨Z2427,(R Z7153 u99 99),Z2427,Z2427⟩,Z3837⟩,⟨⟨(R Z489 u76 76),(R Z5558 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u1 Z1666 1),(R Z6604 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),(R Z7561 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4299⟩,⟨⟨(R u1 Z814 1),(R (R Z5782 u115 115) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,(R Z6814 u108 108),Z1952,Z1952⟩,Z3326,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5221 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),Z6080,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2234,Z7003,Z2234,Z2234⟩,Z3670⟩,⟨⟨(R u71 Z321 71),(R (R Z5395 u109 109) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1398,Z6404,Z1398,Z1398⟩,⟨(R u57 Z2509 57),(R Z7250 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u12 Z556 12),(R Z5656 u100 100),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6664,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2960 121),(R Z7627 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4368 u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z5816 u124 124) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1977,(R Z6856 u99 99),Z1977,Z1977⟩,Z3388,(R (R Z4691 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5267 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),Z6138,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2252 12),Z7045,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3716⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5452 u100 100) u124 124),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1487,Z6464,Z1487,Z1487⟩,⟨(R (R Z2740 u54 54) u61 61),Z7320,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4200⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5687 u100 100) u114 114),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1827,(R Z6724 u99 99),Z1827,Z1827⟩,⟨(R u57 Z3034 57),(R (R Z7727 u88 88) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4491 u100 100) u114 114)⟩,⟨⟨(R u84 Z1010 84),(R Z5848 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),Z6887,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3506,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5302 u114 114) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6204,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7109,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3782⟩,⟨⟨(R u65 Z430 65),(R Z5499 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,Z6536,Z1566,Z1566⟩,⟨Z2825,Z7502,Z2825,Z2825⟩,(R Z4248 u124 124)⟩,⟨⟨(R u80 Z690 80),(R Z5737 u127 127),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1903,Z6754,Z1903,Z1903⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7799 u99 99) u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4575⟩,⟨⟨Z1070,Z5968,Z1070,Z1070⟩,⟨Z2083,Z6909,Z2083,Z2083⟩,Z3566,(R Z4977 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5001 u100 100) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5986 u88 88),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6919,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3574⟩,⟨⟨Z247,(R Z5309 u127 127),Z247,Z247⟩,⟨Z1337,(R Z6218 u108 108),Z1337,Z1337⟩,⟨(R u126 Z2393 126),(R Z7120 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3803⟩,⟨⟨(R u12 Z453 12),(R (R Z5508 u124 124) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 Z1580 96),(R Z6556 u108 108),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2849 u56 56),Z7525,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4256⟩,⟨⟨(R u7 Z716 7),(R (R Z5752 u124 124) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1923 u109 109),(R Z6760 u108 108),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3231,(R Z7824 u99 99),Z3231,Z3231⟩,(R Z4603 u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5053 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u88 88),Z6032,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2186 u108 108),(R Z6975 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3644⟩,⟨⟨(R u7 Z304 7),(R Z5376 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1385,Z6292,Z1385,Z1385⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7167 u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3858⟩,⟨⟨Z519,(R (R Z5565 u109 109) u127 127),Z519,Z519⟩,⟨(R u65 Z1703 65),Z6620,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2949 121),Z7589,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z5792 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,(R Z6829 u88 88),Z1962,Z1962⟩,Z3353,Z4660⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5230 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),Z6108,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7016 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3689⟩,⟨⟨(R u71 Z329 71),(R (R Z5407 u114 114) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6420,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7267,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z4068⟩,⟨⟨Z599,(R (R Z5666 u100 100) u114 114),Z599,Z599⟩,⟨Z1773,Z6688,Z1773,Z1773⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7647,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4396⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5827 u109 109) u114 114) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),(R Z6864 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443,(R (R Z4707 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5280 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1270 121),(R Z6154 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2257 12),(R Z7057 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3737⟩,⟨⟨Z387,(R Z5472 u127 127),Z387,Z387⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6484,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2761,Z7337,Z2761,Z2761⟩,Z4220⟩,⟨⟨Z657,(R (R (R Z5700 u100 100) u115 115) u124 124),Z657,Z657⟩,⟨(R Z1839 u52 52),Z6735,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7749 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4531 u114 114)⟩,⟨⟨Z1023,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1023,Z1023⟩,⟨Z2052,Z6892,Z2052,Z2052⟩,Z3527,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5017,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,Z5998,Z1088,Z1088⟩,⟨Z2136,Z6923,Z2136,Z2136⟩,Z3591⟩,⟨⟨Z270,(R Z5326 u127 127),Z270,Z270⟩,⟨Z1346,Z6240,Z1346,Z1346⟩,⟨Z2402,(R Z7133 u108 108),Z2402,Z2402⟩,Z3809⟩,⟨⟨Z476,(R (R Z5530 u100 100) u124 124),Z476,Z476⟩,⟨(R u96 Z1633 96),(R Z6576 u99 99),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7534,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4275⟩,⟨⟨(R u7 Z723 7),(R (R Z5766 u109 109) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,Z6794,Z1931,Z1931⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7850 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5203 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z6052,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,(R Z6982 u88 88),Z2194,Z2194⟩,Z3651⟩,⟨⟨(R u7 Z310 7),(R Z5381 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1389,Z6362,Z1389,Z1389⟩,⟨(R u64 Z2462 64),Z7212,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3864⟩,⟨⟨(R Z543 u76 76),(R (R Z5576 u114 114) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1723,(R Z6636 u99 99),Z1723,Z1723⟩,⟨(R u121 Z2953 121),(R Z7593 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4344⟩,⟨⟨Z859,(R Z5800 u124 124),Z859,Z859⟩,⟨Z1969,(R (R Z6835 u88 88) u108 108),Z1969,Z1969⟩,Z3373,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5248 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z6122,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z2245,Z7026,Z2245,Z2245⟩,Z3696⟩,⟨⟨(R u7 Z335 7),(R Z5414 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1464,(R Z6434 u108 108),Z1464,Z1464⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7278,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4115 u124 124)⟩,⟨⟨Z615,(R Z5673 u100 100),Z615,Z615⟩,⟨Z1790,(R Z6700 u108 108),Z1790,Z1790⟩,⟨(R u57 Z3021 57),(R (R Z7693 u88 88) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4416 u124 124)⟩,⟨⟨(R Z969 u115 115),(R (R Z5833 u109 109) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1996 7),(R Z6870 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3456,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5287 u109 109) u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1277 121),Z6172,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2261 12),Z7083,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3754⟩,⟨⟨(R u1 Z405 1),(R Z5484 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6500 u88 88),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2770,(R Z7358 u108 108),Z2770,Z2770⟩,Z4227⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5707 u100 100) u124 124) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1885,Z6743,Z1885,Z1885⟩,⟨(R u126 Z3199 126),(R Z7755 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4548 u124 124)⟩,⟨⟨Z1038,(R (R Z5871 u124 124) u127 127),Z1038,Z1038⟩,⟨(R Z2056 u56 56),Z6896,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3545,(R Z4947 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5034 u109 109) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,Z6008,Z1112,Z1112⟩,⟨(R (R Z2159 u46 46) u58 58),Z6953,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3596⟩,⟨⟨Z290,(R Z5353 u100 100),Z290,Z290⟩,⟨Z1364,Z6256,Z1364,Z1364⟩,⟨Z2415,Z7147,Z2415,Z2415⟩,Z3830⟩,⟨⟨Z486,(R Z5549 u124 124),Z486,Z486⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6592,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),(R Z7547 u99 99),(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,Z4288⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z5777 u114 114) u124 124),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6810,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3320,(R (R Z4643 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5217 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z6064,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z6995,Z2210,Z2210⟩,Z3663⟩,⟨⟨(R u7 Z317 7),(R Z5389 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1393,Z6384,Z1393,Z1393⟩,⟨(R u80 Z2495 80),(R Z7234 u108 108),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3880⟩,⟨⟨(R u12 Z550 12),(R Z5583 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1734,(R Z6652 u99 99),Z1734,Z1734⟩,⟨(R u121 Z2957 121),(R Z7613 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4363 u124 124)⟩,⟨⟨(R u84 Z891 84),(R (R Z5809 u115 115) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1974,(R Z6844 u108 108),Z1974,Z1974⟩,Z3384,(R (R Z4687 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5257 u100 100) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z6130,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u12 Z2249 12),Z7041,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3712⟩,⟨⟨(R u7 Z341 7),Z5427,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6452 u88 88),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),Z7308,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4192⟩,⟨⟨Z623,(R (R Z5680 u100 100) u109 109),Z623,Z623⟩,⟨Z1822,Z6719,Z1822,Z1822⟩,⟨(R u57 Z3031 57),(R (R (R Z7714 u88 88) u99 99) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5842 u114 114) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2013 71),(R Z6880 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3500,Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5296 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6192 u88 88),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7097,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3776⟩,⟨⟨(R u65 Z424 65),(R Z5493 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1545 126),(R (R Z6520 u88 88) u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7489,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4240⟩,⟨⟨(R u80 Z682 80),(R Z5723 u124 124),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1895,Z6751,Z1895,Z1895⟩,⟨(R u126 Z3207 126),(R Z7765 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4563⟩,⟨⟨Z1049,Z5960,Z1049,Z1049⟩,⟨(R u120 Z2072 120),Z6901,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3551,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5045 u114 114) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1124 u88 88),(R Z6016 u108 108),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2171,(R Z6971 u88 88),Z2171,Z2171⟩,Z3620⟩,⟨⟨Z296,(R (R Z5362 u100 100) u127 127),Z296,Z296⟩,⟨Z1375,Z6272,Z1375,Z1375⟩,⟨Z2432,(R (R Z7154 u99 99) u108 108),Z2432,Z2432⟩,Z3839⟩,⟨⟨(R Z490 u76 76),(R Z5559 u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1672 1),Z6608,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2945 57),(R Z7567 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4306 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z5784 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,(R Z6818 u88 88),Z1953,Z1953⟩,Z3328,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5223 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),Z6084,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2236 u99 99) u108 108),Z7006,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3671⟩,⟨⟨(R u71 Z322 71),(R (R Z5396 u109 109) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u12 Z1404 12),(R Z6408 u88 88),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u57 Z2512 57),(R Z7253 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3939⟩,⟨⟨(R u12 Z560 12),(R (R Z5661 u100 100) u124 124),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1760 u100 100),Z6672,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7633 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4384⟩,⟨⟨(R u84 Z904 84),(R (R Z5817 u109 109) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1981 7),Z6857,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3390,(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5275 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1244 57),(R Z6142 u99 99),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2253,(R Z7046 u99 99),Z2253,Z2253⟩,Z3718⟩,⟨⟨(R u71 Z364 71),(R (R Z5453 u100 100) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1495,(R Z6468 u99 99),Z1495,Z1495⟩,⟨(R (R Z2741 u54 54) u61 61),Z7322,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4207 u100 100)⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5691 u100 100) u124 124),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1829,Z6725,Z1829,Z1829⟩,⟨(R u121 Z3060 121),(R Z7741 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5849 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z2024 u99 99),Z6888,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3517,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5303 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1322,(R Z6206 u99 99),Z1322,Z1322⟩,⟨(R u126 Z2386 126),Z7110,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3783⟩,⟨⟨(R u65 Z431 65),(R (R Z5501 u115 115) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1569,(R Z6544 u99 99),Z1569,Z1569⟩,⟨Z2836,Z7503,Z2836,Z2836⟩,(R Z4249 u127 127)⟩,⟨⟨(R u80 Z691 80),(R (R Z5741 u114 114) u124 124),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1919 u109 109),Z6756,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u64 Z3217 64),(R Z7800 u99 99),(R u64 Z3217 64),(R u64 Z3217 64)⟩,(R Z4583 u124 124)⟩,⟨⟨Z1072,Z5974,Z1072,Z1072⟩,⟨(R u57 Z2086 57),Z6911,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3568,(R Z4991 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5010 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z5988 u88 88),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3581⟩,⟨⟨Z267,(R (R Z5312 u124 124) u127 127),Z267,Z267⟩,⟨Z1339,(R Z6220 u108 108),Z1339,Z1339⟩,⟨(R u126 Z2394 126),(R (R Z7124 u88 88) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3805⟩,⟨⟨(R u12 Z456 12),(R Z5521 u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u96 Z1581 96),Z6560,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2850 u56 56),Z7526,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4260⟩,⟨⟨(R u7 Z719 7),Z5754,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,Z6761,Z1924,Z1924⟩,⟨(R Z3237 u61 61),(R (R Z7827 u99 99) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩,Z4607⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5056 u124 124) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z6036,Z1129,Z1129⟩,⟨Z2187,Z6976,Z2187,Z2187⟩,Z3645⟩,⟨⟨(R u7 Z306 7),(R Z5377 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1386,Z6352,Z1386,Z1386⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7176,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3859⟩,⟨⟨Z535,(R Z5570 u124 124),Z535,Z535⟩,⟨(R u65 Z1704 65),Z6628,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2950 121),(R Z7590 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4312 u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5794 u109 109) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z6831 u88 88),Z1963,Z1963⟩,Z3357,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5231,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),Z6116,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2241 u99 99),(R (R Z7018 u99 99) u108 108),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3690⟩,⟨⟨(R u71 Z332 71),(R (R Z5410 u115 115) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z6424 u99 99),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7268 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4082⟩,⟨⟨Z602,(R (R Z5670 u100 100) u124 124),Z602,Z602⟩,⟨Z1787,(R Z6690 u108 108),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7648 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4406⟩,⟨⟨(R Z942 u20 20),(R (R Z5828 u109 109) u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z6865 u99 99) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3446,(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5281,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1271 121),(R Z6156 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2258 12),Z7058,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3738⟩,⟨⟨(R u1 Z392 1),Z5474,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1533 126),Z6492,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2766,(R (R Z7349 u88 88) u108 108),Z2766,Z2766⟩,(R Z4221 u109 109)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5701 u100 100) u115 115) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1842 u52 52),Z6738,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7750 u99 99) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4539⟩,⟨⟨Z1025,(R (R Z5864 u115 115) u124 124),Z1025,Z1025⟩,⟨(R Z2053 u56 56),Z6893,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3531,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5019 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6000,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2138,Z6926,Z2138,Z2138⟩,Z3593⟩,⟨⟨Z271,(R Z5338 u124 124),Z271,Z271⟩,⟨Z1347,Z6244,Z1347,Z1347⟩,⟨Z2404,Z7136,Z2404,Z2404⟩,Z3818⟩,⟨⟨Z483,(R (R Z5531 u100 100) u127 127),Z483,Z483⟩,⟨(R u96 (R u80 Z1635 80) 96),Z6580,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7539 u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4276⟩,⟨⟨(R u7 Z725 7),(R Z5768 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,(R Z6795 u88 88),Z1937,Z1937⟩,Z3317,(R (R Z4627 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5204,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z6056,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z6983 u88 88),Z2196,Z2196⟩,Z3656⟩,⟨⟨(R u7 Z311 7),(R Z5382 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1390,Z6364,Z1390,Z1390⟩,⟨Z2482,Z7217,Z2482,Z2482⟩,Z3866⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5577 u115 115),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1724,(R (R Z6638 u99 99) u108 108),Z1724,Z1724⟩,⟨(R u121 Z2954 121),Z7594,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4354⟩,⟨⟨Z864,(R Z5801 u127 127),Z864,Z864⟩,⟨Z1971,Z6840,Z1971,Z1971⟩,Z3375,(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5249 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6124,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u12 Z2246 12),(R Z7027 u108 108),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3707⟩,⟨⟨(R u7 Z337 7),(R (R Z5417 u124 124) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6436 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2632,(R Z7283 u108 108),Z2632,Z2632⟩,(R Z4116 u124 124)⟩,⟨⟨Z618,(R Z5676 u100 100),Z618,Z618⟩,⟨Z1791,Z6708,Z1791,Z1791⟩,⟨(R u57 Z3022 57),(R (R Z7705 u88 88) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4419 u127 127)⟩,⟨⟨(R u84 Z998 84),(R (R Z5834 u109 109) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),(R Z6874 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3458,(R (R Z4730 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5288 u109 109),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1288,Z6180,Z1288,Z1288⟩,⟨(R u12 Z2262 12),(R Z7084 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3756⟩,⟨⟨(R u65 Z415 65),(R (R Z5486 u109 109) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z6508 u88 88) u99 99),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7377 u99 99),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4228⟩,⟨⟨(R u80 Z679 80),Z5710,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1888,(R Z6744 u108 108),Z1888,Z1888⟩,⟨(R u126 Z3204 126),(R Z7759 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4550 u127 127)⟩,⟨⟨Z1044,Z5954,Z1044,Z1044⟩,⟨(R u120 Z2059 120),(R Z6897 u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3546,Z4948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5037 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,Z6010,Z1119,Z1119⟩,⟨(R (R Z2161 u46 46) u58 58),Z6959,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3610⟩,⟨⟨Z293,(R Z5354 u100 100),Z293,Z293⟩,⟨Z1370,Z6260,Z1370,Z1370⟩,⟨Z2417,(R Z7148 u108 108),Z2417,Z2417⟩,Z3833⟩,⟨⟨(R Z487 u76 76),(R Z5551 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1659,Z6600,Z1659,Z1659⟩,⟨(R u57 Z2939 57),(R (R Z7548 u99 99) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z5778 u114 114) u127 127),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6811 u99 99),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3321,(R (R Z4644 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5218,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z6068,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z6996,Z2212,Z2212⟩,Z3665⟩,⟨⟨(R u71 Z318 71),(R Z5390 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1394,Z6392,Z1394,Z1394⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7240 u88 88),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3881⟩,⟨⟨(R u12 Z554 12),(R (R Z5586 u124 124) u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1743,Z6656,Z1743,Z1743⟩,⟨(R u121 Z2958 121),(R (R Z7614 u99 99) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4364 u124 124)⟩,⟨⟨(R u84 Z892 84),(R (R Z5810 u115 115) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1975,Z6847,Z1975,Z1975⟩,Z3385,(R (R Z4688 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5258,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,Z6132,Z1235,Z1235⟩,⟨Z2250,Z7043,Z2250,Z2250⟩,Z3713⟩,⟨⟨(R u7 Z344 7),(R Z5429 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1476,Z6456,Z1476,Z1476⟩,⟨Z2719,(R Z7309 u88 88),Z2719,Z2719⟩,Z4196⟩,⟨⟨Z625,(R (R (R Z5685 u100 100) u109 109) u124 124),Z625,Z625⟩,⟨Z1823,(R Z6720 u88 88),Z1823,Z1823⟩,⟨(R u57 Z3032 57),(R (R Z7719 u88 88) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5845 u115 115) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2018 71),Z6884,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3501,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5297 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1312 u58 58),Z6196,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7099,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3778⟩,⟨⟨(R u65 Z427 65),(R (R Z5497 u114 114) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R Z6524 u88 88),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7491,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4246 u124 124)⟩,⟨⟨Z683,(R (R Z5730 u109 109) u124 124),Z683,Z683⟩,⟨Z1897,Z6752,Z1897,Z1897⟩,⟨(R u126 Z3208 126),(R Z7791 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4564⟩,⟨⟨Z1056,Z5962,Z1056,Z1056⟩,⟨(R u120 Z2076 120),Z6905,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3563,(R Z4964 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5046 u114 114) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1125 u88 88),Z6020,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2180,Z6972,Z2180,Z2180⟩,Z3633⟩,⟨⟨Z297,(R Z5367 u114 114),Z297,Z297⟩,⟨Z1378,Z6276,Z1378,Z1378⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7155 u99 99),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3840⟩,⟨⟨(R Z492 u76 76),(R (R Z5561 u109 109) u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1692 65),Z6612,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2946 57),Z7568,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4307 u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z5785 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R Z6822 u99 99),Z1954,Z1954⟩,Z3333,(R Z4652 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5224,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z6092,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7009 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3675⟩,⟨⟨(R u71 Z325 71),(R Z5401 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u12 Z1410 12),Z6410,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u57 Z2518 57),Z7256,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4056⟩,⟨⟨(R u12 Z561 12),(R (R Z5662 u100 100) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6674 u108 108),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2962 121),(R Z7634 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4388⟩,⟨⟨(R Z915 u114 114),(R (R Z5821 u109 109) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1984 7),Z6858,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3422,(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5276 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6144 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z7047,Z2254,Z2254⟩,Z3722⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5462 u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1496,Z6472,Z1496,Z1496⟩,⟨(R (R Z2744 u54 54) u61 61),Z7326,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4211⟩,⟨⟨(R Z650 u109 109),(R (R Z5692 u100 100) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1831,Z6726,Z1831,Z1831⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z7742,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5852 u124 124) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2030,Z6889,Z2030,Z2030⟩,Z3519,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5305 u115 115) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1326,(R Z6208 u99 99),Z1326,Z1326⟩,⟨(R u126 Z2388 126),(R Z7114 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3784⟩,⟨⟨Z436,(R (R Z5502 u115 115) u127 127),Z436,Z436⟩,⟨(R Z1574 u32 32),Z6548,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2837,Z7506,Z2837,Z2837⟩,(R Z4250 u127 127)⟩,⟨⟨(R u80 Z692 80),(R (R Z5745 u115 115) u124 124),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1920,(R Z6757 u99 99),Z1920,Z1920⟩,⟨(R u64 Z3219 64),(R Z7808 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R Z4584 u124 124)⟩,⟨⟨Z1073,Z5976,Z1073,Z1073⟩,⟨(R u57 Z2089 57),Z6912,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3569,(R Z4992 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27622 ok27622)
