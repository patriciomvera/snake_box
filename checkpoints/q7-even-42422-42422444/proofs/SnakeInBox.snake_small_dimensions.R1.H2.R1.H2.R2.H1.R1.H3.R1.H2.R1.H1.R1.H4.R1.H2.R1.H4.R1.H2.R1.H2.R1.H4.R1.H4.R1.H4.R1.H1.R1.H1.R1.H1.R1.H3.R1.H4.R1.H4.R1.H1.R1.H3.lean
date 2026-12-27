import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s22807 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1053968763756265512) (lf 548883) (lf 548883)) (node (lf 16107577516) (lf 1103472078725873686) (lf 16107577516) (lf 16107577516)) (lf 2040025) (lf 3211543)) (node (node (lf 1204243) (lf 981896874993221684) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 828752500516749320) (lf 13356277955) (lf 13356277955)) (lf 1013431976714764448) (lf 3506533)) (node (node (lf 10671579283) (lf 9371999931821271629878) (lf 10671579283) (lf 10671579283)) (node (lf 129207314784459) (lf 828753600967917590) (lf 129207314784459) (lf 129207314784459)) (lf 1071986469458690218) (lf 3489988636)) (node (node (lf 1324114368224616482) (lf 8855446079352376918102) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 14295916691) (lf 1071957878195994672) (lf 14295916691) (lf 14295916691)) (lf 1859795) (lf 1035951066443415580))) (node (node (node (lf 4630618117) (lf 1053936877918650412) (lf 4630618117) (lf 4630618117)) (node (lf 34638307581975) (lf 1103473179177041956) (lf 34638307581975) (lf 34638307581975)) (lf 990912328639266970) (lf 3391797)) (node (node (lf 46732801187861) (lf 1080981565829988404) (lf 46732801187861) (lf 46732801187861)) (node (lf 14295802051) (lf 8781587002582412951560) (lf 14295802051) (lf 14295802051)) (lf 15772442787) (lf 3482023)) (node (node (lf 14966595743) (lf 1026938369496236096) (lf 14966595743) (lf 14966595743)) (node (lf 121510062301387) (lf 828753601639006240) (lf 121510062301387) (lf 121510062301387)) (lf 69826572574823) (lf 1080958476085461020)) (node (node (lf 163830185680930) (lf 8855491120846208843872) (lf 163830185680930) (lf 163830185680930)) (node (lf 121510330671253) (lf 999910180299456586) (lf 121510330671253) (lf 121510330671253)) (lf 7986798647) (lf 819749693805658152))) (node (node (node (lf 1122313) (lf 9150539918246993887276) (lf 1122313) (lf 1122313)) (node (lf 16711622839) (lf 134702523875376) (lf 16711622839) (lf 16711622839)) (lf 123710025195727) (lf 3293511)) (node (node (lf 118209782145171) (lf 1035953265466703924) (lf 118209782145171) (lf 118209782145171)) (node (lf 1468229559387742274) (lf 7969732107153134878732) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 13208400238163494748198) (lf 3416479)) (node (node (lf 2886000675) (lf 1117018059967332416) (lf 2886000675) (lf 2886000675)) (node (lf 14027448523) (lf 7674638258362913259556) (lf 14027448523) (lf 14027448523)) (lf 9372026984762366017710) (lf 1008906378532012060)) (node (node (lf 3020201997) (lf 1103472077786349576) (lf 3020201997) (lf 3020201997)) (lf 122609976533143) (lf 16712130745) (lf 126450682724392))) (node (node (node (lf 1695883) (lf 1053942375476805684) (lf 1695883) (lf 1695883)) (node (lf 1564735) (lf 1103492972534120516) (lf 1564735) (lf 1564735)) (lf 9371954918370892693662) (lf 3359067)) (node (node (lf 14563844233) (lf 1035927976698970166) (lf 14563844233) (lf 14563844233)) (node (lf 1777861) (lf 7969732111551181389844) (lf 1777861) (lf 1777861)) (lf 1974501) (lf 117656804573224)) (node (node (lf 55528088969221) (lf 9150548947436481200212) (lf 55528088969221) (lf 55528088969221)) (node (lf 15101206735) (lf 882806693175001126) (lf 15101206735) (lf 15101206735)) (lf 16174948529) (lf 1053958868151468060)) (node (node (lf 16040468655) (lf 134702523580428) (lf 16040468655) (lf 16040468655)) (lf 14564384981) (lf 140204243271870) (lf 963886874261880872)))) (node (node (node (node (lf 1335429) (lf 1144042956669141032) (lf 1335429) (lf 1335429)) (node (lf 3691405331) (lf 1103496267982045206) (lf 3691405331) (lf 3691405331)) (lf 1558297154224209946) (lf 3244315)) (node (node (lf 10134659219) (lf 963886874261880884) (lf 10134659219) (lf 10134659219)) (node (lf 15235342531) (lf 828753600028393480) (lf 15235342531) (lf 15235342531)) (lf 1859683) (lf 3424615)) (node (node (lf 18143888236565) (lf 981896874993221696) (lf 18143888236565) (lf 18143888236565)) (node (lf 8043708269824413548682) (lf 936849887629803542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906726117) (lf 123151745089564)) (node (node (lf 1035923583015338118) (lf 9150611998930776129622) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043744303020015894674) (lf 891817192172601406) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053) (lf 1144037459110920220))) (node (node (node (lf 10000343173) (lf 8412535047308448284716) (lf 10000343173) (lf 10000343173)) (node (lf 11437512780695877238806) (lf 1103490771363348516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14832853197) (lf 3359031)) (node (node (lf 116558232961156) (lf 1026940568519524404) (lf 116558232961156) (lf 116558232961156)) (node (lf 13758931077) (lf 6493920523659648335884) (lf 13758931077) (lf 13758931077)) (lf 195719848542244) (lf 3424627)) (node (node (lf 12819095703) (lf 1144031961552699456) (lf 12819095703) (lf 12819095703)) (node (lf 121509793849485) (lf 972878685319921696) (lf 121509793849485) (lf 121509793849485)) (lf 132507192090831) (lf 112155286732828)) (node (node (lf 11611234467) (lf 8855473108646722584676) (lf 11611234467) (lf 11611234467)) (node (lf 9003002017000365523092) (lf 999917876880851032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130743) (lf 1026915279751708712))) (node (node (node (lf 1269899) (lf 8412724198492798189612) (lf 1269899) (lf 1269899)) (node (lf 12819194011) (lf 1103492971191943216) (lf 12819194011) (lf 12819194011)) (lf 140202833862871) (lf 3391821)) (node (node (lf 12416376981) (lf 1053968763756265524) (lf 12416376981) (lf 12416376981)) (node (lf 15503909063) (lf 909828289194442764) (lf 15503909063) (lf 15503909063)) (lf 15503777959) (lf 3441023)) (node (node (lf 15235063971) (lf 1144040757645852736) (lf 15235063971) (lf 15235063971)) (node (lf 13893198023) (lf 891813892295540772) (lf 13893198023) (lf 13893198023)) (lf 9372022478413690945710) (lf 119852807749660)) (node (node (lf 130303739125901) (lf 134702523547656) (lf 130303739125901) (lf 130303739125901)) (lf 9076770979996205891734) (lf 2007261) (lf 100059853537320))) (node (node (node (lf 1695919) (lf 112155286831156) (lf 1695919) (lf 1695919)) (node (lf 17114325175) (lf 1103500669249847366) (lf 17114325175) (lf 17114325175)) (lf 53332690018337) (lf 3490139)) (node (node (lf 14564139169) (lf 1144014369366474806) (lf 14564139169) (lf 14564139169)) (node (lf 1777801) (lf 7674638249566820237332) (lf 1777801) (lf 1777801)) (lf 1925227) (lf 117657073008692)) (node (node (lf 88255274414891845003001860) (lf 8855446078252865290324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16174948557) (lf 972878685722574886) (lf 16174948557) (lf 16174948557)) (lf 974899) (lf 981902372551442460)) (node (node (lf 12819226791) (lf 1103466581033435156) (lf 12819226791) (lf 12819226791)) (lf 136904298930391) (lf 3227907) (lf 1144030862041055272)))) (node (node (node (node (lf 1204363) (lf 94562295382060) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1103472079396962336) (lf 1466531) (lf 1466531)) (lf 121510733439179) (lf 3309863)) (node (node (lf 10403111059) (lf 1053958868151468084) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 891813890416492552) (lf 1613893) (lf 1613893)) (lf 15504023779) (lf 3441003)) (node (node (lf 1946378261) (lf 1117004865827602496) (lf 1946378261) (lf 1946378261)) (node (lf 8634058124478159274122) (lf 8191291199919214952470) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175177933) (lf 94561490010140)) (node (node (lf 26940786663461) (lf 9372062999808240975958) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734814781461) (lf 1071961177267748926) (lf 46734814781461) (lf 46734814781461)) (lf 8523817079) (lf 1144040757645852700))) (node (node (node (lf 13221601413) (lf 981879282807078956) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 1103478676869480486) (lf 101717107859607) (lf 101717107859607)) (lf 1008927827197329612) (lf 3350935)) (node (node (lf 152837888065559) (lf 1117012562409111604) (lf 152837888065559) (lf 152837888065559)) (node (lf 117111747289221) (lf 7305577262904345001996) (lf 117111747289221) (lf 117111747289221)) (lf 15369789637) (lf 3408249)) (node (node (lf 1318945) (lf 1144034160575987776) (lf 1318945) (lf 1318945)) (node (lf 121510062301325) (lf 8191210140623480274976) (lf 121510062301325) (lf 121510062301325)) (lf 140203907735727) (lf 123151745187868)) (node (node (lf 8633859947400709554314) (lf 9372026978707803340900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232775720983) (lf 7969930293024530235454) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975) (lf 1116987273641295912))) (node (node (node (lf 42334217805837) (lf 9150611975841031946284) (lf 42334217805837) (lf 42334217805837)) (node (lf 12752076954) (lf 1103512762401538096) (lf 12752076954) (lf 12752076954)) (lf 140202699612375) (lf 3391829)) (node (node (lf 14563942551) (lf 1080992560946430004) (lf 14563942551) (lf 14563942551)) (node (lf 14027382981) (lf 7674521155976508391444) (lf 14027382981) (lf 14027382981)) (lf 9076870067985174806694) (lf 9060024348)) (node (node (lf 12013887651) (lf 8265096220299510841420) (lf 12013887651) (lf 12013887651)) (node (lf 16040714439) (lf 999900283352629284) (lf 16040714439) (lf 16040714439)) (lf 202317723713584) (lf 128649974513692)) (node (node (lf 792728653582860428) (lf 1103492968507588616) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332287348821) (lf 69826438225983) (lf 117653516058664))) (node (node (node (lf 401421) (lf 123151745286196) (lf 401421) (lf 401421)) (node (lf 140200551833759) (lf 1103503968455868496) (lf 140200551833759) (lf 140200551833759)) (lf 1585320401457315872) (lf 3440993)) (node (node (lf 972878685320429716) (lf 8486466144289054965814) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1486237360156401730) (lf 7674701299961603538964) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 1630363545429098538) (lf 963886877550231636)) (node (node (lf 125355869642914) (lf 8855473099850629562452) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728595) (lf 7969930279830390702118) (lf 1728595) (lf 1728595)) (lf 1666396739890462770) (lf 1008926169741606940)) (node (node (lf 35737416605737) (lf 1103475377126588436) (lf 35737416605737) (lf 35737416605737)) (lf 16711885015) (lf 3449251) (lf 1144031961552699432)))) (node (node (node (node (lf 1597587) (lf 981879282806980652) (lf 1597587) (lf 1597587)) (node (lf 1387137825643986964) (lf 1103490771094913056) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 120410684874907) (lf 3457321)) (node (node (lf 14161240211) (lf 981902372551442484) (lf 14161240211) (lf 14161240211)) (node (lf 55530505150469) (lf 7674701293364533772296) (lf 55530505150469) (lf 55530505150469)) (lf 15772475619) (lf 3375473)) (node (node (lf 1946329101) (lf 1026937269984591936) (lf 1946329101) (lf 1946329101)) (node (lf 42336231399437) (lf 7674593216869081333786) (lf 42336231399437) (lf 42336231399437)) (lf 15906480301) (lf 981879282806915100)) (node (node (lf 1333091880732508196) (lf 9372063002007264231514) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531270608053633044) (lf 936857586492899398) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8523800679) (lf 1117024657037197340))) (node (node (node (lf 1122439) (lf 1080958476085624876) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925142) (lf 1103500667102363686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825498701911) (lf 3227973)) (node (node (lf 12282224791) (lf 1053965465221333044) (lf 12282224791) (lf 12282224791)) (node (lf 1630279) (lf 828747003226963980) (lf 1630279) (lf 1630279)) (lf 61029808365639) (lf 3506553)) (node (node (lf 15033704606) (lf 1117015860944044096) (lf 15033704606) (lf 15033704606)) (node (lf 8707800064226900869260) (lf 8191291205416773091360) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773485231) (lf 131948911951900)) (node (node (lf 3020251173) (lf 1103458883646619656) (lf 3020251173) (lf 3020251173)) (node (lf 103367511432038939215151174) (lf 8191327254005001420868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 206716307161176) (lf 116553870114856))) (node (node (node (lf 918828891447050372) (lf 100059853537332) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532509) (lf 134704134553680) (lf 532509) (lf 532509)) (lf 9371954918371161194702) (lf 3424599)) (node (node (lf 10805747849) (lf 1144046255204073524) (lf 10805747849) (lf 10805747849)) (node (lf 14027382921) (lf 828750302298767380) (lf 14027382921) (lf 14027382921)) (lf 16712081639) (lf 9328656412)) (node (node (lf 55528088969251) (lf 9150593979034708475980) (lf 55528088969251) (lf 55528088969251)) (node (lf 6510223437) (lf 8191291207615796346916) (lf 6510223437) (lf 6510223437)) (lf 16175194321) (lf 963886874261880860)) (node (node (lf 1062946280693858444) (lf 1103512759717183496) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1549291054346977364) (lf 140204310388959) (lf 131948912050216))) (node (node (node (lf 663561) (lf 131948912050228) (lf 663561) (lf 663561)) (node (lf 4362477601) (lf 7674512142180183867400) (lf 4362477601) (lf 4362477601)) (lf 123710025179297) (lf 3375461)) (node (node (lf 1269787) (lf 8855464076158700388406) (lf 1269787) (lf 1269787)) (node (lf 120410416455883) (lf 7674566193072293806102) (lf 120410416455883) (lf 120410416455883)) (lf 131407546245323) (lf 1008923973604081750)) (node (node (lf 125355869642884) (lf 9150666041026793046100) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107586579) (lf 909828291610361904) (lf 6107586579) (lf 6107586579)) (lf 2007219) (lf 1080983764853276700)) (node (node (lf 7583703081) (lf 1103490770289606676) (lf 7583703081) (lf 7583703081)) (lf 1777877) (lf 3383707) (lf 1035953265466703912))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1080990361923141672) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1466419) (lf 1103473178237517846) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3227927)) (node (node (lf 1543675923) (lf 1008918473160097844) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 7305649318299359805448) (lf 13624713411) (lf 13624713411)) (lf 1013431976714698912) (lf 3539301)) (node (node (lf 14698143899) (lf 9150666024534118629430) (lf 14698143899) (lf 14698143899)) (node (lf 129206509461699) (lf 7674593214670058078230) (lf 129206509461699) (lf 129206509461699)) (lf 1071986469458493610) (lf 4295295004)) (node (node (lf 1324114369164140578) (lf 9150593984532266614870) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14698602707) (lf 7674701315354766327856) (lf 14698602707) (lf 14698602707)) (lf 1859763) (lf 1053965465221333020))) (node (node (node (lf 4630683653) (lf 1080958476085526572) (lf 4630683653) (lf 4630683653)) (node (lf 65424633159703) (lf 1103475378200330276) (lf 65424633159703) (lf 65424633159703)) (lf 999919527894007962) (lf 3473717)) (node (node (lf 10182836931262867980292) (lf 1117010363385823284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125908377182403) (lf 5534689831825006821388) (lf 125908377182403) (lf 125908377182403)) (lf 8634112179769926238370) (lf 3506545)) (node (node (lf 10671579287) (lf 1035945568885194816) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082829) (lf 7674593220167616217120) (lf 114912724082829) (lf 114912724082829)) (lf 69826438324327) (lf 1116987273641295900)) (node (node (lf 1342130966025822242) (lf 9150666047623862812768) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 9003002018649834406084) (lf 972891881070067792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114800375) (lf 94562295316520))) (node (node (node (lf 145138219294724) (lf 8412679162496524402732) (lf 145138219294724) (lf 145138219294724)) (node (lf 16644513974) (lf 1103486374122078256) (lf 16644513974) (lf 16644513974)) (lf 140202833862875) (lf 3342663)) (node (node (lf 7896026205551422750854) (lf 1080989262411497524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13893165251) (lf 828753600296828940) (lf 13893165251) (lf 13893165251)) (lf 15504007335) (lf 3359103)) (node (node (lf 11208532131) (lf 1144039658134208576) (lf 11208532131) (lf 11208532131)) (node (lf 14027448519) (lf 7969786163542802956324) (lf 14027448519) (lf 14027448519)) (lf 8855513644349823500462) (lf 112155286831132)) (node (node (lf 97318390292645) (lf 1103473177297993736) (lf 97318390292645) (lf 97318390292645)) (lf 9076798002144061571270) (lf 16711884985) (lf 131948911951912))) (node (node (node (lf 1695879) (lf 1080963973643681844) (lf 1695879) (lf 1695879)) (node (lf 69823350956087) (lf 1103496271069052996) (lf 69823350956087) (lf 69823350956087)) (lf 9371950412022486253726) (lf 3391835)) (node (node (lf 14564139157) (lf 1053942375476887606) (lf 14564139157) (lf 14564139157)) (node (lf 1613961) (lf 828753600833699860) (lf 1613961) (lf 1613961)) (lf 2040037) (lf 9060220980)) (node (node (lf 55528894341157) (lf 9371909876321398472788) (lf 55528894341157) (lf 55528894341157)) (node (lf 16174948559) (lf 891813892429758502) (lf 16174948559) (lf 16174948559)) (lf 1085498367919390896) (lf 1080980466318344220)) (node (node (lf 11745452199) (lf 1103496267310956556) (lf 11745452199) (lf 11745452199)) (lf 136903762043093) (lf 140204243140798) (lf 1008922871206674472)))) (node (node (node (node (lf 1597573) (lf 1144046255204073512) (lf 1597573) (lf 1597573)) (node (lf 1499315) (lf 1103500666028621846) (lf 1499315) (lf 1499315)) (lf 1558295504352788506) (lf 3195173)) (node (node (lf 10403094675) (lf 981901273039798324) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 7674593206973476683784) (lf 14161633475) (lf 14161633475)) (lf 6913040483) (lf 3457383)) (node (node (lf 18143888236557) (lf 1008918473160097856) (lf 18143888236557) (lf 18143888236557)) (node (lf 8634004080183119200394) (lf 972878684648833046) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726093) (lf 125351036780572)) (node (node (lf 1035927981061849222) (lf 9371972927815693402198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1744981) (lf 936853188446388286) (lf 1744981) (lf 1744981)) (lf 2007269) (lf 1080989262411497500))) (node (node (node (lf 11074084997) (lf 9150404810258172526636) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 1103496268921569316) (lf 101717107957927) (lf 101717107957927)) (lf 15101305045) (lf 3424567)) (node (node (lf 1237015) (lf 1035947767908483124) (lf 1237015) (lf 1237015)) (node (lf 15369674949) (lf 828743704692031500) (lf 15369674949) (lf 15369674949)) (lf 1603336999258325028) (lf 3506547)) (node (node (lf 14966579351) (lf 1008926169741606976) (lf 14966579351) (lf 14966579351)) (node (lf 130305886871693) (lf 999900283084193824) (lf 130305886871693) (lf 130305886871693)) (lf 132507192090799) (lf 116553870114844)) (node (node (lf 129204227498147) (lf 9371981942711529554020) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002018649834291348) (lf 1071975470918910040) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114783975) (lf 1035922479140667432))) (node (node (node (lf 1400971) (lf 9150593961442522431532) (lf 1400971) (lf 1400971)) (node (lf 12013887643) (lf 1103496269726875696) (lf 12013887643) (lf 12013887643)) (lf 123710025162911) (lf 3457357)) (node (node (lf 14563860629) (lf 1080990361923141684) (lf 14563860629) (lf 14563860629)) (node (lf 127008023044291) (lf 936849886958714892) (lf 127008023044291) (lf 127008023044291)) (lf 131407143526567) (lf 3473791)) (node (node (lf 11476983971) (lf 1080992560946430016) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 909828290805055524) (lf 14966972619) (lf 14966972619)) (lf 1974385) (lf 123151745286172)) (node (node (lf 97318390243469) (lf 1103486371437723656) (lf 97318390243469) (lf 97318390243469)) (lf 9076798002144061472918) (lf 1941725) (lf 963870381587218472))) (node (node (node (lf 927837191354269830) (lf 116553870213172) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 17114325167) (lf 1103503967784779846) (lf 17114325167) (lf 17114325167)) (lf 53332689952801) (lf 3277151)) (node (node (lf 14564139145) (lf 9150503894947532996662) (lf 14564139145) (lf 14564139145)) (node (lf 972891882010476680) (lf 936849887495585812) (lf 972891882010476680) (lf 972891882010476680)) (lf 61030076801099) (lf 125353654517812)) (node (node (lf 125905692565667) (lf 9371954912317672259668) (lf 125905692565667) (lf 125905692565667)) (node (lf 132506252353741) (lf 999900283486847014) (lf 132506252353741) (lf 132506252353741)) (lf 811091) (lf 1008923970718318620)) (node (node (lf 16040452263) (lf 1103469879568367636) (lf 16040452263) (lf 16040452263)) (lf 15101272279) (lf 3260675) (lf 1008923970718318632)))) (node (node (node (node (lf 1335435) (lf 918828887084269612) (lf 1335435) (lf 1335435)) (node (lf 1466515) (lf 1103478676466827296) (lf 1466515) (lf 1466515)) (lf 121510733373595) (lf 3326247)) (node (node (lf 12013723795) (lf 1080980466318344244) (lf 12013723795) (lf 12013723795)) (node (lf 55530505150531) (lf 936849886690279432) (lf 55530505150531) (lf 55530505150531)) (lf 15772459235) (lf 3457387)) (node (node (lf 1946378253) (lf 1144026463994478656) (lf 1946378253) (lf 1946378253)) (node (lf 1679437) (lf 828750302701420570) (lf 1679437) (lf 1679437)) (lf 16175177901) (lf 94562295316508)) (node (node (lf 22542605918217) (lf 9150593986731289870426) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 909834889216999492) (lf 48933972254741) (lf 48933972254741)) (lf 8121147495) (lf 1080992560946429980))) (node (node (node (lf 11074183301) (lf 1008900880973955116) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841239) (lf 134702523793446) (lf 105015642841239) (lf 105015642841239)) (lf 1826911) (lf 3547567)) (node (node (lf 10671546515) (lf 1144034160575987764) (lf 10671546515) (lf 10671546515)) (node (lf 125907840311429) (lf 7674512144379207122956) (lf 125907840311429) (lf 125907840311429)) (lf 15369543845) (lf 3424633)) (node (node (lf 53330676293661) (lf 1026943867054456896) (lf 53330676293661) (lf 53330676293661)) (node (lf 121509793800333) (lf 7674728328156437577760) (lf 121509793800333) (lf 121509793800333)) (lf 140203773485287) (lf 125351036878876)) (node (node (lf 1417261) (lf 9372063008604333998182) (lf 1417261) (lf 1417261)) (node (lf 65426915254343) (lf 8191291221909447508030) (lf 65426915254343) (lf 65426915254343)) (lf 16577781943) (lf 1144008871808172072))) (node (node (node (lf 112711552835717) (lf 9371972904725949218860) (lf 112711552835717) (lf 112711552835717)) (node (lf 11946770586) (lf 134702926594110) (lf 11946770586) (lf 11946770586)) (lf 140202699612319) (lf 3424597)) (node (node (lf 12416376969) (lf 1117021358502264884) (lf 12416376969) (lf 12416376969)) (node (lf 1630405) (lf 828747003763834900) (lf 1630405) (lf 1630405)) (lf 16175128805) (lf 9060122652)) (node (node (lf 15235113123) (lf 9150539935839179931724) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 1071957877390688292) (lf 16040845519) (lf 16040845519)) (lf 1657386792661942320) (lf 131948912050204)) (node (node (lf 1062946280693907620) (lf 1103496267042521096) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526426882133) (lf 1720444884563640414) (lf 123151745286184))) (node (node (node (lf 663565) (lf 125351036977204) (lf 663565) (lf 663565)) (node (lf 1144019320927797406) (lf 1103503968992739416) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1585320401457250336) (lf 3473761)) (node (node (lf 972878684649324680) (lf 8634040096878999814198) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1486246156249423938) (lf 7674737328758622568468) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 1630363545428901930) (lf 963886877818667092)) (node (node (lf 1026915284114751620) (lf 9371981933915436531796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 8191291208715307974694) (lf 5839167571) (lf 5839167571)) (lf 2023669) (lf 1026940568519524380)) (node (node (lf 62125695672361) (lf 1103478675661520916) (lf 62125695672361) (lf 62125695672361)) (lf 15101272277) (lf 3482023) (lf 1117012562409111592)))) (node (node (node (node (lf 1597603) (lf 1008900880973856812) (lf 1597603) (lf 1597603)) (node (lf 1499191) (lf 1103496268653133856) (lf 1499191) (lf 1499191)) (lf 999920078253867210) (lf 3522857)) (node (node (lf 7748434236364146507923) (lf 1008923970718318644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940565911115702338) (lf 7674737322161552801800) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 15504007363) (lf 3408241)) (node (node (lf 10805829787) (lf 1117009263874179136) (lf 10805829787) (lf 10805829787)) (node (lf 44535388872717) (lf 7969930273233320935450) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 1008900880973791260)) (node (node (lf 1333088032240467976) (lf 9150612004428334268512) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1531272257522401300) (lf 972886383511928902) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8523800663) (lf 1144046255204073500))) (node (node (node (lf 1237127) (lf 1116987273641459756) (lf 1237127) (lf 1237127)) (node (lf 9076626847213796245654) (lf 1103503965637296166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825364451415) (lf 3162439)) (node (node (lf 14429708439) (lf 1080987063388209204) (lf 14429708439) (lf 14429708439)) (node (lf 179226167271490) (lf 7674539165976971395084) (lf 179226167271490) (lf 179226167271490)) (lf 61029808136231) (lf 3539321)) (node (node (lf 1335331) (lf 1035953265466703936) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132620) (lf 8781587015776552484896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773452495) (lf 136347495333916)) (node (node (lf 24741897609229) (lf 1103463281693196296) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 8781623070961850581072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 25233924214) (lf 117653515960360))) (node (node (node (lf 112161729912970) (lf 963870381587218484) (lf 112161729912970) (lf 112161729912970)) (node (lf 434221) (lf 134704671424600) (lf 434221) (lf 434221)) (lf 8265145767599913156766) (lf 3178841)) (node (node (lf 12416458901) (lf 1144050653250650164) (lf 12416458901) (lf 12416458901)) (node (lf 1630345) (lf 7674566191972782178324) (lf 1630345) (lf 1630345)) (lf 1974503) (lf 117656804573212)) (node (node (lf 29140078370853) (lf 8265105231896812109908) (lf 29140078370853) (lf 29140078370853)) (node (lf 7584096337) (lf 828755801064947750) (lf 7584096337) (lf 7584096337)) (lf 16175194289) (lf 981901273039798300)) (node (node (lf 11879702699) (lf 1103472078054785036) (lf 11879702699) (lf 11879702699)) (lf 1549304248486510676) (lf 140204310388927) (lf 136347495432232))) (node (node (node (lf 401441) (lf 136347495432244) (lf 401441) (lf 401441)) (node (lf 4765294659) (lf 828744803935240200) (lf 4765294659) (lf 4765294659)) (lf 123710025113761) (lf 3391845)) (node (node (lf 50029725442067) (lf 8855473083357955145782) (lf 50029725442067) (lf 50029725442067)) (node (lf 129206509478091) (lf 7969714098252183502870) (lf 129206509478091) (lf 129206509478091)) (lf 131407411962059) (lf 1117010364661170262)) (node (node (lf 1368103) (lf 9372026969911710318676) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 936849889374634032) (lf 14430150867) (lf 14430150867)) (lf 2023651) (lf 1117012562409111580)) (node (node (lf 132503030849709) (lf 1103496267847827476) (lf 132503030849709) (lf 132503030849709)) (lf 16711885013) (lf 3211529) (lf 1080989262411497512))))) (node (node (node (node (node (lf 1138821) (lf 1080992560946429992) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 134702523662358) (lf 3691421747) (lf 3691421747)) (lf 1558297154224275530) (lf 3277079)) (node (node (lf 1812111379) (lf 1026932871938015284) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 7674584199774221926408) (lf 13624729795) (lf 13624729795)) (lf 1013431976446263456) (lf 3359079)) (node (node (lf 14698111123) (lf 9372026953419035902006) (lf 14698111123) (lf 14698111123)) (node (lf 129207314800843) (lf 828759098526138390) (lf 129207314800843) (lf 129207314800843)) (lf 1062978719843958954) (lf 117653515862044)) (node (node (lf 100617059360931) (lf 9371954913417183887446) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430134467) (lf 7969930285327948841008) (lf 14430134467) (lf 14430134467)) (lf 1728691) (lf 1080987063388209180))) (node (node (node (lf 4630814725) (lf 1116987273641361452) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578662) (lf 1103478676735262756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305051) (lf 3506485)) (node (node (lf 14295408787) (lf 1144031961552699444) (lf 14295408787) (lf 14295408787)) (node (lf 14295867589) (lf 5903624713299868942348) (lf 14295867589) (lf 14295867589)) (lf 1876069) (lf 3359091)) (node (node (lf 12819095707) (lf 1080981565829988416) (lf 12819095707) (lf 12819095707)) (node (lf 121509793849541) (lf 828759099197227040) (lf 121509793849541) (lf 121509793849541)) (lf 132507192090855) (lf 100059182432284)) (node (node (lf 11745468587) (lf 9372063005305799114848) (lf 11745468587) (lf 11745468587)) (node (lf 9003002018649834406036) (lf 999913478834339920) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130791) (lf 963864884028997672))) (node (node (node (lf 1122437) (lf 8855401020266358947884) (lf 1122437) (lf 1122437)) (node (lf 12819259563) (lf 1103489672657010736) (lf 12819259563) (lf 12819259563)) (lf 123710025195679) (lf 3195211)) (node (node (lf 10805764245) (lf 1117018059967332404) (lf 10805764245) (lf 10805764245)) (node (lf 14430036163) (lf 828759097855049740) (lf 14430036163) (lf 14430036163)) (lf 16040911047) (lf 3383707)) (node (node (lf 11476967587) (lf 1080990361923141696) (lf 11476967587) (lf 11476967587)) (node (lf 14966989007) (lf 855785095276511268) (lf 14966989007) (lf 14966989007)) (lf 9372026984762365821102) (lf 116553870213148)) (node (node (lf 97318390292621) (lf 1103475376321282056) (lf 97318390292621) (lf 97318390292621)) (lf 8191327264458147414166) (lf 1121531563521802424) (lf 136347495333928))) (node (node (node (lf 1433759) (lf 1116992771199516724) (lf 1433759) (lf 1433759)) (node (lf 12819292335) (lf 1103500669115629636) (lf 12819292335) (lf 12819292335)) (lf 1843297) (lf 3440987)) (node (node (lf 12416458889) (lf 1080963973643763766) (lf 12416458889) (lf 12416458889)) (node (lf 1777873) (lf 7674593213570546450452) (lf 1777873) (lf 1777873)) (lf 2040049) (lf 9328656436)) (node (node (lf 88253503491431971867082756) (lf 9150566961834990714964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 132506252353743) (lf 909828290939273254) (lf 132506252353743) (lf 132506252353743)) (lf 974947) (lf 1117009263874179100)) (node (node (lf 12819226795) (lf 1103500665357533196) (lf 12819226795) (lf 12819226795)) (lf 14564384981) (lf 140203706269886) (lf 1035944469373550632)))) (node (node (node (node (lf 1204359) (lf 1144050653250650152) (lf 1204359) (lf 1204359)) (node (lf 12282388643) (lf 1103503964563554326) (lf 12282388643) (lf 12282388643)) (lf 122610379350219) (lf 3211559)) (node (node (lf 12013707411) (lf 1008922871206674484) (lf 12013707411) (lf 12013707411)) (node (lf 15235375299) (lf 828759097586614280) (lf 15235375299) (lf 15235375299)) (lf 7181475939) (lf 3539303)) (node (node (lf 2214830107) (lf 1026932871938015296) (lf 2214830107) (lf 2214830107)) (node (lf 8634058124478226456714) (lf 1071957876451164182) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15906726061) (lf 136347495235612)) (node (node (lf 1035927981531652230) (lf 9371981935014948159574) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933972369477) (lf 972881985465417790) (lf 48933972369477) (lf 48933972369477)) (lf 2007253) (lf 1144039658134208540))) (node (node (node (lf 10000375941) (lf 918828887084367916) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091751) (lf 1103500666968145956) (lf 105015777091751) (lf 105015777091751)) (lf 15101305037) (lf 3473719)) (node (node (lf 152835740327954) (lf 1053962166686400564) (lf 152835740327954) (lf 152835740327954)) (node (lf 14295801989) (lf 7010429357724455305228) (lf 14295801989) (lf 14295801989)) (lf 1603336999258325028) (lf 3252619)) (node (node (lf 14966841503) (lf 1026940568519524416) (lf 14966841503) (lf 14966841503)) (node (lf 130306155323589) (lf 7674701306558673305632) (lf 130306155323589) (lf 130306155323589)) (lf 140203907735783) (lf 117653515960348)) (node (node (lf 15772000427) (lf 8855491123045232099428) (lf 15772000427) (lf 15772000427)) (node (lf 1761367) (lf 1071978769453793374) (lf 1761367) (lf 1761367)) (lf 17114783959) (lf 1053936877918584872))) (node (node (node (lf 1663115) (lf 8486529189186280128556) (lf 1663115) (lf 1663115)) (node (lf 12752142506) (lf 1103500667773452336) (lf 12752142506) (lf 12752142506)) (lf 140202833862863) (lf 3490125)) (node (node (lf 10805764233) (lf 1117019159478976564) (lf 10805764233) (lf 10805764233)) (node (lf 127008023109831) (lf 972878683977744396) (lf 127008023109831) (lf 127008023109831)) (lf 135805726941351) (lf 3506559)) (node (node (lf 12013854883) (lf 1144050653250650176) (lf 12013854883) (lf 12013854883)) (node (lf 16040714443) (lf 936849888569327652) (lf 16040714443) (lf 16040714443)) (lf 62129856716849) (lf 125351036977180)) (node (node (lf 130304007577765) (lf 1103489669972656136) (lf 130304007577765) (lf 130304007577765)) (lf 9076798001593970114710) (lf 16376496348) (lf 1026920777309929512))) (node (node (node (lf 106505) (lf 117653516058676) (lf 106505) (lf 106505)) (node (lf 17114325151) (lf 1103512764146368586) (lf 17114325151) (lf 17114325151)) (lf 53332287299617) (lf 3318163)) (node (node (lf 828750302433935496) (lf 9150539923744552026166) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1663051) (lf 972878684514615316) (lf 1663051) (lf 1663051)) (lf 61030076604459) (lf 119856096297024)) (node (node (lf 125905692565637) (lf 9150611997831264501844) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079633) (lf 7674701309857208188966) (lf 16175079633) (lf 16175079633)) (lf 811059) (lf 1117010363385823260)) (node (node (lf 16040583343) (lf 1103472078591655956) (lf 16040583343) (lf 16040583343)) (lf 16711885015) (lf 3318163) (lf 1080981565829988392)))) (node (node (node (node (lf 1597579) (lf 954857684640104492) (lf 1597579) (lf 1597579)) (node (lf 3557187621) (lf 134702523744288) (lf 3557187621) (lf 3557187621)) (lf 122610245066907) (lf 3408169)) (node (node (lf 14161207443) (lf 1117009263874179124) (lf 14161207443) (lf 14161207443)) (node (lf 55531042021443) (lf 972878683709308936) (lf 55531042021443) (lf 55531042021443)) (lf 15369789635) (lf 3506539)) (node (node (lf 18143888187405) (lf 963886874261880896) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388921925) (lf 7674566195271317061658) (lf 44535388921925) (lf 44535388921925)) (lf 15906676941) (lf 954857684640038940)) (node (node (lf 26940786663433) (lf 8855464095949909688410) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522516036) (lf 936856486981271620) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147479) (lf 1117021358502264860))) (node (node (node (lf 13221666949) (lf 1026915279751872556) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 1103490771497566246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690034775) (lf 3178821)) (node (node (lf 12282159251) (lf 1026943867054456884) (lf 12282159251) (lf 12282159251)) (node (lf 125908377182341) (lf 7969660049559096819724) (lf 125908377182341) (lf 125908377182341)) (lf 9003074083391570215076) (lf 3449251)) (node (node (lf 6510092321) (lf 1035951066443415616) (lf 6510092321) (lf 6510092321)) (node (lf 8707854109071898132676) (lf 7969876233336327274528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 131407411994799) (lf 126450682724380)) (node (node (lf 26941055131685) (lf 9150666053121420951658) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 8191327250706466537534) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871) (lf 100059182432296))) (node (node (node (lf 94567463469188) (lf 8855473077860397006892) (lf 94567463469188) (lf 94567463469188)) (node (lf 532533) (lf 134703329247300) (lf 532533) (lf 532533)) (lf 140202699579599) (lf 3473749)) (node (node (lf 14563860617) (lf 1144042956669141044) (lf 14563860617) (lf 14563860617)) (node (lf 14564335815) (lf 7674539170375017906196) (lf 14564335815) (lf 14564335815)) (lf 16711999717) (lf 9328558108)) (node (node (lf 8338730055520019054755) (lf 8265105227498765598796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712209) (lf 7674701308757696561188) (lf 1712209) (lf 1712209)) (lf 202317723467824) (lf 136347495432220)) (node (node (lf 1062946280693907596) (lf 1103500665089097736) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526963769431) (lf 1720444884563640382) (lf 125351036977192))) (node (node (node (lf 270345) (lf 126450682822708) (lf 270345) (lf 270345)) (node (lf 4362592289) (lf 1103512765085892696) (lf 4362592289) (lf 4362592289)) (lf 1585320401054597152) (lf 3490145)) (node (node (lf 972878685320429704) (lf 9150548930943806783542) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1486246157188948034) (lf 8191291198819703324692) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 1630361895557480490) (lf 1008922874092453972)) (node (node (lf 125355399856260) (lf 8855491114249139077204) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107603027) (lf 936849888971980842) (lf 6107603027) (lf 6107603027)) (lf 2007267) (lf 1035947767908483100)) (node (node (lf 62126769446957) (lf 134702523645972) (lf 62126769446957) (lf 62126769446957)) (lf 15101272277) (lf 3514795) (lf 1026943867054456872)))) (node (node (node (node (lf 7158066364012550996100) (lf 1026915279751774252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638307680279) (lf 1103500666699710496) (lf 34638307680279) (lf 34638307680279)) (lf 999920078253867162) (lf 3195179)) (node (node (lf 1220629) (lf 1026938369496236084) (lf 1220629) (lf 1220629)) (node (lf 11953868503918561476612) (lf 7969930263337716285448) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15504007331) (lf 3441009)) (node (node (lf 10805829783) (lf 1144030862041055296) (lf 10805829783) (lf 10805829783)) (node (lf 1495239061920104516) (lf 8191291202118238208026) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129856929895) (lf 1035922479140667420)) (node (node (lf 1333091880732508168) (lf 8855473106447699329120) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121510330785989) (lf 999907981276201030) (lf 121510330785989) (lf 121510330785989)) (lf 8523800631) (lf 1144050653250650140))) (node (node (node (lf 1368199) (lf 1144008871808335916) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651826838) (lf 1103478677137915946) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1576329145255452758) (lf 3211591)) (node (node (lf 14429905047) (lf 1117015860944044084) (lf 14429905047) (lf 14429905047)) (node (lf 179227241013314) (lf 828750301761896460) (lf 179227241013314) (lf 179227241013314)) (lf 13208400242012121219142) (lf 3187075)) (node (node (lf 2617548835) (lf 1053967664244621376) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 828753601907441700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203773452463) (lf 139646432870428)) (node (node (lf 3020251149) (lf 1103464381204840456) (lf 3020251149) (lf 3020251149)) (lf 122609976631447) (lf 206716307161176) (lf 123151745187880))) (node (node (node (lf 1302667) (lf 1026920777309929524) (lf 1302667) (lf 1302667)) (node (lf 434205) (lf 134705074077790) (lf 434205) (lf 434205)) (lf 9371954918371161194654) (lf 3277145)) (node (node (lf 14563942549) (lf 963870381587300406) (lf 14563942549) (lf 14563942549)) (node (lf 14564335813) (lf 8191075026037589147668) (lf 14564335813) (lf 14564335813)) (lf 2040039) (lf 9060122664)) (node (node (lf 55528357437477) (lf 8412679184486756958292) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448525) (lf 828759099599880230) (lf 14027448525) (lf 14027448525)) (lf 16175177937) (lf 1008922871206674460)) (node (node (lf 11879702695) (lf 1103475376589717516) (lf 11879702695) (lf 11879702695)) (lf 1549304248956297302) (lf 140203773386943) (lf 139646432968744))) (node (node (node (lf 663585) (lf 139646432968756) (lf 663585) (lf 663585)) (node (lf 5033730115) (lf 7674521149379438624776) (lf 5033730115) (lf 5033730115)) (lf 123709890896033) (lf 3424613)) (node (node (lf 155033018785810) (lf 9371981917422762115126) (lf 155033018785810) (lf 155033018785810)) (node (lf 120410282221763) (lf 8191075027137100775446) (lf 120410282221763) (lf 120410282221763)) (lf 131407411765419) (lf 1117015862219309152)) (node (node (lf 56628540153895) (lf 9150566962934502342742) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698586323) (lf 972878686393663536) (lf 14698586323) (lf 14698586323)) (lf 2023635) (lf 1144034160575987740)) (node (node (lf 11879694508) (lf 1103500665894404116) (lf 11879694508) (lf 11879694508)) (lf 1843417) (lf 3277077) (lf 1117018059967332392))))) (node (node (node (node (node (lf 1204357) (lf 1117021358502264872) (lf 1204357) (lf 1204357)) (node (lf 3691405347) (lf 1103490770423824406) (lf 3691405347) (lf 3691405347)) (lf 1558297154224275482) (lf 3326231)) (node (node (lf 1812127763) (lf 1117004865827602484) (lf 1812127763) (lf 1812127763)) (node (lf 14161600707) (lf 8191093033839028895752) (lf 14161600707) (lf 14161600707)) (lf 1013430876934635680) (lf 3408231)) (node (node (lf 981871590588432522) (lf 963882476215304256) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129207314768067) (lf 855785094336987158) (lf 129207314768067) (lf 129207314768067)) (lf 16175177963) (lf 119852807553052)) (node (node (lf 819750800901554310) (lf 8486529212276024311894) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430134419) (lf 8191291214212866113584) (lf 14430134419) (lf 14430134419)) (lf 1108019663920054450) (lf 1117015860944044060))) (node (node (node (lf 9463472261) (lf 1144008871808237612) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578646) (lf 134702523777060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14832853205) (lf 3522869)) (node (node (lf 14295408773) (lf 1008926169741606964) (lf 14295408773) (lf 14295408773)) (node (lf 15369609413) (lf 6124985642184786214924) (lf 15369609413) (lf 15369609413)) (lf 195719848542276) (lf 3391859)) (node (node (lf 14966579355) (lf 1117010363385823296) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 7674638256163890004000) (lf 112713566560397) (lf 112713566560397)) (lf 140203907735787) (lf 4295393308)) (node (node (lf 129204361732267) (lf 8634112179761805312100) (lf 129204361732267) (lf 129204361732267)) (node (lf 9002984002601856041108) (lf 1071971072872398928) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130775) (lf 1008900880973791272))) (node (node (node (lf 1155211) (lf 9150548925446248644652) (lf 1155211) (lf 1155211)) (node (lf 12819259547) (lf 1103490772168654896) (lf 12819259547) (lf 12819259547)) (lf 123710025162959) (lf 3244363)) (node (node (lf 10134659209) (lf 1144039658134208564) (lf 10134659209) (lf 10134659209)) (node (lf 14430101703) (lf 882806691430170636) (lf 14430101703) (lf 14430101703)) (lf 16040911015) (lf 3408255)) (node (node (lf 12013838499) (lf 1117019159478976576) (lf 12013838499) (lf 12013838499)) (node (lf 16040730831) (lf 882806693040783396) (lf 16040730831) (lf 16040730831)) (lf 9372026984762097385646) (lf 117653516058652)) (node (node (lf 95119232770189) (lf 1103478674856214536) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571222) (lf 2007277) (lf 139646432870440))) (node (node (node (lf 1695903) (lf 1144014369366392884) (lf 1695903) (lf 1695903)) (node (lf 12819292319) (lf 1103496271203270726) (lf 12819292319) (lf 12819292319)) (lf 53332690018385) (lf 3473755)) (node (node (lf 14563942537) (lf 1116992771199598646) (lf 14563942537) (lf 14563942537)) (node (lf 1712265) (lf 7674611227969055965204) (lf 1712265) (lf 1712265)) (lf 136355549855972) (lf 117656804573236)) (node (node (lf 88255274378863047984037892) (lf 8412724220483030745172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101206733) (lf 936849888703545382) (lf 15101206733) (lf 15101206733)) (lf 974931) (lf 1144030862041055260)) (node (node (lf 16040452267) (lf 1103464382010146836) (lf 16040452267) (lf 16040452267)) (lf 15101272279) (lf 1148553160883421374) (lf 1117009263874179112)))) (node (node (node (node (lf 1597575) (lf 819749693805723692) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 134702523695130) (lf 12282388627) (lf 12282388627)) (lf 122610379350171) (lf 3260711)) (node (node (lf 14161191059) (lf 1026937269984591924) (lf 14161191059) (lf 14161191059)) (node (lf 8338874188302428700867) (lf 7674638242969750470664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7181492323) (lf 3391851)) (node (node (lf 15944730714125) (lf 1080976068271767616) (lf 15944730714125) (lf 15944730714125)) (node (lf 8634058123378647646346) (lf 7969930271034297679894) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175177957) (lf 139646432772124)) (node (node (lf 8486322024707295297670) (lf 9150666042126304673878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972369429) (lf 999903583229689918) (lf 48933972369429) (lf 48933972369429)) (lf 2023543) (lf 1080990361923141660))) (node (node (node (lf 11074117765) (lf 963864884029161516) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091735) (lf 1103503965503078436) (lf 105015777091735) (lf 105015777091735)) (lf 14832804045) (lf 3522871)) (node (node (lf 152837887811602) (lf 1080983764853276724) (lf 152837887811602) (lf 152837887811602)) (node (lf 125908377247941) (lf 7231790286609372577804) (lf 125908377247941) (lf 125908377247941)) (lf 195719848296484) (lf 3375481)) (node (node (lf 8191210140627843104918) (lf 1117012562409111616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912724033677) (lf 7969849211738563002400) (lf 114912724033677) (lf 114912724033677)) (lf 140203907735759) (lf 119852807651356)) (node (node (lf 15771984035) (lf 9371999957110039068772) (lf 15771984035) (lf 15771984035)) (node (lf 52232775721031) (lf 7674728344649111994430) (lf 52232775721031) (lf 52232775721031)) (lf 17114783927) (lf 1080958476085461032))) (node (node (node (lf 1155085) (lf 8855464070661142249516) (lf 1155085) (lf 1155085)) (node (lf 12752142490) (lf 1103503966308384816) (lf 12752142490) (lf 12752142490)) (lf 140202833862815) (lf 3375445)) (node (node (lf 12416458903) (lf 1144040757645852724) (lf 12416458903) (lf 12416458903)) (node (lf 8486466157489704943750) (lf 8191291194421656813580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407143297191) (lf 3539327)) (node (node (lf 15235080355) (lf 7896161338824648720460) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 972878685588357156) (lf 14966972615) (lf 14966972615)) (lf 202317723713616) (lf 126450682822684)) (node (node (lf 130303739076749) (lf 1103490769484300296) (lf 130303739076749) (lf 130303739076749)) (lf 1777753) (lf 2089087) (lf 1035927976698888232))) (node (node (node (lf 270349) (lf 119852807749684) (lf 270349) (lf 270349)) (node (lf 140200551833775) (lf 1103500669920936016) (lf 140200551833775) (lf 140200551833775)) (lf 1585320401457315920) (lf 3408225)) (node (node (lf 972865490509791368) (lf 8265105215404137693238) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 58829979623499) (lf 999900282278887444) (lf 58829979623499) (lf 58829979623499)) (lf 1630363545429098570) (lf 125353654517824)) (node (node (lf 94569074278532) (lf 8634112170965712289876) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080987069898670284) (lf 7674728331454972461094) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 679987) (lf 1144031961552699420)) (node (node (lf 1450033) (lf 1103473178103300116) (lf 1450033) (lf 1450033)) (lf 1777879) (lf 3326211) (lf 1117010363385823272)))) (node (node (node (node (lf 1335443) (lf 963864884029063212) (lf 1335443) (lf 1335443)) (node (lf 3557072917) (lf 1103489671583268896) (lf 3557072917) (lf 3557072917)) (lf 122610245001371) (lf 3424553)) (node (node (lf 12013756563) (lf 1144030862041055284) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 1071957875511640072) (lf 55531042086981) (lf 55531042086981)) (lf 15369789603) (lf 3285391)) (node (node (lf 2214830101) (lf 1008922871206674496) (lf 2214830101) (lf 2214830101)) (node (lf 44535388921869) (lf 828753601236353050) (lf 44535388921869) (lf 44535388921869)) (lf 15906676909) (lf 963864884028997660)) (node (node (lf 26940786647049) (lf 8855491117547673960538) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522515988) (lf 972885284000301124) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147447) (lf 1144042956669141020))) (node (node (node (lf 13221798021) (lf 1035922479140831276) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925158) (lf 1103492970520854566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825498701915) (lf 3195205)) (node (node (lf 14429642899) (lf 1035951066443415604) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172895966150788) (lf 8781316788803793485836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892455) (lf 3473785)) (node (node (lf 15100813471) (lf 1080987063388209216) (lf 15100813471) (lf 15100813471)) (node (lf 8117504253868195217548) (lf 8191237162221244547104) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203773485263) (lf 128649974415388)) (node (node (lf 26941055131661) (lf 9372026982006338224234) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 8191291225207982391364) (lf 52232641372183) (lf 52232641372183)) (lf 2039929) (lf 4295393320))) (node (node (node (lf 112159649513604) (lf 9150638997438796218412) (lf 112159649513604) (lf 112159649513604)) (node (lf 532525) (lf 134703463465030) (lf 532525) (lf 532525)) (lf 140202699579551) (lf 3490133)) (node (node (lf 14564139159) (lf 1117024657037197364) (lf 14564139159) (lf 14564139159)) (node (lf 1712327) (lf 6125039689778361270292) (lf 1712327) (lf 1712327)) (lf 1892581) (lf 9060220956)) (node (node (lf 1351717) (lf 9150548943038434689100) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 7674737337554715590692) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107185) (lf 139646432968732)) (node (node (lf 1062944631225090188) (lf 1103503963624030216) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66526963769429) (lf 1720444884563509310) (lf 126450682822696))) (node (node (node (lf 401417) (lf 128649974513716) (lf 401417) (lf 401417)) (node (lf 35738356162593) (lf 5460866824533992112136) (lf 35738356162593) (lf 35738356162593)) (lf 123710025212113) (lf 3514795)) (node (node (lf 972878685320413320) (lf 9150593966940080570422) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 113813212455107) (lf 8781587009179482718228) (lf 113813212455107) (lf 113813212455107)) (lf 13355938164155175485482) (lf 1117009265149542484)) (node (node (lf 1026915284114751620) (lf 9371999948313946046548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 891813893100847152) (lf 6107619411) (lf 6107619411)) (lf 2007251) (lf 1053962166686400540)) (node (node (lf 62126769446953) (lf 1103489670777962516) (lf 62126769446953) (lf 62126769446953)) (lf 16711885013) (lf 3547567) (lf 1117015860944044072)))) (node (node (node (node (lf 2483101701) (lf 1035922479140732972) (lf 2483101701) (lf 2483101701)) (node (lf 30239992635415) (lf 1103503965234642976) (lf 30239992635415) (lf 30239992635415)) (lf 999920078253801626) (lf 3244331)) (node (node (lf 46731190509587) (lf 1035945568885194804) (lf 46731190509587) (lf 46731190509587)) (node (lf 11953940561512599404548) (lf 8191291192222633558024) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15772442819) (lf 3457393)) (node (node (lf 12819112095) (lf 1008923970718318656) (lf 12819112095) (lf 12819112095)) (node (lf 1495237412451287052) (lf 7674584212968361459744) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 69826572574827) (lf 1053936877918584860)) (node (node (lf 1400875) (lf 9371981940512506298464) (lf 1400875) (lf 1400875)) (node (lf 121510330785941) (lf 936859785516154954) (lf 121510330785941) (lf 121510330785941)) (lf 7986798679) (lf 94561490010152))) (node (node (node (lf 1630343) (lf 9150503889449974857772) (lf 1630343) (lf 1630343)) (node (lf 9076653868811560468630) (lf 1103500667370799146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195735) (lf 3260743)) (node (node (lf 118208171532435) (lf 1144037459110920244) (lf 118208171532435) (lf 118208171532435)) (node (lf 1468229559387742274) (lf 7674566187574735667212) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 13208400242012121219110) (lf 3219847)) (node (node (lf 2885984291) (lf 1080989262411497536) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898083468) (lf 828759099465662500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9372026984762366017742) (lf 100059853537308)) (node (node (lf 26941055082509) (lf 1103469878763061256) (lf 26941055082509) (lf 26941055082509)) (lf 118211661586583) (lf 25233924184) (lf 125351036878888))) (node (node (node (lf 1433739) (lf 1035927976698888244) (lf 1433739) (lf 1433739)) (node (lf 368669) (lf 134706147819630) (lf 368669) (lf 368669)) (lf 9371954918371161129118) (lf 3342681)) (node (node (lf 12416360585) (lf 1026920777310011446) (lf 12416360585) (lf 12416360585)) (node (lf 1712325) (lf 7674584206371291693076) (lf 1712325) (lf 1712325)) (lf 16712081637) (lf 116557292929064)) (node (node (lf 55528894308389) (lf 8855401042256591503444) (lf 55528894308389) (lf 55528894308389)) (node (lf 132505178595533) (lf 7969786164642314584102) (lf 132505178595533) (lf 132505178595533)) (lf 132507057660081) (lf 1035944469373550620)) (node (node (lf 12819243183) (lf 1103478675124649996) (lf 12819243183) (lf 12819243183)) (lf 123709622509781) (lf 140204243271902) (lf 1117004865827602472))) (node (node (node (lf 663601) (lf 963882476215304244) (lf 663601) (lf 663601)) (node (lf 5033746499) (lf 7674566185375712411656) (lf 5033746499) (lf 5033746499)) (lf 1013431976714764496) (lf 3457381)) (node (node (lf 155037179535378) (lf 8855491097756464660534) (lf 155037179535378) (lf 155037179535378)) (node (lf 129206375243971) (lf 7453223278585886048278) (lf 129206375243971) (lf 129206375243971)) (lf 1071986469458690250) (lf 94560953106460)) (node (node (lf 1324087979945549858) (lf 8412724221582542372950) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14295916739) (lf 999900284157935664) (lf 14295916739) (lf 14295916739)) (lf 2023603) (lf 1026943867054456860)) (node (node (lf 16107577518) (lf 1103469879702585366) (lf 16107577518) (lf 16107577518)) (lf 16711950553) (lf 3162391) (lf 1144039658134208552))))))
set_option maxRecDepth 524288 in
private def p22807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12d267dc1ad04a533e628f84f299ef124c27f4cf58af21732679c4290602106a678c3d71849102621b8408983b30743324cef8d6216f2676c497092a0072675c37d083533a62be841a99cf07ec0354ce58ae61732671c53100d533863598bc299bf0f4c2de4cdd87e611fa27cc54309f2173266dc1ad0a0133660d6824c99af13d466ac5b919a71acc3484cd198a6333e33286b30b79333624684f488170dd42054ccb8b5a179a664c429084131a663484be998f00c402b4bdd861a0c441418bdc998b00cc0ba4c6f824231ba661c58b02e933060138056997f10544b44cbd8b5a178265dc3fd09091ad628486b4992b128464a4cb98946161a65bc42f191f16342e64605889211fa144c289050e161a0bfc221191e18140bf4cb583be3172021c01f00852bfe0678afe996714bc2ef4cb186ea1012657c34f059d32b601d812900d532ae2d684490bc532a62b0836e994f142c2824ca58a52140a651c5071943149c2814c7b807631ea2afc55f0b99327e28885cc993b09cc64dc20b04a51afe09686be8a8b151c2a284990a0932661f0837b0c5d325e13d82ba97cb14a403546c58112030a360c1290076325a355c3530d551afe0f68be48d6b124c28246ad8a0e1412355c5dd0d411aa626282ce8bd72fb42f5455d8aba1732198c33100ad1a962c485cc8d4307b42a345fd8bfa17aa140c281059d073e0e785cc82ef2fa40bb46978b5a177a349c50b0b991a262ee81ed04e518462d684490bbd08f633a846e846b08d42bf823c857b184415e431d86ae0c7233ec6b50d5119de35a86888cb31ad432c462b8d6a18aa30bc6b50c2d192635a867c8c671b0432445e98d5a17a2313c6330c4d186e319861a8ceb19dc33a46698cee19a232bc6770cad193633b864c8d171a8434946858d421a2a325c6a10c9519fe350867e8bdf1b142f7465f8d8a1a12318c6310cbd19ae34b866a8cbb1a5c32e46378d7e18da305c6bf0c1515c635585708bdf1a942b840038bde000a2f5c5eb000517a62f48002861301341844059808e01620c3c03d030d0c2e026830a861f0134187418f807a063a0c5c03d0315062601e8188831b00f40c641b1809606c21d2c58d0749030e01d80c280af011c02b4055808e015202dc04700b512d62c584b4875716341d543a78b1a0e9a1d1c58d07450ea62c683a88b8b16242e24969809225a2083c049020d2efe01e8bbe992f07b46234c95893e0072649c51903a5324628c8334991f088462a4be188f62f82167c03f059d323609084629917117c23083830841322628681d4990f0da419a4c85810602b2641c019056d32062c88c7f82be2f4a63ec14318db07ac01e8c6c98f704740354c79828605d263bc0bb079131d616483c898e7079c2a44c7187fa121a637c34500d531660f08c588bfb1a5c2fe4c6d898e0622635c3fd08fd31a63538686901718f4322c6bf0c89201602581db00d50c36026830c86230134188480390062014291880a98cf00f40ee806a98cb0d142314c6384fe0af2630c0890151317e27682f48d4f1b04353857098bb15840ff46098c06182231cc6ad0c71316e0a281d48c8718c43214c598ab607fa62bc02f038e05140b74c55810e02b2629c377086a101a61bc03d186d31461ba8394989f072c0fe46198d4218622fac5f50cad30de0ee8c36989b2fec2384c4b8d8e198e36086628d671ad435946518d821942624c59b0872175a361c6c50d8630a2623c34700d531165e28678988712a461dc571187619e2306c60d0c3b1afc30e466d808e009c02a46118c2219b43204c418696118a61fc04d068201aa301c6ad0c0530e6291881e8d7b011c61c45ff8d7a17fa61ec15f12fd18ee26b81748c1f1af431d46058c0a1a5c3074c3b8d8a1a925f3c04d17cd17b62f686108d1f1b1c0bcc6c10d1d05c60b8800902f130e60168054986f050c0c3469f8d9615442f9c5f30d3d30d62c885f90ba930ce005801b02dd2f1e2c88bc6986316442dd462f8b1a0a9421783a28bef17dc3174c2f829a053c2c345f58bea1ae22fcc5f90d8530b605e823a9857164c2dc4c298b22175a310c6c10c4117e62fc86af0b79309e0348460984b16442de4c2383ee1542610cbe90039307e23883730ce230763298396983707dc4274c198b3a175a314c6c50c51305e23786510d8219ba60ac2551039304e1ba8396982310a42e646a98d5215c2329c6b50ca5303e2d185e0981b00cc0b94c0b8c9e198636286609813198436286ae8be317c43158226980f15c433286b50d51301600b80190945300e2e9854f18031b0c362869897ff16e45fec46f17f71acc35a867097f31674131822497ef0dcc1ca4bf5828e05141294bf3849e094c025814503ca06c21e5c28507952fc60268349050a0c425f7c63f17db1a5c3024beb80c2018c00e4be9828e05242c34be786960c425f2c35300d52f8e2bd8581078d2f861a28bdf8242116a5eec42d067d2f6e28c85cc97b316242d185c497af07fc5eac065027111760f08546879701341a48308878b0f2c2be83c488b31174033845897a716ec2548bd18d6219ee360867a979f14645e6c42d0b992f2e177840a97930d840354bc78b7617543578bc58d8a1b0a4b4c099020d257e4af896907a626024afc3d507ae257a5e1c5970b792f061bf838100392efe0a581e3031d2ef621a83770809) (q (ReplayFast.packedGroup 6 0x39a6214841d1ccf15dc2e64e658e72096443c4e638d96175266bc87310f621b4246859519ad34de438872710da34d408b8d369cc31cf412c887c85670acc72fc16d096939763598c309cb71e6405089789c630be402686d31c6139662908d6a9caf046c0354e559ca2394e12e82550e953946398825910e1393e67285e29c9b09743b64cd399a630aa725c25d0ec12bbe0ed81fe95d733bc3288179072a15ac27a4ad995d62b642358aee9c9321cc12c87329c8f391412e82550e893916395825910d51b5e39b825910ed1b4e36b86d29c8717942f185ab1c112cd616b8b349c83168c2f14e3f811602a271ec56303ce134c2a44e3b828a05d2681cd030d2138ce12e87829c630694081806a976f38cc233846d143d1b5e12e82550dad1d4612a825d0ea12cd626884e69667158c0f38e308dc70f3c371846708da2cd41c98adc8dc71b8c5db8469166538e62c8859710cd38de1eb83d1114538d608d81389c6728742358a729c63136c2a44e2f8486296a57ac87b10ee21cc43e8c25091a334c27a46e387262bd42348ada8da71b4c12c86e29be316646f8464784fa191a716c34506dd37f62868dfc9a8b147c6a24db38b1a36ca6ffc1df1ad103f604380fc9b0f10ac6c3422b829a08aa67bc1271bfd1b7609386dc8d1304b434446098a1233da261c4c30c1132fe0938cbe866300b41984e2b883a16141294e2986a6389e0f3806a9c4b0d5c2374e238afe0932710c6911c3f1acc2dd4e1d82be12a270dc5951c33333c5de4e1787c20e8a70ac3ef0789384e0ae8d3e9c2307740c64e0f802e001c0ba422b8456062a706c1430315382e2c2823a857f09ec15f46c58d8a03da704c34d03ce13f42a14e0786a604b42ee845e830705040c14e058b5a0e0c22883c29c0700cc0544d5f852e357a700c42b074926ce2cf85950b3626ca5f9c25303862fca2fcc5910bf137fe1a5841708bd150609482728a7f14fc03485409bfb06b40e94dfb8a421754364862b0cee08942b684be9a77122c69f85211a7518262bd85750b0230bc0ee818881ff182407f4db78b26122c6db85ba8c3318642dd4df98976060236fc5150b162f322fcc5f90ba517b62f681808dbb105c083416f82de12d2160cbef05811b4636f86d101421b726fbc3b7015d37d6214833a9be716d411f4c9f885a327a6f8c521097937be2bf83cc9bdb16542de46c38d8630c26f5c5130b9937a60c98b4c9bcf16e430cc5ef0d5d066e31186190335379612385869bc716442e94de1860213fa178c27f05e1377e21385cc9bbb122c2534dd9840a37626edc4e503fd37662458d3f0b4230ea6ebc4e302e92e765ce84bb17591b362eb823d847a1b326eac19503262cfa6e9c19516ed374626f8174982314646084dcf8b0216140aa4dcd8416093a323c31505e20a7431cc6390c8d372e1938dc985060c226e3c5af0bc1371661781869b870a342c34dc19b7a161a6dfc8e504aa218a6dec34d09f60a341854dbb8d16199a6dcc03d0312004c0354db78d6219ec253452d8a5a36d62d585de9b670dec2da85869b6315b410c4daf891a129a6d6c11f1aa9351621b8d450ad6159c277868f0ba5351621b8d451b4536ae34d85549b5319343404da78b6a0f0a6d2c48d1a3f347c2774da3886e10126d0c51d091e13ba641c0071905367e324869c9b3b0fec2e24d9b85220e9a6c0c42d1b0136665e285d48d77141c35d4d978ae2365632b83949b270bbc5de4d918b5a116a6c7c51b0ba936361f783c695a72b64569810b155535f62128d7c9b0314446c04d8b808e0014025801302ea075a6c4c047009607540e885171941361e1f983a29b0b16c463a4d8388560f7c67f4d81809a011c1b5833a9aff12342544d7d809a0124221841e9af70134024842706fa10826bcc1d71943001400981748d7701340258ca0844f165c11345f18be21b22113c2270b7a17dc35d4d77889212026bac437080d17d62fa83969ae7169c2e24abb822a042455d4d718a4e158a6b7c5a707e21712697c1e30296062259bc1dd166d054e018805882a305440a9858697732ef41ea84350cc619bc2384b378286062217ac27f0582202c17a43bf86160c442148d2e850f0efc14382ce966b2cd4233846d166d2cd65dc846b166935b60e280589ad716642ea4d69823e01aa6b3c56104013596090806a8d871b0c3574d6386ea101a6b0cbd10b75357e24684ac9abb3554035804904a5356e2a88d598be61ada6abcc4b080d355602581e500d503f607e8609015d354e01b84b302e9126e24d8d518b66161a6a7c4b50a2a145c02c4d4d824602440614d4b89e235261308d47833e09326a2c6690d9a199c345851f09de15942e94d43841609326a0c5210aa1307e1e88c1e9a7f122c2544d3d86e60f441cb4d3b897e34e632f86789a6b0dcc69a4c438916310a69bc3d10872312423886750d9934d61e88c49072e194c3644d3388561732698c42b074534be1c1841c9a5b147c2ea4d2b86fa18ba694c1e504e5349e1be83a29a4b141c2e64d2386a6151a690c5170b99347e2538d1d8c921a4268dc50d0b99346621b84709a2f109c1be83a49a2b194433d84a70ad60e52689c37d075134462c585cc9a1f16d41e64d0d8b6a08e2685c2ab1a130dec1d34d0788720f542384d0586da121a681c6530729340634584f499ff0dec1d24cfd855e) (ReplayFast.packedGroup 6 0x9743bb87971a3a1e524cbc9b7132e39e44da8e6f06ea0f5c60e48d19a9e2344445875b8eb6225a468c8d1117e22f445d8c0b99f2164471048d191a22b641eb8db519ae302c39e4db5915235144634cd7891a13d434886950d66194c3348c250b7222cc2b38cd3881604441cb4ad99162351446d48d1915e236446186678cce39ba464c8d1085a1734721857304da23242ef499d891a13d44cac6910d6616fa468ce47132a1b5c721826905da23442ef858f0b5a097412a873f0e8e1d243a6820506e612342b88669177a394a4cac6d7033e0bb47288e4711a236d42ef85ad1c6e335c12c87390e761cd446accd31b412346721826d11930d34188800f1aa922e671e8e60915b0984383c0f9049d17d671885f50b1204bc17685cd085a138c0cf86d71d0213743838e3c912709743c4477f9172234446a8891115a232421b8e6f18961dce2cc85210ba51d6e4498d4511191c1e3b9870704ba2b643ad4773933a13cc12e86910efe1c24324848d1c391c1e4ca8cf91a8a1a4412e86490ee61c1c3ba815f1a7d26567388995135239bc6dd84f69ce3123427a825d0d2a39c43bc49759a7e15440c884be92df25bc4ba43ed87da0f0a740ce511cc239946058d450ea3096443746d78ea21b5a739c25d1ce539fe12e82550ea525be290896e9cf31e4c05089749ce709543a44e3d84ba09543ab4c0b8e5e351439c47678eb61d9c56ccd450ec5267628f8523133925c628f852312e1246628f8523119517d62c485a30bbe0d34188828b051a38f2097ce31033e0bb4097835f069a302c21683250ac6070c2728ad91ce613843a882551ca639e473e85f5123139f624684f504ba1a4472e87548beb25043a6892d07ae17d46184e7984ba1d5a2fac375014217d273bc5b906ea39e2739cd4f09c237347238e831ce622a44638d1d118939ce24684f51cc2096434a872f1ce319a4737c3751b453736437886b10e221ec68e887c9a9f224445688b911a6235468ec3751b4616447394ad9833e32cc296857b0b5a16bc69784b51a3a090c56c86d71ca2353c12c872f0e021cb439a8725086a05f45b54d4f8e4e04347384d1d9cfa1d42687c01d04260e1c2c34c818b4632ca605c34d05ee0d7c03380630ac6071419f8ccf18160b8423f4c0b8ac61a945f882ed1a1e302c3a88d1104aa097472787550eae1c0c2468c809817071419f86a5034a067c6888e47181609841398add1ca238dc57a825917721cbc670873a98170a447238c0b0426093c07c80911ce238547288e37090709645dc872f0e76120c2054c0b915a22e446988d506ea0f5c6d18c0b0729343e0e2833f03520134154801c9a03123468e84a6999f33946594bb991661cf44528e7711b52b761c380c11a1d157668a86b089071644667412f9c6201341768311001e0a341418d01090607140e18ce71a9e12d42ae832109ca04bc5dc826d04ce2b725dcc2ed049e37342bf85e315bb1d4412a8e6e825f0c4400c800b01520a0c007819f05da04bc13682671b5a2b72097c3110032002c05482830516003c5f8819f009a0bb41278dcd040615fc2f1812f02622ee4740412f825e02ac73f4e7d84aa39ec727848d09ea097434a87490e8e19a45de4e4f84ba1d3271ec5a31c9d15761888283038a0da419f44839a0238c41888283051a0a2c241858b096a071c2ae83210ac638f4727857f0bb6093a2aec55d067d120e0d48e310622002c0ba84829c9f161c12285e2977306940358dad023a37bc1274b3384da393a56cce51166621bc43d8bb910d9120e1768e3117e20c44007828b0506006400580a91a0206a473e81d906460ca402681a500d6120c56c4e6f9cde0814742c25d0e7d2b7636b8add1d060964397873b0e7a1c9439586e38dc60dd45e18e799812368a737ce531c8e09743a487550eae1d341ba8591091a301c6d14add90de1c9c438887d1ce210dc086811115b92186456873710ee22e44308e7911a9120e24185cd1b5a39ba56cc19f15b204c46d6811d049e393c2bf83cd1d02394c12a825d0e921d545dc87469d0339447238e3715ea2cce12c872f0e762ee43964ad995b204bc1368b3299c310dc3614ad9833e02ac094824f1b9a393c10182431cfe391c3a882551ca61b8c56c848d09ea0974348875519c21cfa56cc74d01422b6273fce471d0239fc3718e8384b21cc273fce6104b21cec73f87249d0321c43718af49cff098c1134e7d8d4a0ca46e881d89a0338c4188801905060a34145819f01f2092c083811b1a0207140e18d4f096a139473e8561096a0cfc2e485870ea2163c12a825d0eaa1d34381848d18fd39f600c800b01520a0c146828b05da158419f85c90b0e163c73f8e7104b21cbc39587311cfa1cea73fc891115a22e44698e7d88161b8c6674e7b84ba1d2a680ce31035234040ec84e11cea0c4273cc4370266098c5984e7782662ee273ac00b02e939c6738886a9a9f0dac5ee4d019c620c4400c81070236092407c800b05060a340cf82ed038e0c8c1948d4f1a02393c241875104ba095472987490eae1d3433384089ce730242dd4d01833e1b5c7238e7104b21cbc68087329ce321bc4398d018816199e2468d010ccd39be2bc824e9cdb0d342b14e6985923812362c6c501e92fee23a8bfb0b7d347668e84f492e714744b944f7891e148c27b4e319c6239a2735c2a70969))) (q (ReplayFast.packedGroup 6 0x21c4439886910ea0f5c14b855d185525364a686d695eb0d0423f494d980e018c08c8cd7064231ac5dc87570eaa1d0c3a5894d0ae6162c3a6848d052e2bd41e783d307861d1a5dcccd3129a15cc2c582550e762ee41e783d307861cb267acda70abd31ae031811919e2335c190825919ea10944a68e2b0af2162c081824d04e6097443d8c6b079e0f4c6d3886c99eb09646038c9c8abf157c1e182731c45301e2328c0699e301a40fd830b03aa002c02b4cd78b0a10641294c0789c2301a66ac52310e9301e6038e5499a71d2c665c2550e61327612e8870980f1b5c3cc806307ae32746038bb98e661cf45dc8728993b0f5c12c825d18d721f44398bb910d1301e12a874d0eae1d0c5dcc48d16670a5c57ac4a717a23092575cd5f1b520c7a56ec7330e52236c39a4ad984ba1d924d0c2550e9d2656394825910d1253621285cc8233138408c4941868239b2208c341061504660cf806305da04642968411125e391c12a825d0e9a1d0c3a788db0ea924be72386d71c923334348839b0c9209646d7829710d1236e14b8db6882316242d18e410d4a177c12284111b81235e13488ab8b5e178a08cce470232067c03182ed0dae095412e874d0e86333434886491abe22460af87028f23266c1e889888233139408c4653852e2fda08cc2ed00c6067c7238321136e046421285cd0aee15cc32983c3079e2bd436b82590735194e36b879104b221a4439865310d91e4639487330e5a194e14b8ccd06e60f4c681439b8e521ccc14b8d0082330bb4031819f136e391c3c8886910e621c43938877052e33341eb86910d2a194c326839b02320c7a3c8c9b70dae398412c85910e521ccc398829707ae2baa241c20b09350c861428349061504be73e874c80c71384097889100c601342418329064207540eb81fb1c1e22ac3c888d500ce04941888bf51ce923560838c9c8f23093412882110f2205d2455c8bb04da22ac0838cb3117f15fc12948bb9c46178a241c48306d631aa241c4831c8d157e2af8125025237bc129455f849a09442bf81230799120e241889116661a94176855f04aa22fc729486187a61daa371c20b04ce09322afc8910906019c1888019001602a4141828b16661a940978bf105da2184130811f024a04a413382530af215fc2af83cd1ca222ec5dc89b70ea20964371872490c32ccc033831105061a94176824d04a2080c2bc820b1c6a157c4308e5111aa12344db87511cc216441ba8c071cdd235645488c5118e1b8c42e4483825e120c67a825289071a94097889117e203e4083801904260c441268069199e09841398add1c8e0bb42418e5305da120c12a88bf84ba38f43aa8d1d0e91120e7288e37090622ee69b887c9167094c457c24d024a041a2afc3230abe0752455cce7115601aa448c04d025e0bf417c84291c56040c08286d319ce01ac44881d303aa051c191824d115707b42b1489199ce0074445c05303a91e6e21d84048f33302c4db479786220d0419f479580ce09ca3c8c0070016041c03383108f171a443248dae8f0b0954496478384aa250a3bdc25512811de6102821880c7003c031477786d611fa3b3c0bd1c291d8612a894c8eb7095449746678b3a098c2ea4619918a236c33388bc80c7018c18845f5885a1a9227bc48f0b261862279c5a70785089e32b8680825f38c40cf82ed025e17d43c2858b044e13cc5e684f704ba1d9c3b044f791161d6c44844f38b161de43bd84f30eee2f3412e878319f21a44359878b1a8a13dc26b87808f1733c43b8478384ba265446a84d70f211dde12e87970eee34745e6878289e7162c3bd84f3179a1e2a3c7c73504b221d23a8c7510e5d1e2e3c584d719f21a44359878f1a8a13dc45b478f914e22ac1eb8c2a8f1722cc39e88bf06ea0f5c66984f50aca1e2a279c58b179a13ca3bdc78f04ba1e543bd8bcd0f0d1e3e4698ad9179a22f23bcc58b0f3222bc12e88bb0f361de427b84d70f1d22be5e688ae8f331e6446b49979cba1b224cac3d7112522ee4cb8bcd134113de2cc852309ee1c1c34582611cc51c1e1ba848f0b3213dc34886950cfa19a41018707081522be46c88bb1a3a22ba464c2390eff048c2f3c091020d13ce26b877e844f162c1768bcd0dae232412e82551ca6391c3aa874906ea13cc11385e71996163c2d785ab0e8e1cfc3a78bbd040a123c603422787ae0984134873f040a165c11385bd0d62198c2058bbd01f913ce1eb819f05da146c4ca84f2981315bc1cb48c98dae26dc723858b179a06a40d28bf1033e0bb47328cd50e5e1cc41eb88c90b5a16bc3968725177a30245e148c997e2067c1768cd70bce09a43928bc30d6205e46d084f511921cd266bc58b033e0bb428d834d1c1213cc18884910d220a2c35985871786082c3924cd584b221c443783d719a6368427984f510ea146c464c4891191334e1ba86910d2a194c3348cd2919316ac26885e704d2061a3c2c5f5025e38c417688c90f09302e12e82550ea926de39d825910f5267673f8e6491a309cc1274785833e1e143cec42d06ce31aa3ccc25d0f311e2e2dc86b10ca2198c669478591a226dc3c2825d0ecf1d9c3ae47858f1609743c4878718161e123c5c78b04ba1dec1eb879d1a8a26743c6479d8efa33e42c88cd48ef71dec6a2879c8f1709743cd8e710f1526de72589b71c65307635885ba936f) (q (ReplayFast.packedGroup 6 0x19c176810704a6067c666878f0d221acc635416f85060a3400c8067020e157c28982531282070c25a8e48801f013c21887a3001e1634187828d0516006400d830d069a019c0348bf105da041c730831f0f1e120c334816e80ab057c3d5404f8862003c12e87a3061a013c39b8cb30b5a163c17682550e961d2402a8746809f10c43d1830d001e1cdc12e87130862097417682550e961d343ab874909a610dc027874e8e27123412a87130ead1e8e00787858a2232da39bc42b0e6d1e0e70781b88eef160c126476182ba1f1a3adcbd10b711cfe2d885868e23056c3fa44318e2210c4388855e8e6f0d0466e47138b221c4a38fc20b04ca0932389cc7f0e051c46007858d0a26377a347c42706fa00dc01983a88c9b22b461445f58b12082c2d48586863f1644710894c83632ff461241138522018e6b08dae80ab0f5470c400f801e391a027c94d0d1e1952007c6d7009e003c0d8811300aa143c3268063061a0c3c0338cb31282006414682830afe041c5f984b48227003c640830d0a22018c2fa4055801e06c418f81130a22018c02a46819b2a1a02383c37312f9044e027800f061a0d341878cb30b1e15fc0d886110032019c176810704a6067c49782550226333412e86910eaa1d1c3598cde82270974089464d8a1e19320d8c1b100c61a5e218855e8d2b058c0af87a287db0a2c1f6455f8e6e1c42218c25504ba1c4a031c51100c506c6027800f061a0c3c03480671966006c00c857f0862144c0d8810704a510c6007804f061a32cc2b9839b88621732027c00f009e144c288830d00d20c3c00d81b10032019c0dc416f830e1342027c6d709ca013a089c2550e99013e007804f0226162c1cd816f179a0c3a1cdc58b0b9a10b4186830f00d2019c4a08019051a0a0c0dc81c30969044e007804f063e044c02a431f86821a52097c2550abd015639f831117ba002c02a41138226003c18f839b00c60bb4186830f00d2019c00c81b9033e0954097439b8226003c03182ed061a0c3c0348067003206e40cf839a863f0c7c031876109b60954489894311b6252232ac5230b32174a027c4e1009d18661028de6872b0a5c68a404f809e003c1ca455f84b620ea1cac2ed072a157c30c825504b620cc68e883a8c33095412d88308abf157c6e686191a3a192e12b88248c33095c40d455f90de095c40c4395872a095412d883c872b209c12b887c809f003c1ca855f00c62fc4176830d061e01a4145804f0c32095449c46198ef61d6c73786650c92095448886971abd013e30c864b06ea195412a890b009e0f3c1e9891f1c2a33c467a854109b6067c38389348cab0954499464b84aa24aa30cc59107ae39dc3c2848d04aa2ccc484455f872a003c0318bf105da0c3418780690516157c4628887116222f41ba8619009e067c1e78cf51c6d157e32588b51106229c1ba804f079e0f4c44d8e151b4e157c2a084db033e1c1c45b464b8b220f5c325848d1cee2ccc440464b87ae164473b88a8872b003c18f806305da1d84449878307ae0954498891306ea013a18fc1130e79013e14b83950caa19fc325868b1abe0c7c6668157009e067c0eb469586d60c322fac73f0bea0c32089c1130dad19a62bf88d08c9b05bc39f831082270974089440b885a1dda089c00f03821934176830d061e01a4033801900160a0c02b80a90226067c0dc4113999a1a543a882590cd2102c434811102260a5c55741b9820e06e2326c0630e6d07062708e4883732354128400f8e3e003c0dc81c10a26193238fc00f0a2606e440a825f0e5506e600785110372172c2e3871f0382204c12d8513103a095441d481d8a5a1444289881d04aa20b446d8836903b143c28982551069204e2e585c70a221c7c296850f0a26335c61588248e3f168c7208c810bbe0c2c6de828b1bca10720e0c00f04ba144c39b41b9801e144c0dc871f0a2620820dcc1b904b606e40e0800f0a262ee20e0c25d037106f60af87b28373003c28782ed1026207468f8297038233340de81b915d5070614b81c09a3f144412b88689027204c0074c398872174a40ec25f0e65204e288850f0a260bb440e8813052e136c289850f103a123461c8d1e9a6f122c2c98bd29a0708142d085ee883310642c348d390ae096c4694d0184aa1cca67cc25b106933c62da80bd078d33560f3824c999f335443e4c399872209a603c5a30bbd003e0078ccf180e1c42389c25b0e251c463888cd784ae1c9a667c00f0e7531ae2c985ba9857207440988db103d301e12d8bb984aa1c4a410c25d10412b761458dc292ff0f4c1eb897e82df006c005816e8e7f01a439f494d891e148c277473784b21572326c25b0e29070634886950c9219346af81c1063d1c7e39b825b0e3d208612f88208e7f07f44a0473b84b209742aec25f102105be146828302dd04660178056801f013403181190aba1a94209825104a60844105873b0e7e3204185800f0016339c6e881d28e7f33c4139473b80ce0c2c00580571ba2075a2aec55d1c8d1a5e0af87da8abb1b5c031811919e2253445d826d1772235c29682ed0aba1cec3aa87270e961d3c39f83d7091e164c10285bd0d6205e435384ef06e6146c34b87468e77018c08c8cf1129a22ec1368bb90aba14b4270825515ba1cea5dcc04d084a333c185800f00d515764a6852d00c60964270825d10f6) (ReplayFast.packedGroup 6 0x3ae60f7868a9a2b34546774eb78352094a6e2c1e9045a371275ac42f055e0e8a759c533180d3ac65da84ae9d5f16b422b85e29ba3049c6e84ead80f201d45934eab82863312754c37b1bc716d405e83c89bbf16346ef4b13886e378a31cc595086a2ffa179c425020d0a7e13e82f30c720a7a55cc035074513c628f84f08833106412940978a1a06b4128824d0b06025c36e8504822b04545898ab89c2f0dec70b4ea78a4216646014115822a2ae2752c3b51b693a8e29f854306a6178a55ec42f07550af609e827b05792ae655e810915713a8613d814105792c4e0878b129d3f1ff43e281630f6120a60ad815d1189203e407885d02b620a2407c15f02ba203a74ec087015d323e5f48cc4903310ac6474815869637223c0c403020d1d061da83d8812b02540614181827a0602384c8191029078e3a0870902fa1e020a5c14b03c6061a74dc1dd03fd39661a48285059d1a7e2908e5903ee1a7a74cc1e103fd3a5e14188d09cef142473b4e9586023322749c42508861072748c1eb03192bd62208af508353a3e21a84709d1b16142bf83c6846f153c6cf84a682f709840bd82369d171a143654c45870e0f225eece59188a34fa325cc310d6e17cc325468b891a19fc3458bdd095117c62ce85f11831000e32180029d1330bc0c54e87876a325a741c04b03c601aa740c27f0575024604886dc9cff0d04191805b00ae002c0178dfd061539f613d8393053939e61a0832300ae002c1844e7789261402738c5270a0139b65b482211719398e24c8cda97232e4425d8b889cbb04f415e4e4b89fa0c2a1dcc3730771390e21b864c8e271c4c2a84e3d951212ec5484e3384163362718c67b02f234fc5eecbdd02ae067c0e9497589161b1c36486cb0cf619dc2f989749c57336c0d687768c971484325807f0cd1336e2868cda9bf3133c4be4d3b8b3234ea643c42f190d0ace28c82b299fb145467e4d27884e349a19cc5a90482380219bc3390b960cda15ec4bb057a37e2710c02b1841387e2d185df03da390270cc67b095d38262d5853d0bc124be49785ba9c030ffc2e24dfb8bc2079c3d58251012e041a6f9c3f51c01338e2978ce29bdf10dc60c4993808e013419e48e38092013421044cd899a161a027c04f11c6264a4d9c385051d26364d9898c9bcf047c46d4de58a5614025a2c5d116893756024804b04a533de22f8cf71ba304b41274dcd868a11826e1cc8b083d370603481fc9b77076c0f08500967711a42e88467167536d604180ae85170a2c1844d0d952a2df40ca8b68985b02f46168d0d1b5307a40c44da783da152267ac23f04852a3605b809a92cb2e345d485d117551c1e67a870712c9083e2d9820f0b0d2a065468a811baa2cf2107c20d041d366612180b501dd2a366cc8a8c841f083c00e4ccf84aa22924bec1eb0311238e21c897c91c3238c29188e090ef333c43b4d99832e064454447db84aa1f6a6cac0b901dd30b62da8c2c9aeb2e345be827716512a365ae8dd515190236046808f0b0d358643e81f711b12fe60be8bf8931b164c4c64d5f84aa1f624cbc9971bc5356e4448255122935662ed85869aaf098c61a4d51891a13ba6a7c1df04e52ee62cb8062905b20b45dc4d4b87fa34126a2c3e71a0934a61b284869a3f166c21d83771aae174a67fc26b0a62178267cc36718e133d61ba837712c11eae13587ab049933c61ea895c990f14441528c86930b0f4c4c24cdf8876101a39bc2910e6d335e12a882e8c9b0dd4203c6b10d5e198c5e2864d080d24e61ea893899a30f8467f4177806e05da640c2ed080931fe288833e89370e1424d4c4b886e0c7c6258c18985719846b14c1581f2358a3c5c78b17b918662cb86189817067c28d84f08feb1ac43fa4bfd842e2f462dc8bd11afd209e6cc86988baf166c1bb843b1aae175a3b0c37904121a9a0dec1bd04b61d820dec1bd104d2fce1e88652905b09544164bb9977221e25f8c59b0b3a216a5eec48d09e12ee612d8838976b367c2aa4bb383ce303a599c48f0b42147425fc17d097d0b0e161828e96630d2c22d4b2f9b7613ba1c4c01b0711095e12b8cf910e5095e12b8c1495d70a2416749b7852e314411384ae92930f1c1e4834f08bd24e62ca8cd09263019c1b7492f9ab21552186c34b061924ae1a0830c92230bb41488334921705e45e287a29213147c33348dd845a093246dc2531a52093a46ac65f0d3123461a5830a8bfb10cc23740a38412081c2fe80a2916f04fc456c5e90c3e0682454c0bd1be5229e2c584911aa10c7e1ba8d74825f04bc18f489384220932441c59d1bf52206409824c907b16442cb859311f920ee1a5834d180d20c640b825710d920b6411825710f1208612782510096204a40ec0490096094240cc819176611b4598481988d2119c5964815965e2ec42358bb490270844109801c8feb16f42cb859511b91e5e3cb833c8f57079c2f047a3891e148c6a58d6a8e6f0dc41d147139c3e1a72334cd5b1861192e290854e8a1f143c688455f88720f542fc452d841609a412744f3841609a4126428d86f60a3224ec00f0dad120e28886a4801f1394007443182c6057c3d3428d87c613ca007c00f051a26da18fc64b10f50c3e2d9849d0b0d0a360078c0a82df058c0af87b0809f10ec21b8982801f10c402787a3061a003c2968cb30afe0c3c00c830d02de)))) (q (q (ReplayFast.packedGroup 6 0x10408d80ed048608fc26d81888dcf02d4373800d0022339c1b18d9980f201d450d80e914b11b9e37380b500f215845374c678b1238ba373c0b50082003400885730aee0f3c3738ec7016e319c67346e7879e02d4020800d002207ec373836300d615e42bb80b30136046c07746e7879e003400885c90dce121c23f8d65069e179c0678d9900f227ea6ccc13b00f2299c1da8a088dcf0104373858b1c1e15e42bb8e350136033c623ca2713ea29562f5813a8dcf0f3c2c58e0f0b1229542f58d99144d02d62c58e0f002e17240fd80b50ac2156c16d84db05d20b8c0c48c47130e031c05b80cd1a96285452c8a2714b627d423685eb0dcd311e2c58e0f0b9215cc2bb80df01ca034c6a583c914be29ae537807d1439297e52a85eb14020ed451445eb8b1216342f58a5f07a20f5444a4a5f8bd616247718c468bd7162c2c485eb188e0f4c4cd815f0fed17ae2c585890b1a0f441ea85ea94ab162c09d881b13da27ec4f5846d14c5261e2b985770792162c5138a5514be296c5028a57146609ec1da84bb1cba227c0af8986941b0ed41d78a0c940f281c53489f914d604ea05ac0b50ac2274a05acee9016a26f400b85730af207ec7728eeb05a6136c17089cf0312275411d83b501b604ec4dd4eeb9dca07ec1aa8ee9016a26f40068011002e15cc2bc84db031208fc11d8dff01d2036c17589d513760d3c09d83b113ad3ba62c4824313913b9e07189c89dcb01f44df4ee387a622f2770cd2f166e075a000c00105753b7e129812504993b7609b84849db704dc2404ed982ae37f240ac45f1b8601aa206c7b70d2a1f52192c325081a20526c5c37b0e7d1be62898d8a8deb017c023804b03fe0752356c04d00961ab2379c6f307a60f5c37c46f38de60f5437a4ed786ae11d2769c37307a60e5a157c515085e0abc4c94ec98556385a597c2ef165e10126e1c06100ba01340248dc28a8b15142814ebf884a108264dc04b0092326a0cdc19b04313a963938e1d0e051d6e3ad8dae9d0f07140ef8253024a01aa082c493003206b41098cdb0d6a094c1a681050611397e025804d0d690ad628b82b51cbd35de0d68d5b80ae075a682c49702d633f267ac58b1a41130e69784c30a01258614b8dae871f0d34350413b871e04ec1e789611d9204e240dc5890b1a206c4444c67858e0f224b0c38f0dce16344b08c3d87ae391a61dcd2f0499284603c8077149525762b985790b1237fc6338cf48e2328ac2b08a248bcf01e452c438f82760f3c09b86db071e1c4405e85e6912f0b5c52b438f871e1e362c68e468bd725b40af87e6871f1c442b983cf0aee0f1c21f8433089217ac1c780a1112d1c3e3c6815f0e1d225e2bc858904aa1e6445c895d0e911c4661e85eb879e02742c4858d0bd6225c12180f3142222241c98710912f17ac1e7813b0db604dc2b985770c0a0f1c224843f0ae60f3c2bb83c7086615e42c4858d112e21ac43d887d10de0e3c4ae48978b121e642b983cf0aee0f1c21983c9069e15e42c68c3b0726225c3618261047e3a0c1264c3b8ae60f3c2bb83c90b160b2412c878f1b6e1cca4aec407186121261938cc68e2303cc1718a548bd717ac05e86048bd717ac302c86d04b21cb22f5c13b079e1b6c09b85e79d8a18142bc8c3b087e179c46d413b879e02742c4813b01ee03bc4ae83930e2217ac12183cf0b92120409584870076162c2ba85730b1202f4118889d11461eec374886d1a0a0b5c5e488a103ee36dc44f84d105be078452245eb8e2225741e7809d027603bc2c485eb017a206e71b889a8f7b1ef445a815d103517ae1e7809d027617aa388c3cf013a04ec07b85891ab6090a218c4310e2221226adc09d079e04ec07780bd187b095475f4a63987a1faa50bc58b0b12139a4aec95d0b1a356a4aec3cf013a04ec07780bd0bd7162412180f6827704ec1c985eb05c60b9c03e8a628bd70b8c50b413b879e15cc2bb813b0bd635dc50a80d312b935de6bb813b188e11b474380d305ce2962743c5eb14230f3c2b9857712bb0b6c1e445eb8b1616343f0895d02be222209dcd77142204ec51380d3140236d4303863105ce0f642368a2a8277162c015817502760b9c16d82e30bd6034c52a8a5914ae11b41ec8c9712b7183c32d45eb879e15cc2c685770792256c2368a6314ce2824011827b010617ac7524a118b16285450880d3005627fc0ba808302760b6c50c82e3142e008c743827b000535de1e785c905ce121a623c58b0b1a259c3f1815f111930ee2e485730aee0f0c16b847e8c0b172465586110c0a35dc0f68ec9188d190661d84a68bdb190409e85ec976f0f3c5db8ed314353b5630786349da711a42368a709da30c9c15b4ecf865e331a766c48b1a053b0644d8255123d25862c489608db73b0c36d4015802a3b02225c5c9026e112c2404ecb8b92111c1b2847e9bcb15d42e38de492c3228c2c4858d12c202843b6445588aa32ca764c5730aee048408e83c69d8f15cc2bb80bb078e04840774ec58af23752761c5730aee00ec01f83c89d8317242c5858d0b8e0014026833b056d39f6090813891c7008c73e46f18b9215dc03088e308b51b9e2c6876b113602844ad46db8b1a1bc436d80a10dcd3afe2c6891510da02843a34a6b876a0ec453542cd859a0f1275ec50d093214020b9c1ad035e05ca25fc5a1097d3aee24c85330a01) (q (ReplayFast.packedGroup 6 0x79c2a34827904e153a11bc521046d1cfe21783a28923124439f4ab582962ace0c68ab183d20932557c1e9031d19be24589f088e3198c337811708e12ab60ab8d368cd714243354aab870633ca554c69d0cee12fa553c2b907912a9624485651b1e1402551c17102ea144c62d45578aae173253bc4c71d21298e2d5844d0a76177a188c33f08520c4419b42bb88d20ebc15d895b07b1297e31e82ba94a7019c6544a3f80ba04e2459c1ad020a22ca51cc08b0236041a51ac02d00ad28b61f78c74943f14140eb834d1b95269602789a4943b142c6f04a1987aa386a507c50d035a075a501c3570a9d280633d86211b6212a2292c5251cc527fe2958be493e30a5c25342cb870a0b2c1e449ef806600ac07949eb87ce0f1246bc44911ad27a6026834b1ac9279e0938b3093cb15f42c2823892fb25f42804237891608da4f1c6db00d527861bd8eb4930f14742a7491b854a2af248ac5170969206e1bb8cde8eab0f4c32946e7825a1182370c50d035a141230ec301194d179e0f68d68899f022c08344c98a7e151c1a68504881f090c2e180ee84ef0f541eb89148343133c0d04231881e041a0d0c5e715520b5c2f385610c3a08c453b84c91562179c0d08cb515562ab417282df019e2ad45578aa3076a09ec11082768477052c61b81d6834306845538c59156e12ec11d8ab0834307740d08c5d15651b4661781888cd7124c25a44cd8a1a076211dc1a10475132e26584cc8c3b3a6c55345e79566068603c807d0341133e03d807703432a940d08a76846306841188aa4899301d4552443d875e325c21e866b0c7d0b0609480c284ef0b04058423b85ae2aca118c2e700fa2aca0d0c0e51555061e0358ce319660d142b14115822a2b4a074c4cf1d2102ce57c846715f902b64e38277139500fe48d8755014221ea01dc377165d0036056800d007626fc0c380db01d2033c4dd89d5137a04ec1da83b1139e275c01f80b2830f02b44e4803b801a16240c38243142a00ec0738c66807716240c38243001a28540668a05007627d401c813b076a0ec452b8a5d016704840594187807600e400685730af2061c07280eb01a627ac50e89ff0da204ec1da83b1047e286450f812d0165061e0068a15030e039c52d4187807627d40068a15007204ec066800d142a15cc2bc8a0504720ed41d8811f14ae2974059c34f016503565168a011452283c4f6403b801a037c06c8a14801b02b4006858d0076086c77486e70b1200ec10d82430476162401d821b048627d40568ee9026217240e58a271a9629541748c66807702b40d980d5007626f40c389bb00de32144dc8601038a072c30e89c5034227020c3c00d130e13240c3403b85d200ea06ac03b015a035405c403b8ac204c42e48487046200ec0c386e1018e296c02285e7188d1b860988231007600342c686e701e1132628984db1dc100ee098803b01e908c60c38131015a00342e4858b0ae616242bb8513048608c437089d501de3aac4e089871dc2158424389d3099217ac23683c914c6206a4c3c58d01691b862b080df0dc201f44fd46e18b12061c1218231026206cc3688a0b0dc232140e281cb0c0228fc516861d034304fc0d046d181be1624121823102760eb42b085c9090e01142f382db14bd0d961a883648bcf162c63c43659bf2133c00d82ce830f061c1b2803a8173035c4e4403b807602b477480b901660d8c3684365830e031c06989f50262061c06a836501a607ec2f38a5a86cb00ec2e4848709020d9409580b28bcf29545138c4f0475061e0c3856100fa179a4aec3b501611b9e01480a88dc301bc4f245e780de278a11dc06f13c1061e0c3855b039602b42b9857904763ba426d82e905c60b6c4c341878ac2072c05686d105c60b6c09885c90ae615dc6a581870da20ba41e48a5f0bcd1b4603e89d28bcf01f4537418781be038c17540ad815a15846cc40ad815a061c3738041001a16342f386d1016a03ba368c0c900ea27aa2f3c0ad0b12061c12185e70082172404e80ef1b2a00ec05986d11a522952368c075143902b62c4818704861b9c0e280470bce00342bc81b301b603a406780ad026e1b8436882528db7113465946d18b9215e42c68577020e093457a822d12ba00fc36886db0326280c51a83b514711b862e485790aee27f44f889e714a627a4083824d15ea08b44ae89ef007e3b0c0c989f9076a1b82529c13f0436294c62a40ad830e162406780e901b6090c10d86e7038a179c0d980ad13fa27c44f385eb027e294c05840ad830e162406780e90486086c37381c50bce06cc52a8a3f141604fc04180ad14a7180430e81a0830f05fc373804703f6294c63d811d030d294e2c6800d0dce02d42b080411b3203ca373c0790dcd1c2e3ea82590e15286e03689e0941f0ed409d45e780f2179a388c037056d179e2f386e780da15844f140ed8062162c2c680ec8bcf072c0f780790e210a0e01a80a881db0a0c76840b5805a02a2059c58b0a26339c40280471af1003605a800d0166036c03c80750ac2286a006c0b5000e003400880ed19ce01e40368a5913c20d7c02b418782720d942f340ed80ce02cc044808b141e162c7078a27016a0034008801703f603b46ff817f80ea2852076ca050ae615e411c8a53030e28cc0c9813d02fd02ce0fd80170dce15e42bb80b3013604942b98589016a) (ReplayFast.packedGroup 6 0x2124087810b15b521260d08109157d1e263b8876b08761e2241dc0491cad20264048acb00fe2b12404c07100e62dea235c46b028634bc7068da91a851e6e1f9871388560eaa364c51d10111ace6d48c3a8c5b35941d3446b805618b2059c43308d611a4059446b961e11ac57d463b975615345be462d828618ea315c5e108c514ae1e983d70fd514a608f813888332ddc1da8b048813178c2408b2f08fd0f8e12085a91b390cce13484f3181617820fdc333198d026636a86970da606b40fd84090b0615ec249849919f63b7c04c8e651946149c1f185df10761b746738e0f1bf910260fd8697035a336c67b8533083107ee34b8727035a22e4204872504c616740fd8cdb0a361754364862b0a563b7c10185290a4a1cd45fc87008a531a5c0d681fb19b614a42868e650c5a1322295c69703f6336c29484fb0daa01ae369806a8a5314d42958419813239920fdc4090d2e06b428685830932093476f809904e639940f681fb0a06322473f856288131a5c0d6850d0daa1b4c10586e3049a099420c806b09f6127c24c80991cca27fc204850289f71b841a68cda88331a5c0d6820b049a098445c84fb19b63a0c28d841889f71a5c0d686e30a1a1b5436984a10926126404c8e6509f6140c2948ce719121a96017817489f712642498697035a082c126826519f61b8c28684fb07c61a94209878287c71cd43cc80991cca1a5c0d6850d0daa1b4c2818e7719b61ccc2c1857b093e093476f83e30e4a13cc1328aad081306b42868dfd19ce0bec1828d77000e268a1f1c21b1a6e055c6fe8ce703f60d2c659827281331cd434b81ad0a1a1b54369854b0132160c2498cfb049a3b7c39983e30f32102428d85210a0622e41358d3702ae01ac17d83051aee001c08344098f321a5c2c987131a6e07bc76c43e38e4e1a5c0d6854b0e6a02642c1824d04c2122438081f707c6154434e86990cee2f1425f8d6b0e4a13cc45c43e38d2e06b476f824d0a1a1b4c28d85210a0622e441d826b1ab9026639386970dc2336c1a6851b0e6a06b42868e650daa1b4c04c873307c6154434d869d0cf61acc69f81571bfa36ec22e84f300d61c941368edf18d609443cc810308110f8e34b86e10da607bc6448dfd005e055c69b87991d360f8c18388128c5b1c9c34b8e630a6622e428d862d04161c9433386cb0be61c9c6e585508c5b1a5c73185331172146c24c81ad049a3a6c1308419978e1e6204cc6970e4e06b4732858b0926386c28d870103ee154434c8099178a14cc45c86670e4a082c37185b319f6229c20c896881331c9c73286970c5a1c040fb8e1b069a146c249804d0da61cd404c830707c61e642c987128c5b283c424866a8133386c249858b035a05b40b588131102007467d86a1013235621f1c6971d3615fc101858504b20954741872519b6146c37081ad0a1a102412882610d1207b41f18eb319ee1cd473285a10e0205f40fb82250aa217cc31643e384b20954397872505da22e42a086670d8e198c3cd87311cde2ef4723872d07c60f1a3cdc25904aa1cbc17686a5085a10ac1e58e47079a0dd43cd872c8813096412a872f042615fc2c282ed01f2091c36e877f1c8222e43338d1f0d8e1cb433183c708120fa43984e9b9d06162466d86e1035a143467d824d1dbe07b42e682730826168c4b485869d07162437081ad0bea16a410586e3083225a467d4d95932a09546ca49a38372019c184495f92be268c4c783d112f105060a081a29ce3143425081ab0a0132260d68c889c970d347254e29809638a2255c48b02be12aa733c49f0942359272ec31509dd38d624e8cde9c5f0e0c1e34e279026236a710c3b51d01202e5f78e9c85e30bc44058e809c3706b473b4dc9869a3722705c5af0886178a704c26f1c1133f675a858119f9246e1fc891a9a570fe46954e0586ae15526ffc3d7182537ee33586d69bf30fbc077491582ae2452153c2a70cd537c63a583d70e8903c612180f09bdb0d341844de1808e07426e5c1f70e0136f600c800b015136c61bd8d309b3307fc0e84d9584ba1d0a6c7c8b50e6604cc4394d8b887e102a6bcccc703a135a66de841a8f2709743c942c185ce158a049c0930581266602789989acb0294053801c945b16c45164c398b3630e2694c58d1b152bd62128af498cf0fe4633444b87d6112a68ac0771d591bc602e86f09a170f947544cf9875e325a67bc5071ce100f601e8e8299d70f84685498d8b6e263266fc42719d511562d68454802b011c00a4ca984d637ea01cc0391c410fb61a58cf6850b0a141f6498d8b222632187c42d19f10836106830e801f13a40074c8589fe14141a88e2693cf105c4f34c218066308263dc42d090d31e60928d548463049c045823098eb15f47054bfb83d206325f9c29707ae345213cc27917f50c8622884271c0a0c8467549f189162fcc11389f0911710e4366424b8a32092c4458812989b31346f648278a42209a633c0a7055a0e9a454c20b049a34bc4544c5584061a9a627c5990a4225d43b943398672030a623c2a1074508e611c8c378efe093a464c5af0a5a082c13488c8980314845e345538baa30042a94c2f89162aa42a74be5859216c41bd83c29663122c25f4b2f868e179a329c2970ca6089c2534afd9cce106a569c26f1b8d230e0ad815d11852af624587731d1637c255bc50509fe))) (q (ReplayFast.packedGroup 6 0x165c2dc8aed0d621ae43318675125a2b34102872710e221b443781171d1d30761028c1d159b123433d86a71b5e0dc46cd410d8b2e027408682770b721ac43288ee30eaa1d166c9825d0e8904361fc8f11021a036c06c8a35152a01b45664f1192423c44499c87107aa21b2490c93307aa2482788c597091a22445e94f0f842206a4594c2531dbe133a086c3f90b2e16dc2dc86b10cf63b8c2468d7f094e0a44693824311222ca4393887110da21bc08689389883105c0938c409e1b1edc59988749a7b21ac69e886c9e171d544394d938b721ac432883951da6241a496c90d126624846c9892c99970f7c1488daf1de9327612c8cca8e9732743a54f0984aa223277ec5bb0d62123403186a705223bf2783c1a911013c1674288589e0709543804f0184aa1cd2422c1f110893bfe0f9882e9dfb0dc46c34efb97ce127277cce111d22158a77bc17d10e93bd612a8e489123097444846958d2a10340ae88108eab21b4434875510d521de3db8877097d3bce12c82550e493bc63a9825d10f13b8e72788729d2721b412e87469b9f2f040d48dce8033004400c4e6d8b5a39b22b2c3d70ac92f262bf8e92846735ec5e440938466024a50fca1f0a0133be0238cee995301946544d778a1a35da142c5a70509220640e88808ebb389445c47598eba0f5c1ea87589d2716147718e929ddf30c471286b6985709b41358c2a9c5f227412a8920916b24cc12a88b49aaf148c6ab4d01839601625f2c3e117c932f62d58d6a91370f5c1e9889a930b261449249a18a3e26aa3c7c78f04ba268263bcedf1346094a623ce2f1a021d324c2c255114125fe1f08d0890c32f041c3c3f9074a0fe46238d548427098c3da410390c20f5c4c241018206040420f85851ba104060818420817f307c0e18ede80330064003888110420694080806a8137084c1c380bf0202026a05dc2c907de31dc2c280bb1ba23852478ceaf19c632f23f1c97f0fc51e7e1368eae8b27164c47846ff8f3e1bfc12d87008f3f097412f879e9ddb04b409483c498ef16c41648c769dd70fe46934913852e244a478c5950b2e23c26b4c4251ad13ab675681d29ad315ec6b44ee58a3232da771c443048e178a1d4cecf00ae0ea4071873e9dc335546684edb84ba1c0a76cce3f1b7a20826b4c581088635a469241dd9a5e0772733ce67089a0cca768c12b047d27ae05e89ea84df09bc2988dc69d9b082c3d14c098b7a1ac43288621181208626afcd5f0f853b1e03482ce83bb07740c447e180d20dba295c52b0fc13b0e5e0897d9aaa37ca4aac3d707a625524b5cd2f12f907760ee81d2923f3b0c12a88ce90c325ac1ea896284ef09dc48f83d3122d1d76430875c9d871d5c12e887c9d73396419b4eb391a21272756c11903a9267e21a899e93c30f944f04eab86be01aa754c067027137662d782711bb12f261fc8d171792349a4f2c7d704aa1f02368c9e50da13a6e2c0841a9d0f09c41378cf09d0716342c34cf186c601aa4b3c41b0b92161a3f1ccf112cd1f863f083d50fc51f76137806a84cb09943ee426784ce093a3eec26700d51f1e3e382550fb90ac6217837f1782355415883aa9cff118409384208d4b074c35281d495732ae41d24e6f995a03d2704c12d00d5298e5318e091ccd39b622483329ccf0ff45c9806a9ad710946b54c37986e08fa5e4c2a11aa914f62278bc88a7714f429d806a9cbb09543ea4e2f84b209744394e298592342a31dc63b174536c614b806287bf0f7c6d84e27887e38ba63dc36b18f5389628f8e56973f07545f486a49727113c76d4ac99d461782563c3771d9910262e581d8866710242ef431b8b5e0cca18bcb9f06360c5c18a8ac686372e4c18d8ac8973f2b2c5cf83191729376622785e29b5b168c2048c069acb04a41e64d6383fe074a369c6d31c5120ee369883a88131b4c204462d8da618b26aec6d31ccd30863698c209aab1b4c6b24d0f8da6389a642c6d3190931e63698c7884971b4c12549e98da627a24f1c6d313c527fe36989fe987f1b4c61f45e78da6179a0c3c6d3030d33be3698e86841f1b4c1074ced8da633b240ac6d31029339e3698d0e91031b4c4404ce38da6338a409c6d310252086369882099571b4c6d648058da62012637c6d31aa930ae3698d5c983f1b4c6734bf38da631ba35fc6d30d7d2f263698bc8803b1b4c00e4bc18da62f02340c687097d193e0bc86868acf1b4c655861104da338a1f4c6d30b4611241f48e248acb0a5c5f985650ace1a042534395872a33ba238c15f1bb1044621a81111826307c327810d1855044608884711ac5395e2f98eb90aa10e2600b83889c4b10243084dcb8da63a5467983010a0e092435f85028eef06b43bb86e08d571aac1248e948d57142c180861d0a0612643554da999e6160421483010c3a092420f4ce5884a149c2838ce51a4936762c38c958da632526b5c6d3088635f42048d249a870f9468b45338a66398a692c4430bbd1a4e21486929a3f110c2404d1397362da425d8baa880b0c54202463987aa18e266ec1911385220e0be8882996714342804c89884a3492635c4271a2531361ea8c4c981710d47124b0b9cda2c2a5fcc40117b12cbe2158cdc95f710ac23f4ac5943a16046794abf835e094a4d1c37d12d1229e1768bbc90932ccc46a85508f7b14742a7ce5d0a9d10c621887bc821f) (q (ReplayFast.packedGroup 6 0x22e2012c9e11c8d006634b800f0146144401283eb085a37ac104836b1b16102c2bc844b001a3b2c2b1868911b600640834025801e028c00180251c8e1be412c8c9d07ae001445c8d5709b63c02012c5970f7a045a002c5ad08aa1e7c67f829280071a5c00282b10146003c0028003085a0fac28c85970b761adc77180630522264c736875d1de1000e2cb874b1dc612347788519075a16dc2dd806317a61ac435b8291004a19ec3288e251cae22e428e878f022e391c1eb829507de0b2473482431d4a22440548b9b0f6e37fc15f8159013e000a08bc3e506f61cfa002c6970146045c2c58c9f022e003c051859713c21d2c72383d70b721ac43578bc5042e001445c80a91a3a0dd45898e4309d63152054c86f002309743a440058b6e27842d684550f3e33fc12182930092001400880470db228fc05481148527144460f8186842f10a42874117801e028c28885970df2045c1f58c7b06d6082420581370866111c60f85630a363b8c45c85d30d161b2a08bc117001e165c2db874b1dc6391c1eb848d0b722f4435b83ef0d0a090c44887b709b61bb43c785ad19fe05f40c68b68822f003c64c80a381461a5a07dc48f0a4612fa051c2170b2e045c2dd86af178a1ac40bc800f01f60fac149825904aa36547328909117216b46b580a28527138410bc597022e16ec35880fb001e085c33d8cca842f391c6ca85970b761ac433d89611de9082637c8566822f08246ca82171dc6135c27085970b761adc3428116842f391c2cb8db0841303ec00783df05222ee410b8ee281f703ec34b4135998e076207dc1b3026a003c2cb8d9501f6096412a8c9d0b760f5c35b8e470d0a082439984d70f1e13843808b331cc908262cb85bb0d6205e433d84a5091a018c6bf886d05320a4c3b040fb9b2a04d400785970b6e1d2c1eb8e470b1a0dec63380fb1dc633ac15584d70eaa0274052878f0486123c2dd86b10c4205e430c82ef09de36844a6851b117216b42ef8e89061a2d940be84e10fb103ee09a874b07ae391c1e785970b761ac403182911a4e3654149867b1afe00940d9889102f2198c393886f05de1cdc1bc80fb179504d634b82090b2e17bc12a8c9d1b2a04d42708e648bdf06cc10485ef001d21b61f285971a4e1ef6148825500c639222f7cbc30d6205e42cb825904aa3654623848d0bde1d6c5e883ef052200941498d270ec31cbc17787610e6d1e5e28b8dde8413165c2dc86b70d0a082426b84e1022d1d562138ec88ddb21dc43a461990de1bb43bc8ced1229082634b859704123b8c2f7ce47072a3652104c1b30b2e3654623875b05223bac2cb875b05262f4401285b90d6205e424686af0c32097443782ef0e6e0de410485ee8c33165c3ad829317a200942dc86b102f2123439387490c320bbc1bc8737916e3332187c95107aa253a051c72f05de135c6d08734801f028c0078737061e165c2dd86b70d0a399412c874589ae1cd459987008e6f138405142078b16348434b413586ae09e2051c00f026a081c12a80a3113a0f4c44740a38b2e12345e980a300c518be44d888907aa2232103c135001e09547248597091a1d6c5e880a3804a165c2dd86b10ca21abc12c8e470e5a0dcc14a8ed3014617ba09ac00f1dea003c09a820708560f3c2cb85bb0d6219ec357862f00c504d609a8ef5001d04d609a842b07ea165c2dd86b10cf61abc3ad862f82220a441018d310756349c1bf869709ef375423acf0f1aa90c3e12a800e84f309e44974135801e3bd400785970eb616ec12a82910d7219d47758259193a1cbc39681351d1d081e12a8259193a0f54396400f840e003c158c5970b761adc34284d7022d0abe5e48586822f045c12e8f0d10f1085e28b842b1a21081e270800e821b10b41fe836d061e0cd4205834b1919003e086800f1dc61a5c0d985970b761ac40bc86510cf61abc24680631afe0a440128217055e1c9c436875510d6027c21683670a320dcc14a83350bde0bb410388ad19990abe2cb892d0b75085e3288597159a21b4769886a821b04340074111891a129c39b85ee821b165c21583f50222043434b411187560a440318ee2821b165c21583f5014e3b8c0318efd0522081477583a30dca3c3c5e0400f8b2e003c2dd86b70be6044408684d7042e21c443c887506b6261a10bc2051c8e1e3c12e892109ed045e381875316661d3a086c00f02220fe41558d27021a145448d8eb5055e10bc1bf82b10f2e341435e410d8556349c2db8d9509ae1e3c1218745091e165c2dd86b70be61ac40bc810d172e1ef443c41118b2e16ec35c86750d62044413b8aed042e1c9c4388879022e0d6c23a411187f2044448d8d2b0c5e10bc15286970a32264c78782b08223165c2dd86b90cea1ac433d8d9502221d16499825d1ca60f543a34111988e12346d782911a4e0434438886d1cca302c437410d8c3209743a383770e91003e2708597021a14441b4874504ee16e4358867b15da085c393887110da21cc4358daf0522044408b886f189a10a4219800f0669085e10b8e4e95db1944771848d159a34f44384acd840a09743538e4712430dcc3a3474587f234ac3178c8706fe2f9c007410d8b2e043449082770b721ac43288f0b159a1d147714acd8b2e393c13b8bfc925b1ac410bc67b042e35fa490c5970b6e0fe4121892d12423074499492d9a2e) (ReplayFast.packedGroup 6 0x30c45e986b10d6e1abc244856b0ada19ec31086630be62f142578291052e041c12d8219013a06c4635879b12fe083414a84db0b9e30c43588663041a18e43708cdb05da146c6d1855f0ed10a5638e87750dc20bb46d1420d8e361dc43c48c810dc106c612d84890e2a1d7c28681ad19b61494552851b0ec609842a8824d03de051c352410782ae30c4358867b095e0a5c14885911a6e1cd439581070e6206c439683d508720d645ff41b189a625fc0a38cc4820f0a5c395888d02e102a615683aa807705f44604005800a184477a86111dc600166ca8669041602a412a825901321b5c083872d0b2a001401d8c9d07aa1d6c2dc829105321ac40d88663117214b407c8c5311d900ee0028e470b1a02641058697085637ac01d85af1bb20abc134852d0f56371c61b8ac91346132a01dc0051c8e163434b842b1bd6267404c86d7091a082c45c851f00761cbc18287a6820f02a412a8259013219a410586970c22041c64e88dd06f636cc1f0820d0a5a13cc24c83210efe06a41508d850945083645c825504b202641058e290f4d02a6334820b0d2e08347498595000a391c45b86d7091a0a543a583d50eb616e414c86b10d72198c0bc8675036222e429684f301f2067c62984f501520bb432385fd19bd06c63578bc50d6205e41ea8439103631240d8864704c2351c6664295800a391c2c686971936082c21583f31bd60a5445c85af055e09a429683330f5630dc6e38ac9197e132a14ac0051c8e163434b842b1bd626741f986d7091a165428f854f007602a46938291060a36bc3ad878f0cf22f1414a403b887600ea002c5950009083634b8669020e1d2c2b28e4706f622dc10688b90a5a0f8419087870efe3612106c6d704161d2c2b28e4706f6163464d85910f4e018c24d820d0522219a083c6970cd2041c46b86d7117216440318291052e0f7c7234399852e0e62182c58d06fa083411941078416283c6bb8cfb19b237f46778007024a041c17984fb08820c1474d46398e3618e41ab8720893309a42d7820b1c2e1d8468442af8b1a0df46b482ae841f126410746698cd23652478c521166119a600186970a1a37f40d688b703de391c14b8db70f1e3aec75e85251172146c334899c91db1cbc775872a91bb1cac2b287288a9f123434386770cf605e434e854f1b5d23266608cc705d50bfe24f82fe91772e4c4f146ab9b961aac6d4488b8b36222a125c0490495025e0d68097117522de6bb80310d96002c63583090b02319a184c6e109f60c22446c58d111922b66e88460915337bc589889b84c2146c715488d8a1a34ca444c15f104521de0f98e0490970a5c257479f8092013420f461189ae1e7a262c4490c2213144f5478784d2082c2d787868f3f212c3cf486d8b5e082c3eec2691b8e33545644787986e1e1c46447a798621ac435786d712161e3a3cfc8b90f4e1e7c3ee486786f60f94316484b8d2e1e9c3cf84e10b5e09a427981a515911f763ee8c308fdf09a445447dd8d621abc0bc8bc50dae22e4766878e8fb33afc74b841c8f6711846e683530ac506160c283948c67204c75b431d8d6e17cc358863306391e9e00187a70f661ef62c586928f67000c33586970a12124c3d8c1ad143d1e9e001879f8cd61a5c018cd770062283a3cac12700d51e4609b89fe8c1303dc079811d01850c7618e8a0305da146c30447879a5e2372293cc1f0a4d05560aa85868edb012c023805f1b3105560aa8bc08ecb397c29b471984e21f72306c60d02811c364b4877f078d014638687df00a21ec2293c52719e2158a38bc2db01dd18e638d87190c721c5a3b0c24f0462178a3aecbe9197114de29c853700d51d260178d008c9f141c6b842ef85de193a3a2c841108e0f444254737891631a2327cda10c9e2cca340c48d1c621a02379c6f312b11bee37d88ec8dfb1e444b646fb91ea0f4447b46f78a561fdc3f783d10fcd1bce1e889568ddb1e1c3b283d10ed91b660d68b288dab07a4478418f87fa399a08bc18f155e045a365cd77005a283a35ac9ff0a0105ee5ee817b1a751a2e1a98ab68d13093476f827288c70d4c231465580d21e5230cc61912e225ba147c57d0af60a3a30cc97b12e625da2f7c6f30dee1bf41e886fa8ba7166441342ff85fe329a2b3c51d1341013e02789a5133210d44c8428985120f22277c50b072913ae17f86b4879b2c245c5822116cd032e1e680cb0785134e24c8d28897f052c53b8e7688ab147c2a9433d885e0cf2225c7b10f4e1e942af87b2888f160c2804395899214021bcc7df05de1fca1b5cb0d16121534582435b9552280a158c5b507d602f47134295891e148c32a83af09790a4e6ec85af1b0209bc4f1427984d2382a10bc67b02f236bc4888d508413147c29188fa822f07ac2f0411391d2095443340a39de63c12001c0031de6000c782409f884a347a00cc56b0731000e00186d6801f0d5c76b807b0aa900161e9839480071a5c00780050006165c2dd86b70d0a096412a87451cc9003e00c80a3000a000c007811307d6027c2cb85bb0d5e2f1412a8e65121222e2089c59704aa399464e83d706b609e200cc0a3001e165c00c8002813f10b428c8bcd1d8a39b200cc25904aa391c3998113022d001634b800f014600640028002804b012c02381d6800b009412c858b193e327412a83d70daa134c3c78d57000a))))) (q (q (q (ReplayFast.packedGroup 6 0x36416cc0af16cd038603e8b6681bb037459080e1054b01d4544429b9016325a13ec0c5164100861fc8b6900422d9c14d827d16c60bac315802116ce0a9413e8b62854b0a6c5b083f916d200845b3838b0572325c175863f0cba0f64236875685370a941718a8900da0a6a14ec07d16410a2e5b3827d85b602be03c8a8880430b7c5b0828b16ca09f4057838b07f22da451a8ac300420c6414e86350c1e01b454482d9018e2d8c7108b008517156c057834105be0f3c693828b07460cc4196cac305ce0aee0368a88853728d4561423592b60f6a057c54707f22da4189838b065a2c841528b610e7e349c13d837b05762dac1ae845b025a049c0958235162e2c0404383b5015e180430386370c620a6c00883da865b0fe43ac832d196d1d665b48b610e7e349c1bd8be1147203145b58b1716020ec44058cf88eaf03645904441994211023a7ca330b9918ae1da80c71601157e36e8b168ab70b945b4454785ae2d8a2a1ceab1be9102e63786d30c550e562a387650a850ace6dd8eac8507143466c81ad0b060e5200cc4ad0cae0062028cb71170a065454e403f807e1d64205847f0e9e331c3ab80050b96156c27081d909ca0b8c0b78a8700f22d6201fc47f08161d3c6638757084a172c57d855b000a13840ec8c8309ca0a0c0b782b315822b845a18051007e07c42af4759881611fc212874f1b9212146638757000a172c3ac875b000a138427282d305c605bc541807916ad1d6e23f840b0e9e331c3ab85cb0eb51d6623283af07ba196c30780011d021d643adc55b03b11d6627084e502de2bfc5a5474f890a3b7423f840b0eae00142e5846509c21d6427282eb119203942ad81d902de2d245a88b47169e0ebc3a7475986a21a5c0128c1f00d6079c75647578ab611fc2e58afb081612142708ca1063e05c426d87111d5a05140ba802b05d60d443c88edd19c631ca11ec439047a30e23a7ccf90c7e19741ee44eb868a38221c7c40308b105be0b78e9e8567221c44a88b1136e23120b7c2b3105205bc41242b38ffa20a4428420d89260acc2c582af035a336c37084eb1102204c1c78cfb1dbe08344b4820e8cd7145c24981ad0cd61ec430e80308e97140c1f9473b930207dc3f5472f8c8e1cba398c1d10d2d1cbe49f87d503e620d20dcc1ad03711bb63ac86ec8de71bcc4a9472b9e061c0a206c4fb081a21cc0ad88348e47172c0eb8aef03b11c8667d85830dc11c766748d6a8e3715e412945158a2a39aa1f9c58b055e124c70d81ad05660bfc440881303da33ec76f83f312d2356238ac25511cd0616697818512d500062ff860f076e00046fb438987122fa2090c11f0242390234ac06503fd07d634a87a50fa207d43f646958d2a3bfc49246d180d207fa35dc14b1c22074235acde7049d1aae0ef8c0e8d2b07dc422468b97f63a4460746698b5217122a4c3470a8d13f627e85488c8f191c0f88c1a8c8f1ea40fa87fa856b191c15a8d86821f043c58a810f15762b5209acbd7026906c621b81b08c8f145c24b816b09690ad62c082b5178118e61a888c88bfb10dc60b8c128b2f342c1628d5487eb10ac1fa8ec317820a8c1d144cf9346133c6f9456b89260e521a4c3491909159629089ae8abf2104050872280ab015440f455783ee07c4411454f8a9e22243d7454f82ba058c3e143038b521624368823485870c0c15082c28a6f082c28187dc8a6b0dcc2cf8d968a4f251c12a88cc8a4b22f471b88948a07082c1348cd8850f0e9c14382ea861f255418741098212314a27dc4a50d2913d648c86d689e7141c35a41cd8a32073400244d38096011c0ea44cb9c1e380a251c04b1bc1126e34584fe8933304c44c444198420c7e00d8e74801f1ae433a86b70be6003a083c2df05ca0e8a008c003020e004434b853304962ab43c7424b8a1606b4507805305fe011c40988811dbe30ac29b82fb0a05004608380030022092c0514251835a37f450782ff008e014c40988810caa33ba125c8b90b2e16ec35b85f30d2e26740d682ff05322f1c2a8826103de3364125825085331a5c28d85211cc61e3a136c859012f09643924011820e000c285869700221aec0d68097194609b413582fb0a4d004634b8441063e126412a869708820c7c14c81070932394c001858d085e126c13088b90d8610dc008449b835a0bfc7158cd904a2155c12544999c7216ec3578bc51172000c24c8099000621bc45488588933000c04c887085330c7c22086970006149441e85bb0d621ae433a8299117220f42dd86af178a095400180111cf610dc589889b0d850a6633186511cc2000c04c887110d621bc14c8726863f11040018107063e1a5a220c10700061a5c21681ad1bd637942bc868887e706b4344435988662b1218fc4291b860aba182c42906021a4c2bb85750836332450e812713fd0abe18086e10eee1604355429987ae0a566ff831f02123462083c4a5020d08360d68e630a6a1a220d8c4390ed1041e6ca810704aa041c001809984b20262083c10704ba000c0d88107000a055c43e8d370e7614cc43a41b1820e00140ab80030b9e09746188d3710ea1ac435b873b0cf617cc2928e63035a12bc4ce851b0a6a0a4414b8a030d12391c43885851b0d041e083800502ae000c3ab8d370e9e14cc34b41078b2200140ab810717a6123436b4107800a055c69b85910b9e) (q (ReplayFast.packedGroup 6 0x3ae21fac14b1c22074a1eec4dd195d0f560d4824c822304443dd4231819208c46c6413f827e232a115cbbf04562aca1a6c38312d100660af82970432188c312867f003101be1a6806f11390d360af8404852708142d086290cbe340c11484c106e202ac55341f982fa122c0af8e1d0d06186c0fc8198842b005c0038c0519cd05b62bf828f09ed044612e870480c715fc66c405b87ba0f54001805b013e3764267852c80b7018c34b83dd07aa0f3c02d84e1069a05ac0b685170dea0fd202dc5950b761ac433d8c470dae35fc0ab805a80c70f741ea842b079e04342c88c310d621abc33d86d7052638bc03181111afe0a4410a8d271a621c4c374883106fe11d2149c3dd00060f5421583cf069a104c0b5816d19362182086cccf1251016e0018c9b07aa016c002810d0526110a086c5190dae0f5445c85911dde018c4ce8291020204321eec46307ba1814231c3d31c8d110e531886c84ef095413b44139062096c66b440582b6210a1eac3d50c0a0f7612e83d984aa1d1a1eac3d51ca90ef621a877c870b338c03585e103be158a1bbc1e10d550d7e6f48a928567124c159856a86bb35fc36b410982123a3a106c74b04190d3667e8610865b0ddc21d8ea70ee61b1c33d8663080a3772195c25d0f6d09e672f8278853b0a7475943299c1a1aea15ac2ab05690b0e1bf82c2864f1ab4279408982560222086c51102190a261c28288864b10943ec432384aa224218dc48f0a690c6612a89348617099471942f98f461b5a16cc2611c650aee2d18536854b090c08e4279820a19aa0c7c80300421b2208fcddd0cf61a6c290823700fe154204fc09f07fa32f204fc11f07fa027a08fc279023e063c152811f1afa14bc2f3418f99ca110c212818f1a490a9608f8ce5088610942f1818f8afa127420d411f854a110c08f8e4109cd047e6be8425023e07b42ed818e823f047c1358d250afa35f415d42a58886109415283fd0e390a966be8443054a34942f2857d023e09ac15dc06b07fa2bd2152c4e10b1610941a684f9084a33d42218e1f0a72000c097429d82023bea14dcb311a72377207dc52301f63a2c333428b841630da13ec46318ca158a11acb4516a1071e2c5849082c7203c3da87a102c61f320dec1bd0ffe214c0ad88c6834705bc51341539376270452a89d482031a5c288842902a6068c080850f0b9a1be400681c703a606943698eab0ac5071e0d185110852173428786f9055e04040a98483046a06940e38542846b00342bc86f90a22093435f856306be099400187988347054c2888429082e0be42e685791ba2068c12741a79ba2068e637825282a710a43cf82af093a10a42888afc827f218c0be87c2820b124c370816b02da0414183801c8263123418d411d82fa000208cc90511fa147448040218042200a073ca97032a2e0206ece3d152d02be7848916812b14740fb884881130ef404a407383ee1bfa037c7bb02ba205a02dc42d00090086290851f100100060108a89000201e4037402185b6000601080dd164201cc05780dd1642008402d8b6516c609fc0008ae3019a2a240688b6900da2b0c7408a5f1d9e18fc31b8b610cba238c1c9831301120f6a057c0dd1642008408e813916c602bc5b483af16d60374590802108f601ca057c0dd16420344010cb6301ba2c845808021015e0ed40738b68815f2c0402d8b6516c602bc74040e186a617746d340af800202bc571402196022d8c02d8b6500022b8c01080af1d0100865448b0116c60ed45b482e50041037606e8131000203dc17380e081bb0b94070408f9cfe116202dc08f1642016c07040af97de36d202dc2e500b5023e02d82e516ce016c03c808e810b37dc1db86070c86325a02dc05b01ba2b0c042802700ae0c8c145405b81ba2b0c042802700b62dac5b4800115c62d8c1d7805706260c9c5b08c971daa238a042c05b16d603745618b69151202bc03b8b6716ba0c8c16b874916c60ebc0008ae31d9e00145b08393046a33e202dc05b01ba2b0c19583290e9d016e06e8ac300b60004571815316c2008c08c8b17010a037456181b304fa002c013802f11a22a2459e84e900ea2c844f481a716b604fc0d1861f0bd201e413d854716cd09f606e80571585054e06e8ac31466054c1928d1b1d2d046608c8b6701ba2b0c0578cc1065219b428c874e823303745618a3306820c8c08c841300ae016c0058d1b0615046606e8e791585037615d82e70539023e0738a88811304640024073819a0b62000c00116c609f4037c2d716cd008603c8b6680030d7406e8b6900421194037838b08560e8c047807316020ed43a0865b0c1e17fc0008e811d3a2dac2af8b6480e7031459080c7054901be0398ac300de0224580406f80de01cc56186bd0a32008421680dd16d20d745b082b9076a0d9c19a82eb05362c5c06c808b0dba32ea039c06f004201cc1b38b6680df28d4561806f160203745b4835d16c2008423283b5192e18fc5f6865d1d3a0f7458b80050116380a14ec07316cd09f603c8a8901b20a72037c06f04f90bc631785248043008418c82f1064628d2178c32d0631022604480b480430bc40638a89004201b45614021805a008463082f196ca0c6458082e505ae0b9c5b48b6315120ed40368e81158618fc51a8bed06263a7403a82f1162e2c842018a3886bb0b7c18cc0e11642) (ReplayFast.packedGroup 6 0x231434d869d0ca2185c33b8bf703322ccc14881571bf507e602b857b0afe07e436b82a599b2176c66d41f98b461f142d585270b5e219404a887a80af0b140fc85a30b5e015a13bc2050cfa1a9c34886871b422ccc1bc40578e2a015c3ed41f983f2168c13b84e112f109de0fc85a30b56149c09785af0b5a163c13b8903131e08141b982a5136a123c2b886571cb60e5a152c5a30b5e240c6af85ab0a4e12fc152427789c207e202bc54b00ad07e60fc85a30ef507e613b81f90b4616ac29385ad08e22b641b98e4c84ef168c2d7871483f3168c3ed412f8b5e16ac2d685a305e211844af82770a4e1bec09786fd03f21bda097c5a30b5a16bc13b86fb0b56149c09783f502d6062c15286f687eb04bc28b85a30b5a16bc13b86fb0b56149c37b824307ea0472097c5a3025e09de2d685a304ee0bc2230c5ad0b5e118400884e10fc5118624884610b5a168c24644918b5a168c12a82f0891b391c1e8892688c3168c23084e11335118605785a30b5a260c1b985af11ee16ac29382f108e21fda187c30f0de50ef625d8b98839b3b4c6048498804b362465081cd004906c61de878903621dba02ec05d00c21182138c5af04e10fb620587b685ef21940be87c4853b040414e849d15ba0bdc6e88d9107d90be63578bc50d6205e43c782f91171099e5ea8ea9107604e413386b483cf079c4a084fc830718340c144579246095444f444388ae3594757431b908e0c6c42b440b9dee21621f0c85b02fa227a0c3c26f0b5e01ac6e0818684e309c476888aa8733110c2dd8595073216fc02d840b07c1110e1f085bf0732016c2dd859504b60954281882e8817140c41843e18b7630c42ca810d07330e640538696873316fc1cc83e1187a39421f0c25d04aa37c21ccc3e1098a0e621f0c7ef073330c445c41778b1a2fa40bb8c0d074d07960f28a5a844f11342054019852e057c00c856d0ade12b4113839887bf250c489891c8797195437343318d021b5a190c4cb03b10c3625286f88593048422785c3090906fe7398750837704ec4fc41b7836e06ec0df8a3c836f288c0db8a2483cb04ec4fa404b83ca012c6558e6e80af16ac2d185270b5e15ec121811d065238340c5800900ae145427342c58b4604ba161c25d0dd90ace28e88d28557076c126428f8a2a1842128c3450f29092e1258250851b09e44594245835a08341594233927208cc5de423b84aa21fa119c0f905da1c82118c1b30d2d017e025804d00be01842a241c7885633d40e34215813605d20e3c0a7019506ae5cf81d282db316c0ec40cb8f3202de0088c46814b098c384403187c232640188e1712fe3bac2e580b70356029426980cb1e1e219a065c5cb058a124418f81d906622322052c37b18ce326402b80311c2e172c053823b02da032c16482c507c225fc77580b70356029400181c70b4e13946b782310dea00720e3c2430a4e0c5c3ef811d11d505b616b80cb82da32641f0803112fe3bac05b81ab014a0dec1ef8c67038e1dfc2b0836f00c20d14065828f0039071e1bd8c99006205b41f08eeb07be0f141e483450b5a294c22f416d86f632641f0803112fe3bac05b81ab05d6031c0b683c8835724ac1e5830d05d6031c70a40b786f600c4775897f18ce326404d80b709c205d4365409b8036026a05bc0b700623bac1f08c9906f606ac04d862c835700c44bf837b07c23bac16281ab018e0f242bf86d8835700c41ef83e119320b144bf8d5d05860dbc17540b780920134390409b8a1a128405b4031813614342c685cd1932026c15082ab06f6319c21380310a1a05d40a480b78356125204dc1c705420dec6338f07038e0a841bd809b103a25f204dc23305420aac04d8ee10df21db204dc23305420aac1bd83e1014e16342e583a1004a123405b8d85042a026c2d38ea901e1026e012837b18ce32646ad81a50136015c0ec8c1f03fd08ce0e382a105560dec6338e3b1101071e1698c9907c2071c19085ad05420aac1bd8c67079202dc3bf801d00261be4258401d8c6600720e3c2a107c20b4c77681c704663264053828d00960912146c3e11dda0a8464c80a71aaa06a4122cd4f1af108ce1bd8c67193233442e580251ab6092412281a9151a00720e3c3e105a63bb415082ab06f6319c2c681c70b6228b45f28be9016e08cc5f5845f092e360a0e3c3e105a63bb4053828d0886360c6a181c688870aac1bd8c670886125e7878174888702941d082a105560dec2c68d7b1842169c6f584e6851b0f8416982a105560dec1468e15078615fc22184f71c6a139a221c0b705420dec6338d4305133754221801c838f195422f40a79a1602f405381c7041603042da837b0b1a28b4162875c814f342c1698c9907ca02f410585b506f6163468483a3014e172c0128d5b051205446aa448d99a225fc2e582ad004a00720e3c1c7041636cc24b837b0b6a33ac15583e11b0e12343aa80c9129201742cb41c7841636cc24b837b038d12c60ba876c893f03146c240c18416030224ac5011bda1412060c4951b66124c250850d0b6a0dec2c6897f01820ab40ba80251b3912566d9849f094237546aa40c1818216d41f782d31889071e0e38c2c892312544d9448d89ae1fba241c3ef1bc511d601b802b05d5118e54f8b73032a2e1a221c147028a22bc5fa43bd875a1e2421c83bc882712c4741440585ae))) (q (ReplayFast.packedGroup 6 0x171c2b1851b0b9216242c684db055600fc3f385270b3e122c32987df0462193c40382170d0e12f41db8a7100fe293a118c58909b600342c585c70ac61724406823114e628bc170816f1922079c0e942318b1210ec08087f2807f00342e385630a36136c155858d001e26342dc86b70d0a00fc3f287e9091617e41db84bc807f003426d85c70ac6001401f800d0b1a003c4c685b90d6219442e385630a3617242c4823108962fdc0e9829103ce324201fc3fd007d0aae2c5870a854b013c26d8111001a171c1168d2f03a60a94153ca1113810a962c5806e82a70f3c2b9857702a602ac1e3858d0b9211fc2c482c305e1054e00681530b920f3c23f804f001a171c2b1858b141229c415289fb02760eb41d78a6709b60d441678a55063e28aa152c0c914b10a7e2338c9c851f1724638428d87a604ea116c22d051a27040ca8a20851b065c66e422d801a271c51281931461013e116804f04d300340a9c07f02a508b6027800d1422274a0dbc00d0b16171c0a1828c836b15344ce4181801a28420a9ca4b00f2271a056c00d036e277c4ed81b513b9013e1728153015a0d142b985790aee15d41a0896706c20d0c1e185c7068e13fc2ef8077009d02b613480ad02a60604655800d00ea01dc5094181801a171c0e9869682a716242c58153096e139a0a9c2d7139e0b7c4e682691382275400689c7015a162c2ba85730b12054c4e18b3503da06040c885ec8303318c67c89d113ae04b461f4153815a16244e4822d048502b61728269001a02b45128077138102b616b8a17001a15cc2bb828f053e271c4e589cf05be273405681911386131c4ec815313ae0f0c2e881fd08ca10f2056c29f05be273450b82d7139e003414784b704d20d542c585750ae616346af82a509a2270c13b81810c26190c67c8c63057e275c4e883b5076617ac02689bd06ce11ec09589bf0a76300c05683de854b273c4e585730aee131c2f089d902a6275c1e185d1075e1fc20a9c00d138e09a42bb807b137e11ec0fe849f02a50a7e16b800d053e01dc523429f851e003403b8a4100ea284c06d89f314aa04ec23d83af149d0a3e006828b13a9016e09d89f2809f00342c48a4d149e016c027426f84de294213bc9cd139e270415e89c284df00345228a47144a0af4518426984de0b5c13b8268851b1a940b842778b16383c2c68e0304ee003403b89f284ef0b94006827700ee291213bc00d04ee0a2e03b8a4c84ef0e4c3c6426984d216344e789cd05ca275413b89bd019226ec1c98e4684ef162c707858d076a04ec70189ba84df00dc006858b0b1a171c0b8831f19860adc197816c84d3003452080771391097e03b8a40848b1f8c37e400d801a15e40ef82aa81b3033416d82e901b2281452b8a5b076a07920fec58b0b12163417886f70bd6057c3f18988801b07f400681fe846b15e46e88a5c83f315dc24141a38b1616240b881a2839b0734291851d1361078e4d38567135107362b289ac8383270c4e784bb13b104c60fb845480bf017c1224057846a2d4a007c057001e1294098400f801e311a065c2590655003e34b800f00ae138400181c10a6d015e2db80cb025e015a082c1330e01015e34b8493051e142472f858b00ae0fcc082839a8383135c0e040cb825e032a0e0c1c10263000c1cc86b102f21b5c0988c46838302dc097c5030d2d04261088abe80af1a5c02b85030212015c04f800f04d232a42f08ea3098e0a2a084c4e10df2015c137800f0db6376403540a184d20a2a02bc0b7000614cc25f8057000614cc25f85b70486000404c83ec80af09542db82431d0a09743c7811d0e05003e00782a50d2d008e1fe82ea801f168c2d780030196042401186df001d008e36b85a3001e027c2d687070b56149c2d7858f00462194458888705de1f12011c48f013e09dc38a400f9c8e16bc02b8011025e163c01181c10b7a1ae433a80a1001e39444428d8f1dad003e02b85af0022028445a80570b5e004405081c10b1e04bc2de8023001e095448640a18b1e04bc02b81c10b7a008c0508e51001e3652050c02300ae163c09781c10b7a1ac432885af000616b42bf81cd072e028412a825b0e86003c1468832839b18440ab837318120e447608255063a241a0e0c5af00ae00442d681c1039a0dcc0f184e11309078e2d683731c5d07060e0899c839b04bc02b85af002209542d785ad0fea19441cb80a10e9a13843a940238b5e015c0088c4700460426270899c804716bc02b8011188e163c09780570b7a1ac432885af000607e4011829118a206fa011c1e30b5e015c001850b03f20c4c2748011025e16b42c7857b096a16e40ab86b10ca2198c08481cd1da62fdc01181bf053e2ef20e6c3d90e59042635c86750d62198c32880031cbe152c12e81cd037e042412f820d102d078e02b85af1ca20a9c12e85a300ae16bc00185ab097e090c0f18000854f004445a42a58af615fc15241f98af615f450e85d919e5015e09785a300ae22540fc899d058a0a9c28985a30b5e16ac29382f70b5a228c2458653110e0da477c824300010a9e27088c483f3168c2d785ab0a4e015c17b87c5112a16b445188651ca204bc2bd81f9104a07cc1bc8887054e199434e85510a360acc2858a1d09fe229c45842a78f8a07cc29386490c2e19dc7098199166623140ab82a70dad0de60f989f110ee) (q (ReplayFast.packedGroup 6 0x1634007851b002617242b98577132e0b9c16d84870792040a01ec03d003100fe06f89fc8047004c1738019002603ac00c804f0046003401f804d00b2293403f8a6e80b316341c98bb7015d0136027858d002615cc2c4857713fa2edc72880d31b1a0b0a01fc58d007e2edc057804d051a27da027c0df002501361718012807f004c1718a64807b03ac00940238032004c2e480eb0901006600982e714b2036403e8a14802b0b9c009c00d0b92171c0278019018a136c0098023007a0db41f38d450ac60bac07080150f2100f600c8023025a00f4027800d0b8e00fc2b1834518de1c6a01fc019004604b401e804f09b617242bc857706a617740708e0719160c1c74a80d0804715e401e824e802715e401e824f0032013c009836d0de20da41a2803d001a17242c585750b1216342e38577025a1b9c7438c6f08b60c9c00784210822006c12186a50345004e01f85c90aee00f401184210032013c00685c70ac60d4c00985790b12352c22d808f04e23ba4121817e807f17242bb803d0046108400c804f001a171c2b18353018a15cc5ef8c8d08f214c417580151175008e006804f0046171c2b18019009a0d4c01f84530a6201aa011c04d009e00342e3856300321afc01e804f001a171c2b180c50026136c0f3803f05da146c00c858b0aee01640118e9500b611e4175829101da0aa40ea8aa3045a02b43d48da50f59016e02785c91a95016600c804f001a171c00984330ae615e42c487b3025608fc12182348047006401f8445009e00342e38563018a013401e857713fe0c94011403f8032013c00685c70ac60d4c2e4803f08b232346a5403f8032013c00685c70ac600f42bc85dd049d00f600c804f001a15cc2e38049024e00f41a58417007e279c13e836d070900fe00c803d018a15cc2bb83ef01220f2201ec00d00b228440278071007a004c1168059018a00342ac807704dd00f6027803d00b20064093800d0b1615cc62b8aa30066016c1a2836d0ab20b9463c85e11b9a0eb403b803e80b70064027800d00b501c6006804f05be0064093803d00b7171c369856280b300f400c81270092013c2ba85c700b227fc27f40598026067c02784db003200342e4858b0b1a171c02c829105be158c28d835318e6003c02d822d063e315c19d871080b7162c2c488070f161ff202cc04f0b12031400984db13a200642e4858d0b8e273402c822d04ee27641a9855918e60cd44e9800f062a1f7a02cc00d138e315c03889b8807b0064027857509b615e42e38505007a0384126403f801a016c526403d8032049c024804f001a16242e3856304a200f45698ee90486097a01ec04f001a171c2b1836d00320d1417280c50ae615dc6e6845f075a0f24201803d007e016403b8a3c80b3013c00685c70ac60b7c009805914c229245368a37032a3a8201fc0c514d200fc0dd4059801a09fc740863d0c8a317c03b8a50807b004c06289cf13a227144ec81c109da0bd2009c58d009e02e41b68369001a162c2ba85730b12171c086803d001e004c26d8117177e149c004814319ee074c02c80ad1056210441f8851104a1d1410282970635004e01e810d009e02e406285730aee110c26d811700261b54678403d809e02e41b68019068a03142e485730af215dc0a983ef079204ac01e8ab11029054e027836d00320d142bc88ac821b013c05c836d003200342ba85730b8e043426d82e51a5e14040db81d303021bc40c38065025a17840a94187830e37320c0c0c503f1054e02780b906d20db400c8345018a17242b98577031236e400d812b08220f24047410d8172156402740b9803210cc027800d0b8e158c26d8c7d0a3634bc0e982a70b1616242c6816f001e02e2062c0c505ae09a44e940d19c96094a062c2d7030102e64cb81bc807f032452b4019807e0b9401f804f06d20db400c800d0b1615cc2c4858d0aee03141e180b90bc60344122830f021a136c16f86f703fa054c03b8a451486291c5288297075e17444b14153801a293c5178195147634bc0db410d809e156401f40d1801a293403b8018817315dc2b980c5078600fc027836306da02e400c800d051616342c485ef04ca090a062c2d7007d02e601f804f14ba02e450a836d05ca296c23482d714b629742b9857714ae0f0c1d78ec0817300fc05c80d114b6297406281e5075e225a05cc019007e013c05c83cf01e60da451a8a1a817300fc1728a5a803300fc2b9857713ae02e44de810d13aa0f1c1d8813b1376013c2c585890b1a0db41b4824505e20c3c4e480db137e11a40578983003214aa086c9d7017226f401f82d505ba273c4e683b7192e18fc5f68db51dce26ea05cc9c913ae00fc2e4858d01ae033c06489d5137e12044dd8469027602bc1d78393139e0b444e6403f801a284401f8153137a02e44ea403f815615cc2bb8d8d02a6013c00685c70ac6162c01f817118fa085c08685891c9a228a086c0ab0a36162c2b985790b1a003c086898b186a098466c823f00050436055851b0b1a003c1188c35021908c62b9857904c208fc0084217801a013c2e385630b1600fc18f8231042e275c03b8a4e842f0edc10b423186a21aa210bc26914cd00fe0a9804f001a171c2b1851b0b1616242c682a5007e08b42638d2f06ca074c10b816f001e06f42fc83b7148e065c4e74217945e0edc514403f801a) (ReplayFast.packedGroup 6 0x1bac011889d007a0abc0df403d88760b643614023800e231c37580c1060a223c01e8023037d045e00380e10136231c05088c100261a5c00182d91801026e270809b01c3004c09780028027001c00980030926038434b850d014209e437081bf05da138402f80a101c2001470680030d2e143400685b7001e00c412188190002394450c83e08027004c42e40e18d2e000c00380e1022e1bac15741178f7a000a070c0030d2e06fc0708e5f01e3138410640e1800e1ccc041800f111e0064463802380463942065c0cb10aa07dc41b40cb83e207cc4a240a1800e135c62340038006138402940038006014c04dc99d09ae22e4325878e8007014c001800f0d2e135c04d80830009026e0b5820b0f2e1acc0504053800e311a011c3d7184a1ae433a86b10cc6194414a4011955606fa006c0cb0e55001e0088007000a0e64358867b001a001c34b84a502ae0c7c25484af09120a44070802302ea1a3c18440239dd6026a00ac23b120d003600883990d6219ec0068157000e391c4258d94801b0014003c00700220e64358800d013a0c8c500400d81e2008c34b800d00a6004428c84a5035a00540ba809e81e3008c34b800d0022129407881018a3206b400a86a481e3011c28c81c506160bec652402380460044070c3990d6219ec1ae400d801a03840788083001e1a5c28c88b91dde1b5a070c0e10d2e0044041800f094a082c0d68a0f0e3e3b7c3c140f1800e00441cc86b10cf6357c0af8d7f0f25003600683690106003c003801107321ac433184a5085a10a40df80231c320a4419b82ed1c8e097465881b108660fbc05e81210e2e1d9a011c323000d003600883990d62001c1b48c7f05220c8c70c400780221a5c252800d0046001a012cca10ed9008e00680f1060a00440128697001a008c060800f1ca2045c45c4023802200340128697004606fc72883990d62198c080811785b2045a080c2331149009601e800d00221a5c2528007804a001a006c6d70d2e1464006899d1dde3984011c083001d00360068785001d003609b801107321ac433d86d70d2e36bc14881011ca20e6428c81bf0416003445c82f91c86338421b85b31c8e0984203842f067a008c1b88c9100a60ea209bc0190d2d03c61868696800f26741cc86b70be61ac433d8697035a082c38f86e304a60abc28182ff037225a400380f109de12242548157192607bc2a882991171045e1cc86af178a2f1c6148ce10a36045a093c41b037d02de2658004814f02dc05e80a702420fac09b82b1037e16d41cc85b70d2e22e40e3820b1c8e1934219870d1d1a0e6434b802519f6093c13282cd05f1048605b820b04ce029e05b85b5001e0f94053837b02ee3264002411786b206fa084c70f0e79040e048817480e301c40df40a18b5e028204fc71f1ac500de34b811707fe2f6401b809f008e04ec056409f813e301c60781170206328401b826b0a79040e01b809f180e11dc67a409f806e049c23b8cf5022e383c18f809f0b46042401981030b0a0a22084c11707fe049c224844f1c1e0ce4090810901dd049e09083ff006e15641a38109022e2f642d185e31c3e120465a85cb02da1bd42718cc5195a049a090c3ff006e15641a38117024211ec23e8e1f1b5a328426a8394806f045c2718ca1006e0ffc08b84e3063e05446038351090a168c2f385e282a311241ee403787fe04241758117006e12cc08b809f02ea051c707831f0511042608b83ff17b2027c2d180e500560b9c2438485085611240848dd6822f045c1bb8dda822f168c251811703a210241f4815107fe0cca0a8c09f089e089a08bc3ff17b2045c2e581d3085a128c09d82c902a2113431c8c0682a301ac6378bb2827710b466085a308fa28d423b85e3180e0d1c36081278e32103a08bc3ff0946027c2d18dad089e1134654806a801b003414e410d801a06aa084c00d0711040e006844081e3003410740ed801a0552075c00d19110386006869281b300345ed40d5801a323a068c00d1b8900e60068038811b003404640c5801a2baa05cc00d1bd502be0068150815b00340e74091801a2fa2042c00d0b0d020e772869680e30034608405b813a1de202cc00d0b99013e21481be809b14842a9403f87a2222a01ec00d193d008e1058238803300345e740158942005c0d78211021218744574013843602da006c03f007a0f3c0118013001a17242c585750ae616242e385770032039406f80150ac6121c16d84e7079213440fe846b01a900fe00980d3003100f60118013001a171c1608023007a29d40068a4d00260b9c0da8a6e8047004c00c80d301d6037c02682db05c6281c011803f1416299453980830109008e00c801301d6037c069804d05b6281c17385770ae6363407285c90902008c2c48bb7141a260a026c013003201342c580df01a63284072846b0ae615e435f823f009d013600c801301d6004c16d804d00b204ec011809d0032004c00685c90b1616242e380e501a603540b785eb03b2121c1b38cc080b3006400982e701ca29aa026c019009a00fe00980eb007d013600c80130ae615dc1e782e705b6039406980df051e0f240fe89ec8047006400980e51d8a008c026809d009e006400980d306a615cc2bc86bf047e07ac6e8806a809f004c00c80d301d61624078404d8032004c069803d0032013c4fe80230866)))) (q (q (ReplayFast.packedGroup 6 0x3c0fb80488103000c0228ba709c601cc5a6840117b200bc0de800b09ba00e446788d910fa14740fb86d700932dec28684c300020d7c25d82db17310116001802f001610045ec803900e62d3474c80b116f6057c6b0402f8006002c2008bd909ba00e40398b4d013e057c022802f174e14fc74c850d16f606440508000808b000c271803900e62d34100840d0aae2dea017c003007213740398b4d0016027c0af891909ea146c0b0815902ba00bc024850d1ce2044400081cd06be2dd4280804505c60b6c0a08c95172a2e6430f808104f617a2088c00309ba01cc0ee409f8006002c2008bd909c6137401c8073169a02c45d3800f0222230c4278dfd0006138c01c811100e62d34461884f0a1a13744d484c3000204740e6809f11f104460018ba709c6137401c8073169a1484460893b02b607dc4268b7b0da2283c66d8e2b0b0633ba058c003001610045ec84e309ba00e40398b4d0a7e3a645bd81910e5e000428680a198da3a440a781848017000c2008669000635bc001840117b21f1c01c8d5f1746138c26e802f1a9a2c2405080b11c0215f408883b1076a2e945cc8caf05a60b6c0058d311c7e03ca088c1b91d26115c13188268163000c2008ba3005e353458480b11732040e1da81108163000c200802f1a9a13742718ba30072357c5ec87c7161202842e2857d0dfe0b4c0c481b104c6174c4f240a18f9a1f2c3e783b1076a2af2039c00309ca030c0018bf900e635bc00140738006138c18f8e0f005e01cc0918d4d067216a420080a1174a32bc1c784750242040a050c00308022e8c271831f01420ebc5cc82db059e2a4c368807716f50286001802f00e63534271815708ae02845bd898500063a4c2d481f70f8e1c2c105817a8143000c271831f1d322cdc3688ba700020b3c1de40738006138c0398e0d00022c2418f8171005e10045d189ef02ea05140a480b1174a32bc6208b99076a028429f850d093502c65ba8001161206cc1d880a10a7e13a428681410992187c0f68603079a02c2050c457174e32cc0a1817d0141050e08c820911e501ce00185a9080227bc0818175028631d2017c00309ca138c0178b4d033e08042068b7b0c8e01cc2a7419f800600bc2008bd909ba13940cf8b751a5e00040e681cf174e06b429f41cf80062dd42008bd90f8e139426e81ad004107365a6819115de2dea0cfc003033e100445f85c4805f000c2718ca1063e383c0b8801d008a00bc549806d1595071e00d81c590260f52078c003102617d43444007800603c400383a3054200c426e83dd1cb205b20ddc0c30f1e000c01c81bb006e39441f1825910f2216400186e50f6e0fec048808309c621a4439848b06b6146c28e86d7015239c42ae40a981520e1a0ddc1bb1171070642e8863046e217a0ddc259007206ec0dfc0c310e906ee0018879010621a4271887300623a4c1fb8091065a001c1d18291023d06e62cc859b08ad06de0498252836b10ec21b876a8363391c74983d10fa506be5868bad07622eaa0d5c43507a218645d641a391d207dc48241878ba22dfa09aca7b1522037407bc3b508ad03161e283c91ba20d3446d40c389ba000a048c69700060f8c27284dd085610bc2e586f501ee1704048858507020e741cf80c31982011439181511781030e01880c501de030c0338931050d0316754836f018a0baa07bc00307c61394271842b085e00c42e585c50afa06241d082e30c1203dc70781348123061c0d181ab000605d42e08090835706240fd87228347172c0c381890dea0a8c409818900061704209418f89c6000a0c4c003074603c40c3818909c605bc0ba41898e7e0e9c51a800309ca0e8c2e5873f030e356c5778408830f000c018800b1572172c26e82ad074e00a4019802d0812075c27281db18ba1b4416782ea8303161463b417f80ca27a2054c3f906fe2f046aa80a882db001c0b6415182de001c048406580ca309a09bc1370a1605440a58581093505e60968154802310cc21b801082ef115c21d899e80a71a6c34c8179178a014a0b7c01704222fd40a28edf0f0100c60188696814b394439380a50e4901860338061069105b6078812682d7001c07883a482a3013c09b815082ab100c22f4153883a06fa0a8c41f037d052e21081be8277108c0df4137860206fa097c2fd037d048620a81be822f10fc0df40f1884e06fa075c425037d03861c181be809b1664026405f8a12017a060c2d30809026612a8098817b00e415d40b78b620b2a053c04904a1028625b818e8043173c010409b86ae3942029c4f11a9234b201ece930fe2098c3e5403989ca000a011c451037d000e00187988027000c1ed400f839a078a003c37d037d00160a5818b17f6224a001c05309c2000c34b850d0142014c72f8005056a003a002c00700a6001400186970142004c01880230d62198c13c81bf04aa097472982330e8d008e1cc85930b75004e02980030d2e1434050800f801e017a003c00300a6397c0788696800b1a5c00180070026038404d87330dd6045c4ce8023000a383c18f803d113a03042da80b7017a0e0c01c80a6817b000c34b801301c2026c0038733022e2674011803d113a030405b8005042a00ac053c0bd014e37e201ec00701361a5c08b899d0006004c07088c7007a06fc1cc86b90cea03ac0038e511b1e341a011c007118e) (q (ReplayFast.packedGroup 6 0x4fc06d803b1d621554148869b05d619ec6bf84a90dae1224286808d00da0184019831f01aa00740b98813059e3b7c1a6406d832601d458f403b80762172029c20102e22d02026c003003e064c2728077133a010e00184dd09c6155434d862114021de410c825504ae15b410185691276237c05e8943009a014c1308e331279007e00184dd09c6139403b8d5f003e010c6d58a011cb9010e3e087bf176a34fa00fc01f0c1617ec021401f827a007c036816704b605a2036c13d003e0c8c0b281b30dfd014620080028047000c2d1802301c23632022c0030482002a01ac03500a22ba201ac003006a01cc0e184e309ca0c7c0228a7903fe00ac0ef8880808b00d403981cb00d900d600184e515be0144574808100f6000c574803509c601140af887d04b20422022c00309ca137474c8af7006a01cc27189ab001e14342618ae5032612ec53c82db15e500d600184e50da21a5403981b309ba138c02285cf006a3a640af8af7001e13a428684c315ca064c53c82db03fe2bcc40281df09762b9c578893b04c6060a040c00300a22ba427284dd09c6357c04487c71d32020457b85210ff1022600184e515d201ee1bb81fe80db01b40d0405180a2002c072807b15b5021e1208002810b09041154081808a00d41918ade80e7000c27184e504022ba40b88adf0dfe1cbc0af85570819012612a8eda808b000c04183f701220e942be85810b0a0eac15684dd008a0684005824100922ba4171805180ee29e2024c0471ada38443a480ec808b000c1fb809107560b8c0368a78807f0fec00140358006002c120803f008a19c433986770be60124131803500061394061886310be1484611404980062164272887909c600d4061887311e221d2022c00300e6169c022802d009200fc723805108de10cc21b80e107e20f1a039c003008a00b4024803f1c8e01445f8807310b23a4c21c823d06e611bc338865907720eec10e867d0972137443a4073810200fa028c003006a138c27280c300a20e4c1c68ad1010201cc43a408184c6025a039c59910b221e42058873043a148439b40518382098c43c8875046e21ca01fc03f008a01440168af10092119403983cf1c8e0e4c5d782e305a603bc73e8e14807f000c0228051005a2bc403984e509c61374723803f0726227422b8237114101ce001800b0b862ec2024c051005a01140058e4501a601cc02482590006139443c84dd1d4e21d2024c0030016035c23280cf01561c9c05287250e0202242ce82630be21b34578803f1532080c1c9872d049a01245d785a7015e354a039c43308ca002c06780d7014a1c2403980a10ba2020462c8bba8103316459d40738ba201cc53b8b3a80e7000c21c8437086618145dd85a701c203a41e14051800601142e7800b04c201cc11781290a82353c0f480cf010e353406b824701a6169c1a680850912022c04f80a10e020144234808081430284234813300a21eda050cb2700ee29fa04fcb3908c6027a045c0030016034c06b8d4d08660f04175829109c6139426e81c118321b1c33d84a7188d021e00585cf045e033c2a081ed03d219540948c6f1a9e02ac1308087036e022c21988db040617c406988590f6a0304392408b800603840a9813b0b960a141298447077d021e23285cf086e055459c807b170d01ce0398261005a0114722803f00061194294860507e203bc00185cf0016090412385a705b60312039c261005a0114722803f000611942e7800b048214a432a826100e60964392872d07e2021c07e80b30be22c4410181a6810f000c2d382610016312c07080d1016901ce00185cf0016090413086e50f6e2164749872707e2043c077802709ca21e44418875017602dc687402d8162022c039802d0016036c06f80e30192098404e80451c8a34d406c812d014211a405980871629036600185cf0016090413082731a9e07a405a872d1d261eec060c133010102d600180e109ca28b405a87010e6a1c9c34f8738816b000c00582410182021c58a80b51631030657c8b03016b04cc1f640b18006022c01685cf0016090432a80db01c60324130809d008a119421b8e451a6a05e4050c00316222ce458e80fd0266042c7498acf0b4e2f8c04680b48117000c016800b0482173c0928d4f0492022c70180b50e6101ce001802d0b9e002c12080df01c60324130809d008a222c0398b0f153a021c58d81251a9e01dc5c240879d3a021c07f40738bfa391a01ac2130f6d00b6001800b048201cc06d80c909ba00b457c800b006a08ac5914035844209b2016c0030016090403984dd019200b400280b1160500b60018045001609040398e4701be038c23284dd09ca138c6c78dbd1db200240198035005a062c17580a1052e265406082c701b2172c188824b0d2d036606c8696816309d41f640a196de08840e040738006002c06d80df04822cb4050800300e6138c0198171063e05d465081c48143011404fc1050f6d02065918a7f032a2c9a039ca990093000c5aa819703262e0c5b684dd1c210116001800b1ca209040248045000609b42ce825901321c0436b8131133a136407d878e809309b413180458006391426e83ed10ea138c272887310f234ec11b84fb052e00646ca402f81d611fa005c00309c6137401c8073169a10045ec800b005e06f40228ba70102057c4d589b11286) (ReplayFast.packedGroup 6 0x2e00180390066026c0dd872880030144000400586ae21e2000c001031e05c400582e7010a004c01d86ff000a2a02009c00b0002359a005c03b0002011401c800b031e00540108013003100860008171040201b403781f5167d005600086fe802710cc21d802e8017002c042818f002a000401c80130dfe000400cc82d000205c412b80010402011462780cb167e057402a401580720004100806d006a00541678c330dfe0b6c540401586a20d3c03d8655031e01b40118001008a05c402b8163081a10c41318467171d004e000817100da008c100846708622d2401f8b3e80030214009806d00023534013824e802701b40008d4d002a01ec32a80930096094a000c015007200ec009807b00321954350801f0002003200fc6951a9d0006000806d1a1a007c1678053026a115c0ca84188033006401c807b007614fc0318040803f2a040c7831e80330064036803b003e0b3c04b80151b7a03ca00fc019002a019c016834f068600e4368879d165e11fc0c785cb01e628d41904019802a00e40098001007601b4022801f1c5600a400c8965004204d200cc02b00ce00a400a834505d6063c00c802d80da04e43624019803201042bf824d049e00f402c8091005900f60e488088057207400a80410afe093412781a5005601aa016cc8305e500ae08d80f48043011401080e7032a061a014c0390d2a1b44014402180da011403d8021035e00f2014c805049a009e2bf8040803f01b45838b91171203dc5c640158082005401c807b0d2a353c36888051c45005600a801905ce33044044015804e3304022803b0026000401c807b004e017403682db00920bb4015802305ce002c171801f081200540638d4d019a052c08a838f19a606d4016401580da01241768317008600e401d807b002a133429f401580da008c1b583b50029009e17182e7003e009c2048046804f1464014806d00460b9c00582e305b600e400f8013000200ec03d802700ca37f403480711caa01b403d846703562e7422b4069871e0f2c027833513ce04bc4104065807200ec03d824b0a7d00ae2be804080530b8c01c801f0eda004c04883a3075600a46e7401f8056063c0ba814505c60b9c16d801f00ca172c2168eac80cb0b9c0568808803f01042be818f02ea05140a4831f0072009403d801f00d203c200fc18f02ea0514032801f0b963ab2032c0410afa063c0ba8145028e0c7c036807b015a011c02482ed011e0c5c093804700da0114129888101f209842eb8014808f146419f401380760194042804703162fec0094065810a00ec194405d9abe04fc12a88e502fa2512022c03b00f6247c03d87c700ba01140f480850316053461d4045808a01ec3e3805d800205f4042811280a7000407380dd0976374a024c0390092014c71687e1126230fc5d0405380f600e4024805300fe002a029cb7916fe38b40bf800b00fa2c92024c0430072008c1d7804916f2014c005834106dd014e14f8e928093030c0218023075e115c74980390092002c233873a8093030c01c807b0fc21524022800109760b9c03b8a96808b02140c6404396ee010c00582e700ee2a42021c07f16ed00fe1d781f48047008c01dc0450081008e01c807b00762ea403281ff00462eac01f863b133900fe03d806503fe01741c78dcd1c5a13ac0538bf30256013c09b8d750102063458588e1023100ee01d845700f600fc18c8e50807f10e448f403b807600fc000807b1d322df4020805300861f1c0be81a2808700ec03d80431d26026429f40438872395201fc08514ed00ee01d8d13008215fc0298ab480770b5c16d800b00f22a5201ac18b031a006c763403383761ce2016c46d1655008e0328d22803f05bc02740138012071a007c013001e007c3e38035009200b200fc01f0066004c0078035001600ec0c780c3007e095472387d50fae021c06480890f9229f40118a8b043e088c1ba8323188500fe001800b0f6e394406d810514fd00ee0098003001e007c0198051153a06c412a87bb0f720f447284013806a002c06f801f006a004c04f8a7c8027007c0078035002600fc54e8031008629fc01d8a9f018602840818a9a80770ec423487ea802700fc54e80310006030c59787c7086600e46af8ea708ae0ed4052400f803e00d401d800f007e024401980130086121a052ca9b01430d3c04b4013813e29f4021801314fd027e064800a802700fc54e8a8b00620e2c00580130186396404b834f06a22a7c0b6807302ee0ec4234817d010e23ba04bc09100620b3c140837f0745004e54e8a9b076a030c00984570cb605f42ff895c8087036c005400f806a002c06f803b006a007c021800f0072023604681fe80872a2c0c78a8f0322132c542400f803e00e436880c308ba2a84100869503de00ec5458035031e002c04380c91a9e29f454c8e2b04420464007802d0412057c02188fe806700cc01a403791920742001c037000502361bb80028117137c00140898d16000a042c66900050206181800280f72f640014073980e000a036cd73000501862e0800280a716a4001404d8b4e000a022c5a5000501062e280028077000c00584dd010900ce06f800a803f000c01a800b003e090400580db006601d45914033800613747088d14803f01dc01a801f009a000c0c984dd09c6139400585c10b8601040298025008a))) (q (ReplayFast.packedGroup 5 0x1b5c002878f012a3bca002c0391339000e04c80018186008c3db8875000220440c788731c261a0c30d840d03e60664009840a80031edc01c801310f221640c78873018621d41f6848b0012168400082b909821a3433b861b0d3a067403c855480031edc0c78873001600e443c80c310ea002400983ed10b2000c7288001185e155428d869d0d4601cc30b86750866067403a84728003001c00580031ca2391c007801300721edc43c818f10e6030c1f6808910ea014442c835508da0014233851900b2013c008829107260bac000801915ad00461ba85a109160a6c6ee86410a3a19e410186d70cc2305467d400f8f6e063c439800b007221e406188750012004c1f6808900a202345af400b831e00e4003800f10e621f43db8e4710f2002c14b80c310d221d42cc801112ea1754130828302020784715400b90e621e4005887d018621d46ee8d9f1a81003e36b887300161edc0098859007221f443c80c30a3e21d40078550801721f40c781bf000e21cc0f787b71c8e004400488790a26004c42c8b310d0e19ec3378869020238c436b40098a9600240098859094a07cc40881ef001630bc28d851d0dae39c40d6850d0d49003e46a8b30801707cc40880031ca2004c42c84a50a9607bc2a680050a321a0408086d6801312dc0fb800900262162004cd6103ee21d40f981ef0016063c004400b800e05f440880111c8e047c69d829702ae21a46fe8519066100263df81f710e5001e0288091040e005404180390d2e00940548009002e006c10881c70352007476f815103021e040838007003e000c0288091040e005401c8697004a02a400481c70352020c0a88181020e0e9404e800f003e002c729899d06ae365200fc013003e00da008c0110a42004c01c8dbe802300840088521004700e443c40218a46026436b401184aa008c290801108e200aa008c05104b6008c252821b0a4614842e7851b06e20044723803101223a4c1d182911bba009c0ab802101721032008c371002a014412d80230916081429185210b32146c1b983751d2600b415c84bb07860f241498117015619e411485f70d9e377401c8029002100b624582050b3200b4260868d0bee089401c8028805b05f4015c0391abd00460188e47052e00e4487894b126e004460c40219296008441c402984c2252c7158838804f19e43418ac70c4e016c0b5402384b6148c290851b04aa12dc2e780230116252c02f88388047086c2e7893f0dde24f441a85071c56336c0d680210caa16042c1857b017e0432010cdfd1c56336c0d68d4f0b063b7a000c0df000100660728000802b01840004013810e0002002c00510d1) (q (ReplayFast.packedGroup 1 0x60008051001a122c238817d06e6000c255867904aa3a4c0268292800711c40be815f040a0e440cd8a010c2a01dc0cc4001801a030c00080130006) (ReplayFast.packedGroup 0 0x80c30f1d00060c78c47000e391c00080130145))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22807 : (runProg 6 (evenMask 217) (s22807,get4 s22807 0) p22807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h64 h76 h78 h84 h90 h93 h96 h100 h116 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22807 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5183 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z6178,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,(R u100 (R u76 Z2288 76) 100),Z3424⟩,⟨⟨Z387,(R Z5365 u90 90),Z387,Z387⟩,⟨(R u65 Z1689 65),(R Z6796 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2503 u128 128),Z3782⟩,⟨⟨(R u93 Z637 93),Z5505,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1905,(R Z7217 u28 28),Z1905,Z1905⟩,(R Z2767 u125 125),(R (R (R Z4905 u78 78) u84 84) u90 90)⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5799,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u121 Z2119 121),(R Z7696 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2961 121),(R Z5037 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5204 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,Z6350,Z1358,Z1358⟩,(R Z2346 u125 125),Z3564⟩,⟨⟨Z459,(R Z5387 u90 90),Z459,Z459⟩,⟨(R u100 Z1740 100),Z6877,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2551 121),Z3830⟩,⟨⟨(R u71 Z740 71),(R Z5619 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1952,(R Z7413 u28 28),Z1952,Z1952⟩,Z2830,(R Z4934 u78 78)⟩,⟨⟨(R (R (R Z1044 u5 5) u23 23) u29 29),Z5847,(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,⟨Z2180,(R Z7756 u28 28),Z2180,Z2180⟩,(R u57 Z3033 57),(R Z5058 u84 84)⟩⟩,⟨⟨⟨Z141,Z5275,Z141,Z141⟩,⟨(R u76 Z1430 76),(R Z6494 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2429,Z3649⟩,⟨⟨Z535,(R Z5403 u90 90),Z535,Z535⟩,⟨(R (R Z1791 u3 3) u39 39),Z6955,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R Z2637 u52 52),Z3875⟩,⟨⟨(R u1 Z823 1),(R Z5641 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2007 71),Z7517,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2873,(R Z4959 u78 78)⟩,⟨⟨(R u30 Z1093 30),Z5974,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2233,(R u116 Z3106 116),(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5323 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1553,Z6606,Z1553,Z1553⟩,Z2452,Z3733⟩,⟨⟨(R u76 Z587 76),(R Z5438 u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7091,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u116 (R u100 Z2704 100) 116),(R Z4154 u84 84)⟩,⟨⟨Z880,Z5759,Z880,Z880⟩,⟨(R u100 Z2061 100),(R Z7589 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u116 Z2923 116),(R Z5017 u78 78)⟩,⟨⟨(R u71 Z1165 71),(R Z6062 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u100 Z2270 100),(R (R Z3259 u125 125) u128 128),(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5189 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1251 57),Z6214,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2319 u46 46) u61 61),Z3445⟩,⟨⟨(R u65 Z415 65),(R Z5373 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1701 65),(R Z6808 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2507,Z3787⟩,⟨⟨Z653,(R Z5600 u96 96),Z653,Z653⟩,⟨Z1919,(R Z7252 u28 28),Z1919,Z1919⟩,(R u126 Z2803 126),(R (R Z4914 u78 78) u84 84)⟩,⟨⟨(R Z966 u84 84),Z5805,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2131,(R Z7734 u28 28),Z2131,Z2131⟩,(R u126 (R u121 Z2992 121) 126),(R Z5041 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5216,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1365 u28 28),Z6374,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 Z2382 126),Z3572⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5391 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u100 Z1751 100),Z6890,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3837⟩,⟨⟨(R u71 Z748 71),(R Z5624 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1959,(R Z7449 u28 28),Z1959,Z1959⟩,Z2854,(R (R Z4941 u78 78) u90 90)⟩,⟨⟨(R u93 Z1054 93),Z5854,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2187,(R Z7763 u28 28),Z2187,Z2187⟩,(R u121 Z3048 121),(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1487 93),Z6510,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2433,Z3672⟩,⟨⟨(R u76 Z575 76),(R Z5408 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u100 Z1799 100),(R Z6995 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u116 Z2649 116),Z3883⟩,⟨⟨(R u65 Z847 65),(R Z5646 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2016 71),(R Z7524 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2877,(R (R Z4983 u78 78) u96 96)⟩,⟨⟨Z1112,(R Z5990 u28 28),Z1112,Z1112⟩,Z2239,(R u126 Z3205 126),(R (R Z5089 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5341 u90 90) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1592 93),Z6638,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2461,Z3739⟩,⟨⟨(R u76 Z591 76),(R Z5442 u96 96),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7123,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z2719,(R Z4280 u90 90)⟩,⟨⟨Z888,Z5771,Z888,Z888⟩,⟨(R u100 Z2068 100),(R Z7593 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2941 57),(R Z5021 u78 78)⟩,⟨⟨(R u71 Z1172 71),Z6106,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2274,Z3321,(R Z5156 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5195 u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6294,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2326,Z3505⟩,⟨⟨(R u65 Z424 65),(R Z5378 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,(R Z6841 u28 28),Z1712,Z1712⟩,(R u121 Z2535 121),Z3805⟩,⟨⟨(R u30 Z658 30),(R Z5606 u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1923,Z7284,Z1923,Z1923⟩,(R u126 Z2812 126),(R (R Z4921 u78 78) u90 90)⟩,⟨⟨Z971,Z5816,Z971,Z971⟩,⟨Z2145,(R Z7740 u28 28),Z2145,Z2145⟩,(R u57 Z3019 57),(R Z5050 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5239 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1375,Z6406,Z1375,Z1375⟩,(R Z2396 u78 78),Z3613⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5395 u90 90),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1756,Z6894,Z1756,Z1756⟩,(R u116 Z2589 116),Z3859⟩,⟨⟨Z758,(R Z5631 u96 96),Z758,Z758⟩,⟨Z1965,Z7458,Z1965,Z1965⟩,Z2860,(R (R Z4945 u78 78) u90 90)⟩,⟨⟨Z1072,Z5861,Z1072,Z1072⟩,⟨Z2196,Z7787,Z2196,Z2196⟩,(R u121 Z3058 121),(R Z5071 u84 84)⟩⟩,⟨⟨⟨Z267,Z5301,Z267,Z267⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6530,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2439,Z3708⟩,⟨⟨(R u76 Z579 76),(R Z5412 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u100 Z1845 100),Z7048,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2665,(R (R Z4050 u78 78) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5710,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2022 71),(R Z7528 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4987 u78 78) u96 96)⟩,⟨⟨(R Z1123 u94 94),Z6006,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2243,Z3231,(R (R Z5118 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R (R Z5345 u90 90) u96 96),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1598,Z6678,Z1598,Z1598⟩,(R (R Z2477 u46 46) u64 64),Z3760⟩,⟨⟨(R u76 Z595 76),Z5476,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1893 u5 5) u39 39),Z7140,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R (R Z2741 u54 54) u61 61),Z4554⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5780,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2083,Z7623,Z2083,Z2083⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5029 u78 78)⟩,⟨⟨Z1193,Z6122,Z1193,Z1193⟩,(R u76 Z2278 76),Z3333,(R Z5164 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5200 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6322,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2339,Z3512⟩,⟨⟨(R u65 Z431 65),(R Z5382 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1731,Z6851,Z1731,Z1731⟩,(R u121 Z2544 121),Z3826⟩,⟨⟨(R u30 Z669 30),(R Z5611 u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1931,Z7327,Z1931,Z1931⟩,(R u126 Z2818 126),(R Z4929 u78 78)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5837,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7749 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3029 57),(R Z5054 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5244 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1390,Z6434,Z1390,Z1390⟩,Z2407,Z3635⟩,⟨⟨(R u76 Z525 76),(R Z5399 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1765,(R Z6922 u28 28),Z1765,Z1765⟩,Z2625,Z3863⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u96 96),(R Z5636 u96 96),(R (R (R Z808 u72 72) u78 78) u96 96),(R (R (R Z808 u72 72) u78 78) u96 96)⟩,⟨Z1973,Z7480,Z1973,Z1973⟩,Z2866,(R (R Z4949 u78 78) u90 90)⟩,⟨⟨(R u30 Z1081 30),Z5954,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2210,Z7812,Z2210,Z2210⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z5314 u90 90) u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6550 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2448,Z3719⟩,⟨⟨(R u76 Z583 76),(R Z5416 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u100 Z1851 100),(R Z7072 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u116 Z2697 116),(R (R Z4072 u78 78) u96 96)⟩,⟨⟨Z868,Z5736,Z868,Z868⟩,⟨(R u8 Z2045 8),Z7558,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u116 Z2910 116),(R Z5012 u78 78)⟩,⟨⟨(R Z1128 u94 94),Z6026,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2264 u12 12) u36 36),Z3254,(R (R Z5124 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R (R Z5349 u90 90) u96 96),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u30 Z1620 30),Z6743,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2487,Z3775⟩,⟨⟨Z599,Z5496,Z599,Z599⟩,⟨Z1899,Z7197,Z1899,Z1899⟩,Z2748,Z4596⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5786,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2102 57),(R Z7691 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2953 121),(R Z5033 u78 78)⟩,⟨⟨(R u8 Z1201 8),Z6142,(R u8 Z1201 8),(R u8 Z1201 8)⟩,(R u100 (R u76 Z2283 76) 100),Z3341,(R Z5178 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5184 u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1235,Z6182,Z1235,Z1235⟩,Z2295,Z3425⟩,⟨⟨(R u1 Z389 1),(R Z5366 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),Z6799,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2504 u128 128),Z3783⟩,⟨⟨(R u93 Z641 93),Z5506,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1909,Z7222,Z1909,Z1909⟩,(R Z2769 u125 125),(R (R (R Z4908 u78 78) u84 84) u96 96)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5800,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u121 Z2121 121),Z7700,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2962 121),(R Z5038 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5205 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1361,Z6354,Z1361,Z1361⟩,(R Z2347 u125 125),Z3568⟩,⟨⟨(R Z461 u12 12),(R Z5388 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1746,Z6884,Z1746,Z1746⟩,Z2556,Z3831⟩,⟨⟨(R u71 Z742 71),(R Z5620 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1954,Z7418,Z1954,Z1954⟩,Z2836,(R Z4935 u78 78)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5850,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2183,(R Z7759 u28 28),Z2183,Z2183⟩,(R u121 Z3045 121),(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),Z5279,(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6498,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2430,Z3651⟩,⟨⟨Z545,(R Z5405 u90 90),Z545,Z545⟩,⟨(R u100 Z1792 100),(R Z6961 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u116 Z2643 116),Z3880⟩,⟨⟨(R u65 Z840 65),(R Z5642 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2010 71),Z7518,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2874,(R (R Z4980 u78 78) u96 96)⟩,⟨⟨Z1103,Z5978,Z1103,Z1103⟩,Z2236,(R u116 Z3117 116),(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5324 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1560,Z6610,Z1560,Z1560⟩,Z2453,Z3735⟩,⟨⟨(R u76 Z588 76),(R Z5439 u96 96),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z7097 u28 28),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u116 (R u100 Z2706 100) 116),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z882,Z5760,Z882,Z882⟩,⟨(R u100 Z2062 100),(R Z7590 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R Z2928 u128 128),(R Z5018 u78 78)⟩,⟨⟨(R u71 Z1167 71),Z6082,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2271,(R (R Z3260 u125 125) u128 128),(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5191 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6218,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2320 u46 46) u61 61),Z3489⟩,⟨⟨(R u65 Z418 65),(R Z5374 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),Z6813,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2509 57),Z3789⟩,⟨⟨Z654,(R Z5601 u96 96),Z654,Z654⟩,⟨Z1920,(R Z7253 u28 28),Z1920,Z1920⟩,(R u126 Z2806 126),(R (R Z4915 u78 78) u84 84)⟩,⟨⟨(R Z967 u84 84),Z5806,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2136,(R Z7736 u28 28),Z2136,Z2136⟩,(R u126 (R u121 Z2996 121) 126),(R Z5044 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5220,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1369,Z6382,Z1369,Z1369⟩,(R u126 Z2386 126),Z3575⟩,⟨⟨Z493,(R Z5392 u90 90),Z493,Z493⟩,⟨(R u100 Z1752 100),(R Z6891 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2584 u52 52) u58 58),Z3840⟩,⟨⟨(R u71 Z749 71),(R Z5625 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1960,(R Z7450 u28 28),Z1960,Z1960⟩,Z2855,(R (R Z4942 u78 78) u90 90)⟩,⟨⟨Z1056,Z5856,Z1056,Z1056⟩,⟨Z2188,(R Z7765 u28 28),Z2188,Z2188⟩,(R u121 Z3055 121),(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5296,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1490 93),Z6514,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2434,Z3675⟩,⟨⟨(R u76 Z576 76),(R Z5409 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1805,(R Z6996 u28 28),Z1805,Z1805⟩,Z2652,Z3884⟩,⟨⟨(R u65 Z849 65),(R Z5647 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),(R Z7525 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2878,(R (R Z4984 u78 78) u96 96)⟩,⟨⟨Z1114,Z5994,Z1114,Z1114⟩,Z2240,(R u126 Z3207 126),(R Z5093 u84 84)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z5342 u90 90) u96 96),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u93 Z1594 93),Z6642,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2463,Z3754⟩,⟨⟨(R u76 Z592 76),Z5462,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u100 Z1866 100),(R Z7132 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2731,(R Z4292 u90 90)⟩,⟨⟨Z897,Z5773,Z897,Z897⟩,⟨Z2070,(R Z7594 u28 28),Z2070,Z2070⟩,(R u57 Z2945 57),(R Z5022 u78 78)⟩,⟨⟨(R u71 Z1174 71),Z6110,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2275 76),Z3323,(R Z5158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5197 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6306,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2330,Z3506⟩,⟨⟨(R u65 Z427 65),(R Z5379 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1718,(R Z6843 u28 28),Z1718,Z1718⟩,(R u121 Z2538 121),Z3806⟩,⟨⟨(R u30 Z660 30),(R Z5607 u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1924,(R Z7297 u28 28),Z1924,Z1924⟩,(R u126 Z2813 126),(R (R Z4924 u78 78) u96 96)⟩,⟨⟨Z973,Z5821,Z973,Z973⟩,⟨Z2151,(R Z7742 u28 28),Z2151,Z2151⟩,(R u57 Z3020 57),(R Z5051 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5240 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1379,(R Z6410 u28 28),Z1379,Z1379⟩,Z2401,Z3620⟩,⟨⟨(R u76 Z520 76),(R Z5396 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1757,Z6896,Z1757,Z1757⟩,(R u116 Z2602 116),Z3860⟩,⟨⟨Z774,(R Z5632 u96 96),Z774,Z774⟩,⟨Z1968,Z7463,Z1968,Z1968⟩,Z2862,(R (R Z4946 u78 78) u90 90)⟩,⟨⟨Z1076,Z5868,Z1076,Z1076⟩,⟨Z2197,Z7788,Z2197,Z2197⟩,(R u121 Z3059 121),(R Z5072 u84 84)⟩⟩,⟨⟨⟨Z292,Z5302,Z292,Z292⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6534 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2443,Z3710⟩,⟨⟨(R u76 Z580 76),(R Z5413 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z7058 u28 28),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u116 Z2693 116),(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R u65 Z856 65),Z5715,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),(R Z7530 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4988 u78 78) u96 96)⟩,⟨⟨(R Z1124 u94 94),Z6010,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2245,(R (R Z3232 u61 61) u64 64),(R (R Z5120 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R Z5346 u90 90) u96 96),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R Z1604 u96 96),Z6690,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R (R Z2478 u46 46) u64 64),Z3761⟩,⟨⟨(R u76 Z596 76),Z5477,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1894 u5 5) u39 39),Z7153,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R (R Z2743 u54 54) u61 61),Z4556⟩,⟨⟨(R Z913 u84 84),Z5782,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2086 57),Z7624,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2949 121),(R Z5030 u78 78)⟩,⟨⟨Z1195,Z6126,Z1195,Z1195⟩,(R u100 Z2279 100),Z3335,(R Z5170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5201 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1341,Z6330,Z1341,Z1341⟩,(R Z2342 u125 125),Z3515⟩,⟨⟨Z436,(R Z5383 u90 90),Z436,Z436⟩,⟨(R Z1733 u36 36),Z6864,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u121 Z2547 121),Z3827⟩,⟨⟨(R u71 Z733 71),(R Z5615 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1937,Z7388,Z1937,Z1937⟩,Z2825,(R Z4930 u78 78)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5841,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7750 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3030 57),(R Z5055 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5245 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1391,Z6438,Z1391,Z1391⟩,Z2413,Z3642⟩,⟨⟨(R u76 Z526 76),(R Z5400 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z6927,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,Z2632,Z3864⟩,⟨⟨Z811,(R Z5638 u96 96),Z811,Z811⟩,⟨Z1974,Z7482,Z1974,Z1974⟩,Z2868,(R (R Z4950 u78 78) u90 90)⟩,⟨⟨Z1082,Z5958,Z1082,Z1082⟩,⟨Z2212,Z7845,Z2212,Z2212⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R Z5318 u90 90),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6554 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2449,Z3725⟩,⟨⟨(R u76 Z584 76),(R Z5417 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7077,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u116 (R u100 Z2698 100) 116),(R Z4086 u78 78)⟩,⟨⟨Z875,Z5754,Z875,Z875⟩,⟨(R u8 Z2050 8),(R Z7568 u28 28),(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u116 Z2911 116),(R Z5013 u78 78)⟩,⟨⟨(R u71 Z1158 71),Z6046,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2266 u12 12) u36 36),Z3255,(R (R Z5125 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5350 u90 90) u96 96),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u1 Z1663 1),(R Z6754 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2489,Z3776⟩,⟨⟨Z606,Z5500,Z606,Z606⟩,⟨Z1900,Z7198,Z1900,Z1900⟩,Z2757,Z4616⟩,⟨⟨Z917,Z5787,Z917,Z917⟩,⟨(R u121 Z2112 121),(R Z7692 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2955 121),(R Z5034 u78 78)⟩,⟨⟨Z1212,Z6150,Z1212,Z1212⟩,(R u76 Z2284 76),Z3352,(R Z5180 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5187 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R Z6194 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2316 u46 46) u61 61),Z3427⟩,⟨⟨(R u1 Z392 1),(R Z5367 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),Z6801,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2505 u128 128),Z3784⟩,⟨⟨(R u93 Z644 93),Z5507,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1911,(R Z7238 u28 28),Z1911,Z1911⟩,(R Z2770 u125 125),(R (R Z4912 u78 78) u84 84)⟩,⟨⟨Z954,Z5801,Z954,Z954⟩,⟨(R u121 Z2123 121),Z7723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2963 121),(R Z5039 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5206 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1363 u28 28),Z6358,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2377 126),Z3569⟩,⟨⟨(R u76 Z470 76),(R Z5389 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u100 Z1749 100),Z6886,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2560,Z3833⟩,⟨⟨(R u71 Z745 71),(R Z5622 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1955,(R Z7434 u28 28),Z1955,Z1955⟩,Z2852,(R (R Z4937 u78 78) u90 90)⟩,⟨⟨(R u93 Z1051 93),Z5852,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2185,(R Z7760 u28 28),Z2185,Z2185⟩,(R u121 Z3046 121),(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5282,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u93 Z1484 93),Z6502,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2431,Z3663⟩,⟨⟨(R u76 Z573 76),(R Z5406 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u100 Z1793 100),(R Z6982 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 Z2645 116),Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5644 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2012 71),(R Z7522 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2875,(R (R Z4981 u78 78) u96 96)⟩,⟨⟨Z1105,Z5982,Z1105,Z1105⟩,Z2237,(R Z3120 u128 128),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5325 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1590 93),Z6614,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2454,Z3737⟩,⟨⟨(R u76 Z589 76),(R Z5440 u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7102,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u116 (R u100 Z2709 100) 116),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨Z885,Z5766,Z885,Z885⟩,⟨Z2064,(R Z7591 u28 28),Z2064,Z2064⟩,(R u57 Z2939 57),(R Z5019 u78 78)⟩,⟨⟨(R u71 Z1169 71),Z6086,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2272 76),(R (R Z3261 u125 125) u128 128),(R Z5152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5192 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1276 121),Z6222,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2323,Z3500⟩,⟨⟨(R u65 Z421 65),(R Z5375 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1704 65),(R Z6829 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2512 57),Z3792⟩,⟨⟨(R u30 Z655 30),(R Z5602 u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1921,(R Z7256 u28 28),Z1921,Z1921⟩,(R u126 Z2807 126),(R (R Z4919 u78 78) u84 84)⟩,⟨⟨(R Z968 u84 84),Z5810,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2138,(R Z7737 u28 28),Z2138,Z2138⟩,(R u126 (R u121 Z2997 121) 126),(R Z5046 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5236 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1372,Z6386,Z1372,Z1372⟩,(R u126 Z2388 126),Z3577⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5393 u90 90),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u100 Z1753 100),Z6892,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2585 u54 54) u58 58),Z3854⟩,⟨⟨(R u71 Z751 71),(R Z5626 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1962,Z7456,Z1962,Z1962⟩,Z2856,(R (R Z4943 u78 78) u90 90)⟩,⟨⟨(R u93 Z1058 93),Z5857,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2189,(R Z7767 u28 28),Z2189,Z2189⟩,(R u121 Z3056 121),(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5298,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6518,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2435,Z3677⟩,⟨⟨(R u76 Z577 76),(R Z5410 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1808,(R Z6997 u28 28),Z1808,Z1808⟩,Z2657,Z3885⟩,⟨⟨(R u65 Z851 65),(R Z5652 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2019 71),(R Z7526 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2888,(R (R Z4985 u78 78) u96 96)⟩,⟨⟨Z1115,Z5998,Z1115,Z1115⟩,Z2241,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z5343 u90 90) u96 96),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u93 Z1595 93),Z6670,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2472,Z3756⟩,⟨⟨(R u76 Z593 76),Z5471,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1871,(R Z7133 u28 28),Z1871,Z1871⟩,Z2735,(R Z4440 u96 96)⟩,⟨⟨Z909,Z5777,Z909,Z909⟩,⟨(R u100 Z2073 100),Z7600,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2946 57),(R Z5027 u78 78)⟩,⟨⟨(R u71 Z1175 71),Z6114,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2276 100),Z3326,(R Z5162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5198 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1293 30),(R Z6310 u28 28),(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2334,Z3509⟩,⟨⟨(R u65 Z428 65),(R Z5380 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1720,(R Z6844 u28 28),Z1720,Z1720⟩,(R u121 Z2541 121),Z3808⟩,⟨⟨Z663,(R Z5608 u96 96),Z663,Z663⟩,⟨Z1925,Z7302,Z1925,Z1925⟩,(R u126 Z2815 126),(R Z4927 u78 78)⟩,⟨⟨Z976,Z5825,Z976,Z976⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7743 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3021 57),(R Z5052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5241 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1388,Z6422,Z1388,Z1388⟩,Z2402,Z3632⟩,⟨⟨(R u76 Z522 76),(R Z5397 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1758,Z6897,Z1758,Z1758⟩,Z2611,Z3861⟩,⟨⟨(R u8 Z778 8),(R Z5633 u96 96),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1971,Z7464,Z1971,Z1971⟩,Z2864,(R (R Z4947 u78 78) u90 90)⟩,⟨⟨Z1077,Z5869,Z1077,Z1077⟩,⟨Z2198,Z7791,Z2198,Z2198⟩,(R u121 Z3060 121),(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z5304,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6538 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2444,Z3712⟩,⟨⟨(R u76 Z581 76),(R Z5414 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u100 Z1849 100),Z7063,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u116 Z2694 116),(R (R Z4060 u78 78) u90 90)⟩,⟨⟨Z859,Z5718,Z859,Z859⟩,⟨Z2030,Z7534,Z2030,Z2030⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4989 u78 78) u96 96)⟩,⟨⟨(R Z1126 u94 94),Z6014,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2248,(R (R Z3233 u61 61) u64 64),(R (R Z5121 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R (R Z5347 u90 90) u96 96),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u30 Z1609 30),Z6698,(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R (R Z2480 u46 46) u64 64),Z3762⟩,⟨⟨(R u76 Z597 76),Z5479,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1897 u5 5) u39 39),Z7164,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R (R Z2744 u54 54) u61 61),Z4564⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5783,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z7647 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2951 121),(R Z5031 u78 78)⟩,⟨⟨Z1197,(R Z6130 u28 28),Z1197,Z1197⟩,(R u76 Z2281 76),Z3337,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5202 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1353,Z6334,Z1353,Z1353⟩,(R Z2344 u125 125),Z3519⟩,⟨⟨Z440,(R Z5384 u90 90),Z440,Z440⟩,⟨(R Z1734 u36 36),Z6874,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2548 121),Z3828⟩,⟨⟨(R u71 Z736 71),(R Z5616 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7389,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2826,(R Z4932 u78 78)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5844,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2167,(R Z7751 u28 28),Z2167,Z2167⟩,(R u57 Z3031 57),(R Z5056 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5246 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1392,Z6450,Z1392,Z1392⟩,(R (R Z2426 u15 15) u39 39),Z3644⟩,⟨⟨(R u76 Z529 76),(R Z5401 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),(R Z6936 u28 28),(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R Z2634 u52 52),Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5639 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,(R Z7491 u28 28),Z1975,Z1975⟩,Z2869,(R (R Z4951 u78 78) u90 90)⟩,⟨⟨(R u30 Z1084 30),Z5962,(R u30 Z1084 30),(R u30 Z1084 30)⟩,Z2228,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5321 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6558 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2450,Z3729⟩,⟨⟨(R u76 Z585 76),(R Z5434 u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u100 Z1855 100),Z7079,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u116 (R u100 Z2700 100) 116),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z877,Z5755,Z877,Z877⟩,⟨(R u100 Z2057 100),(R Z7578 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u116 Z2916 116),(R Z5014 u78 78)⟩,⟨⟨(R u71 Z1161 71),Z6054,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2267 u12 12) u36 36),Z3257,(R (R Z5126 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z5351 u90 90) u96 96),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u1 Z1666 1),Z6759,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2495,Z3778⟩,⟨⟨(R (R (R Z620 u5 5) u15 15) u29 29),Z5502,(R (R (R Z620 u5 5) u15 15) u29 29),(R (R (R Z620 u5 5) u15 15) u29 29)⟩,⟨Z1902,Z7199,Z1902,Z1902⟩,Z2761,Z4668⟩,⟨⟨Z926,Z5794,Z926,Z926⟩,⟨(R u121 Z2115 121),(R Z7693 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2956 121),(R Z5035 u78 78)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z6154,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,(R u100 (R u76 Z2286 76) 100),Z3417,(R Z5181 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5188 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1250 57),Z6206,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2318 u46 46) u61 61),Z3430⟩,⟨⟨(R u1 Z398 1),(R Z5371 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1700 65),Z6803,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2506 u128 128),Z3786⟩,⟨⟨(R Z647 u78 78),(R Z5599 u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1914,(R Z7248 u28 28),Z1914,Z1914⟩,(R u126 Z2800 126),(R (R Z4913 u78 78) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5802,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2125 121),Z7724,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u121 Z2964 121) u125 125),(R Z5040 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5207 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u28 28),(R Z6362 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2380 126),Z3570⟩,⟨⟨(R u76 Z481 76),(R Z5390 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u100 Z1750 100),Z6888,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3835⟩,⟨⟨(R u71 Z746 71),(R Z5623 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,Z7439,Z1957,Z1957⟩,Z2853,(R (R (R Z4939 u78 78) u90 90) u96 96)⟩,⟨⟨Z1053,Z5853,Z1053,Z1053⟩,⟨Z2186,(R Z7762 u28 28),Z2186,Z2186⟩,(R u121 Z3047 121),(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5283,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1485 93),Z6506,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2432,Z3665⟩,⟨⟨(R u76 Z574 76),(R Z5407 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u100 Z1796 100),(R Z6993 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u116 Z2646 116),Z3882⟩,⟨⟨(R u65 Z845 65),(R Z5645 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2013 71),(R Z7523 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2876,(R (R Z4982 u78 78) u96 96)⟩,⟨⟨Z1108,Z5986,Z1108,Z1108⟩,Z2238,(R u126 Z3204 126),(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5326 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1591 93),Z6634,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2459,Z3738⟩,⟨⟨(R u76 Z590 76),(R Z5441 u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7113,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u116 (R Z2714 u84 84) 116),(R Z4278 u90 90)⟩,⟨⟨Z887,Z5768,Z887,Z887⟩,⟨(R u100 Z2067 100),(R Z7592 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2940 57),(R Z5020 u78 78)⟩,⟨⟨(R u71 Z1171 71),Z6102,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 Z2273 100),(R Z3263 u125 125),(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5193 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1277 121),(R Z6254 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2325,Z3503⟩,⟨⟨(R u65 Z422 65),(R Z5376 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1706,Z6834,Z1706,Z1706⟩,(R u57 Z2518 57),Z3803⟩,⟨⟨Z657,(R Z5605 u96 96),Z657,Z657⟩,⟨Z1922,Z7283,Z1922,Z1922⟩,(R u126 Z2809 126),(R (R Z4920 u78 78) u84 84)⟩,⟨⟨Z969,Z5814,Z969,Z969⟩,⟨Z2140,(R Z7738 u28 28),Z2140,Z2140⟩,Z3018,(R Z5048 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5238 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1373,Z6390,Z1373,Z1373⟩,(R u126 Z2391 126),Z3579⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5394 u90 90),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1755,Z6893,Z1755,Z1755⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3858⟩,⟨⟨Z754,(R Z5630 u96 96),Z754,Z754⟩,⟨Z1963,Z7457,Z1963,Z1963⟩,Z2859,(R (R Z4944 u78 78) u90 90)⟩,⟨⟨(R u93 Z1067 93),Z5859,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2194,Z7771,Z2194,Z2194⟩,(R u121 Z3057 121),(R Z5070 u84 84)⟩⟩,⟨⟨⟨Z247,Z5300,Z247,Z247⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6522,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2437,Z3707⟩,⟨⟨(R u76 Z578 76),(R Z5411 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1817,Z7028,Z1817,Z1817⟩,Z2658,Z3886⟩,⟨⟨(R u65 Z853 65),Z5708,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),(R Z7527 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4986 u78 78) u96 96)⟩,⟨⟨Z1121,Z6002,Z1121,Z1121⟩,Z2242,Z3211,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R (R Z5344 u90 90) u96 96),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1597,Z6674,Z1597,Z1597⟩,(R (R Z2475 u46 46) u64 64),Z3759⟩,⟨⟨(R u76 Z594 76),Z5474,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1879,(R Z7134 u28 28),Z1879,Z1879⟩,(R (R Z2740 u54 54) u61 61),(R Z4448 u96 96)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5779,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2080 u72 72),Z7607,(R Z2080 u72 72),(R Z2080 u72 72)⟩,(R u57 Z2947 57),(R Z5028 u78 78)⟩,⟨⟨Z1182,Z6118,Z1182,Z1182⟩,(R u100 (R u76 Z2277 76) 100),Z3327,(R Z5163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5199 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1305 30),Z6318,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2336,Z3510⟩,⟨⟨(R u65 Z430 65),(R Z5381 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1729,(R Z6847 u28 28),Z1729,Z1729⟩,(R u121 Z2542 121),Z3823⟩,⟨⟨(R u30 Z664 30),(R Z5610 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1928,(R Z7322 u28 28),Z1928,Z1928⟩,(R u126 Z2816 126),(R Z4928 u78 78)⟩,⟨⟨Z982,Z5832,Z982,Z982⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7744 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3022 57),(R Z5053 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5242 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1389,Z6426,Z1389,Z1389⟩,Z2404,Z3633⟩,⟨⟨(R u76 Z523 76),(R Z5398 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1763,Z6900,Z1763,Z1763⟩,Z2613,Z3862⟩,⟨⟨(R u76 Z791 76),(R Z5635 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1972,Z7465,Z1972,Z1972⟩,Z2865,(R (R Z4948 u78 78) u90 90)⟩,⟨⟨Z1079,Z5870,Z1079,Z1079⟩,⟨Z2207,Z7809,Z2207,Z2207⟩,Z3071,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z5308,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6542 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2446,Z3713⟩,⟨⟨(R u76 Z582 76),(R Z5415 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7069,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u116 (R u100 Z2695 100) 116),(R (R Z4070 u78 78) u96 96)⟩,⟨⟨Z864,Z5723,Z864,Z864⟩,⟨Z2044,Z7547,Z2044,Z2044⟩,Z2908,(R (R Z4990 u78 78) u96 96)⟩,⟨⟨(R Z1127 u94 94),Z6018,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2254,(R (R Z3234 u61 61) u64 64),(R (R Z5122 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5348 u90 90) u96 96),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1614,Z6713,Z1614,Z1614⟩,Z2482,Z3763⟩,⟨⟨(R u76 Z598 76),Z5492,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1898,Z7166,Z1898,Z1898⟩,(R Z2745 u61 61),Z4584⟩,⟨⟨(R Z915 u90 90),Z5785,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2095 57),(R Z7690 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2952 121),(R Z5032 u78 78)⟩,⟨⟨Z1200,Z6138,Z1200,Z1200⟩,(R u100 Z2282 100),Z3339,(R Z5176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5203 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,Z6338,Z1355,Z1355⟩,(R Z2345 u125 125),Z3521⟩,⟨⟨Z447,(R Z5385 u90 90),Z447,Z447⟩,⟨(R Z1735 u36 36),Z6875,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2550 121),Z3829⟩,⟨⟨(R u71 Z739 71),(R Z5618 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7406,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2827,(R Z4933 u78 78)⟩,⟨⟨Z1023,Z5846,Z1023,Z1023⟩,⟨Z2169,(R Z7754 u28 28),Z2169,Z2169⟩,(R u57 Z3032 57),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5266,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1393,Z6478,Z1393,Z1393⟩,Z2428,Z3647⟩,⟨⟨Z532,(R Z5402 u90 90),Z532,Z532⟩,⟨(R (R Z1789 u3 3) u36 36),Z6941,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R Z2635 u52 52),Z3868⟩,⟨⟨(R u1 Z817 1),(R Z5640 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1976,(R Z7512 u28 28),Z1976,Z1976⟩,Z2872,(R (R Z4953 u78 78) u96 96)⟩,⟨⟨Z1088,Z5970,Z1088,Z1088⟩,Z2230,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5322 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6566 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2451,Z3732⟩,⟨⟨(R u76 Z586 76),(R Z5437 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7090,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u116 Z2703 116),(R Z4150 u84 84)⟩,⟨⟨Z879,Z5758,Z879,Z879⟩,⟨Z2059,Z7584,Z2059,Z2059⟩,Z2920,(R Z5016 u78 78)⟩,⟨⟨(R u71 Z1163 71),Z6058,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2269,(R (R Z3258 u125 125) u128 128),(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5364 u90 90),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u1 Z1672 1),Z6788,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2501 u128 128),Z3780⟩,⟨⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z5503,(R (R (R Z625 u5 5) u15 15) u29 29),(R (R (R Z625 u5 5) u15 15) u29 29)⟩,⟨Z1903,Z7209,Z1903,Z1903⟩,(R Z2766 u125 125),(R (R Z4904 u78 78) u84 84)⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5796,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u121 Z2117 121),(R Z7694 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2957 121),(R Z5036 u78 78)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u96 96),Z6174,(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,(R u76 Z2287 76),Z3422,(R Z5182 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22807 ok22807)
