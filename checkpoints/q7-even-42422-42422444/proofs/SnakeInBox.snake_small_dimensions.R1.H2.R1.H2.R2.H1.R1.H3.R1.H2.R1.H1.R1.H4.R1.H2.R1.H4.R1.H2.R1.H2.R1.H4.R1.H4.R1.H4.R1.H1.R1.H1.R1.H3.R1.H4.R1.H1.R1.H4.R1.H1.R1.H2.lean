import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s18345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119852807651372) (lf 57349) (lf 57349)) (node (lf 11208532105) (lf 7305586274501646270484) (lf 11208532105) (lf 11208532105)) (lf 103367511432038939215151126) (lf 3211553)) (node (node (lf 9887580933094851559428) (lf 1035927976698970166) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 12349292570) (lf 12282388627) (lf 12282388627)) (lf 14899937440) (lf 3342687)) (node (node (lf 10201768082) (lf 131955757547606) (lf 10201768082) (lf 10201768082)) (node (lf 14161633475) (lf 118760812511306) (lf 14161633475) (lf 14161633475)) (lf 69826438324303) (lf 128649974349835)) (node (node (lf 4228128799) (lf 6493974564656153624584) (lf 4228128799) (lf 4228128799)) (lf 14027415693) (lf 17114783975) (lf 1144039658134208523))) (node (node (node (lf 1335443) (lf 14362001452) (lf 1335443) (lf 1335443)) (node (lf 15771984035) (lf 7969741118750436147220) (lf 15771984035) (lf 15771984035)) (lf 66526426767385) (lf 3391789)) (node (node (lf 1433735) (lf 9150566945342316298294) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 7010528450110397169700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15772442819) (lf 3285391)) (node (node (lf 7896026202252887867526) (lf 136354877866086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 56630687948871) (lf 140203773452495) (lf 109955995140103)) (node (node (lf 14966841503) (lf 96766150443016) (lf 14966841503) (lf 14966841503)) (lf 7449862223) (lf 69826438225983) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 900819985864507444) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 107762072190996) (lf 4228243495) (lf 4228243495)) (lf 122060489244874) (lf 3277119)) (node (node (lf 9731940489) (lf 981902372551442496) (lf 9731940489) (lf 9731940489)) (node (lf 104465551409306) (lf 7010555475006696325162) (lf 104465551409306) (lf 104465551409306)) (lf 13208400242012121219110) (lf 3506553)) (node (node (lf 101715094462613) (lf 9150639028225121796196) (lf 101715094462613) (lf 101715094462613)) (lf 48933166964745) (lf 16175186096) (lf 1144024264971190279)) (node (node (lf 12013838499) (lf 7305577262904345001996) (lf 12013838499) (lf 12013838499)) (lf 1712335) (lf 3449251) (lf 4295393308))) (node (node (node (lf 9739988966106397196292) (lf 16107044916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416605713) (lf 891813891356016662) (lf 35737416605713) (lf 35737416605713)) (lf 17114587355) (lf 3539273)) (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (node (lf 140200551833759) (lf 14497022040) (lf 140200551833759) (lf 140200551833759)) (lf 131407411765419) (lf 83571943637016)) (node (node (lf 10404368998033136959498) (lf 76974940848136) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 7969930299079227113608) (lf 135255098540210) (lf 15704612970)) (node (node (lf 125355399856260) (lf 828752500785184780) (lf 125355399856260) (lf 125355399856260)) (lf 6107586627) (lf 3293455) (lf 981894675969933340)))) (node (node (node (node (lf 286727) (lf 12214255660) (lf 286727) (lf 286727)) (node (lf 12416589989) (lf 7305604288900155785236) (lf 12416589989) (lf 12416589989)) (lf 122610110881943) (lf 3227941)) (node (node (lf 139271) (lf 8043681236124437119030) (lf 139271) (lf 139271)) (node (lf 169328347856916) (lf 91270202834976) (lf 169328347856916) (lf 169328347856916)) (lf 6913040483) (lf 3424613)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 122060286967896) (lf 125907571876035) (lf 125907571876035)) (lf 132507192090855) (lf 425995)) (node (node (lf 4228112407) (lf 7674566185375712411656) (lf 4228112407) (lf 4228112407)) (lf 114362766885004) (lf 16577781943) (lf 1026904284635430936))) (node (node (node (lf 872488965) (lf 15704342572) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 828759098391920660) (lf 24741897609229) (lf 24741897609229)) (lf 136903762043081) (lf 3244337)) (node (node (lf 7600842271574581133446) (lf 13422362688) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 96768029491236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 195719848542244) (lf 3457393)) (node (node (lf 18143619768341) (lf 139653681234026) (lf 18143619768341) (lf 18143619768341)) (lf 127008023109831) (lf 8855513644349823500462) (lf 1105984)) (node (node (lf 35736342700049) (lf 972878683709308936) (lf 35736342700049) (lf 35736342700049)) (lf 16040730831) (lf 140204310388927) (lf 136349643374616))) (node (node (node (lf 13221798021) (lf 109955995140148) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 118757188632596) (lf 11879702695) (lf 11879702695)) (lf 745501) (lf 3408193)) (node (node (lf 10805715081) (lf 1053967664244621376) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956087) (lf 104465416306736) (lf 69823350956087) (lf 69823350956087)) (lf 1108016365720846502) (lf 3416479)) (node (node (lf 119309428007063) (lf 9150666053121420951658) (lf 119309428007063) (lf 119309428007063)) (lf 12101460473106039095364) (lf 974947) (lf 14362402902)) (node (node (lf 15235080355) (lf 6272568601973985820684) (lf 15235080355) (lf 15235080355)) (lf 16174948553) (lf 3383707) (lf 125351036878876))) (node (node (node (lf 13490135177) (lf 1144031961552699444) (lf 13490135177) (lf 13490135177)) (node (lf 11215908654132681342992) (lf 7969849206241004863510) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 17114587343) (lf 3244369)) (node (node (lf 14161207443) (lf 8486484168583169130568) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 108864805060676) (lf 175926222913568) (lf 175926222913568)) (lf 129207784521898) (lf 963853892201398296)) (node (node (lf 981871590588432522) (lf 828743704423596040) (lf 981871590588432522) (lf 981871590588432522)) (lf 972891882211803272) (lf 8121147479) (lf 16644104312)) (node (node (lf 56628540203047) (lf 7010528436916257636364) (lf 56628540203047) (lf 56628540203047)) (lf 14430134419) (lf 3162391) (lf 15435874332)))) (node (node (node (node (lf 1138821) (lf 125351036977196) (lf 1138821) (lf 1138821)) (node (lf 96768164659336) (lf 6125039689778361270292) (lf 96768164659336) (lf 96768164659336)) (lf 8191327264458147414166) (lf 3227943)) (node (node (lf 81605370723245044590002182) (lf 126456051843126) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437260579116744491030) (lf 12349341728) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6913024035) (lf 3408231)) (node (node (lf 47832447049751) (lf 139652607492186) (lf 47832447049751) (lf 47832447049751)) (lf 15369543813) (lf 140203907735783) (lf 12214255627)) (node (node (lf 10805829783) (lf 6493992579054663139336) (lf 10805829783) (lf 10805829783)) (lf 5436465227) (lf 25233924214) (lf 100065759117336))) (node (node (node (lf 1409392645) (lf 981902372551442476) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 891813891221798932) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1117012018962432152) (lf 3424565)) (node (node (lf 3288473613) (lf 14362001472) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297241) (lf 12349390886) (lf 136901614297241) (lf 136901614297241)) (lf 15369781412) (lf 3424627)) (node (node (lf 48930482233367) (lf 9150611998930776129622) (lf 48930482233367) (lf 48930482233367)) (lf 8486466157489772093574) (lf 1974385) (lf 119856096297024)) (node (node (lf 88521290481808) (lf 107761266884616) (lf 88521290481808) (lf 88521290481808)) (lf 14966972615) (lf 140203706269886) (lf 4295327772))) (node (node (node (lf 319495) (lf 131948912050228) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 87970996813846) (lf 16040452267) (lf 16040452267)) (lf 69825364451415) (lf 3547567)) (node (node (lf 14027071633) (lf 1080992560946430016) (lf 14027071633) (lf 14027071633)) (node (lf 69823216672799) (lf 891817192172601406) (lf 69823216672799) (lf 69823216672799)) (lf 1925227) (lf 3441023)) (node (node (lf 119307280490633) (lf 5682227753418909384712) (lf 119307280490633) (lf 119307280490633)) (lf 114912455614661) (lf 679987) (lf 15301640203)) (node (node (lf 29140078338083) (lf 7674539165976971395084) (lf 29140078338083) (lf 29140078338083)) (lf 16174948553) (lf 3293449) (lf 12214255644))) (node (node (node (lf 221195) (lf 1144034160575987764) (lf 221195) (lf 221195)) (node (lf 131953275027600) (lf 114359276273686) (lf 131953275027600) (lf 131953275027600)) (lf 140202699612319) (lf 3408215)) (node (node (lf 1220629) (lf 9371981927318366765128) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 122058944790596) (lf 5033746499) (lf 5033746499)) (lf 62129856929871) (lf 229387)) (node (node (lf 1946378261) (lf 8781316786604770230280) (lf 1946378261) (lf 1946378261)) (lf 14698537163) (lf 8523800631) (lf 17046683659)) (node (node (lf 12282290339) (lf 96766418878476) (lf 12282290339) (lf 12282290339)) (lf 1761367) (lf 3293463) (lf 17046683676)))) (node (node (node (node (lf 1204359) (lf 13422362668) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7969714097152671875092) (lf 1400875) (lf 1400875)) (lf 1777753) (lf 3244331)) (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503480342) (lf 114359947362336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15369789603) (lf 3391851)) (node (node (lf 84023517546408279781031942) (lf 136354743648356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 56629748359235) (lf 140203773485287) (lf 981884783653765174)) (node (node (lf 12819095707) (lf 7674593206973476683784) (lf 12819095707) (lf 12819095707)) (lf 5302214727) (lf 16712122552) (lf 1080947480969347096))) (node (node (node (lf 9463472261) (lf 1080983764853276716) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 12349243412) (lf 4228259887) (lf 4228259887)) (lf 6107586635) (lf 3408183)) (node (node (lf 5435957257) (lf 15704342592) (lf 5435957257) (lf 5435957257)) (node (lf 1564827) (lf 118758396592166) (lf 1564827) (lf 1564827)) (lf 1892455) (lf 3408249)) (node (node (lf 48929945329673) (lf 9150612001129799385178) (lf 48929945329673) (lf 48929945329673)) (lf 48933166964805) (lf 1657386792661942320) (lf 13422878792)) (node (node (lf 3422871587) (lf 118756383326216) (lf 3422871587) (lf 3422871587)) (lf 62127843434569) (lf 3260675) (lf 128649974349852))) (node (node (node (lf 1368199) (lf 14630469684) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 828753600967917590) (lf 1450033) (lf 1450033)) (lf 12913148743045081579550) (lf 3342663)) (node (node (lf 5570207763) (lf 125357748158536) (lf 5570207763) (lf 5570207763)) (node (lf 17114325175) (lf 972886383511928902) (lf 17114325175) (lf 17114325175)) (lf 1630361895557480490) (lf 83571943604235)) (node (node (lf 119309428072601) (lf 6272523563778688778248) (lf 119309428072601) (lf 119309428072601)) (lf 114912455598217) (lf 2023603) (lf 15435874315)) (node (node (lf 55528894275589) (lf 7674566187574735667212) (lf 55528894275589) (lf 55528894275589)) (lf 1728595) (lf 3162383) (lf 119852807749660))) (node (node (node (lf 1269899) (lf 12214337590) (lf 1269899) (lf 1269899)) (node (lf 3557187603) (lf 7305631313796454940698) (lf 3557187603) (lf 3557187603)) (lf 14966988961) (lf 3277149)) (node (node (lf 29138736029701) (lf 119861129461846) (lf 29138736029701) (lf 29138736029701)) (node (lf 15235326147) (lf 118760544075846) (lf 15235326147) (lf 15235326147)) (lf 69826572574767) (lf 360455)) (node (node (lf 1946329101) (lf 5903651732698609958920) (lf 1946329101) (lf 1946329101)) (lf 15772377291) (lf 17114800375) (lf 1026940568519524359)) (node (node (lf 127005875364007) (lf 108861046964236) (lf 127005875364007) (lf 127005875364007)) (lf 52232641470535) (lf 3490073) (lf 1080983764853276700))))) (node (node (node (node (node (lf 155653) (lf 139646432870444) (lf 155653) (lf 155653)) (node (lf 12416589991) (lf 7674521155976508391444) (lf 12416589991) (lf 12416589991)) (lf 103367511405016791359471638) (lf 3244321)) (node (node (lf 9887652990688889487364) (lf 1053942375476887606) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466531) (lf 107762474844186) (lf 1466531) (lf 1466531)) (lf 14899871904) (lf 3514795)) (node (node (lf 83572884127876) (lf 136353804124246) (lf 83572884127876) (lf 83572884127876)) (node (lf 15235375299) (lf 118761215164496) (lf 15235375299) (lf 15235375299)) (lf 69826438324271) (lf 131948911886343)) (node (node (lf 6375612447) (lf 828750301493461000) (lf 6375612447) (lf 6375612447)) (lf 13624713357) (lf 17114783959) (lf 1080992560946429963))) (node (node (node (lf 1597587) (lf 14630469676) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 91269397528596) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 14564384969) (lf 3440941)) (node (node (lf 1433759) (lf 8634103147273783115830) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 93469494558756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772442787) (lf 3375473)) (node (node (lf 7896026205551489900678) (lf 139653412798566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 98530627489893313900199942) (lf 140203773452463) (lf 109960223064128)) (node (node (lf 1318945) (lf 855785093397463048) (lf 1318945) (lf 1318945)) (lf 14027448523) (lf 1720444884563640414) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 12214255668) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 108861583835156) (lf 7449468967) (lf 7449468967)) (lf 122060489244826) (lf 3309887)) (node (node (lf 10805715085) (lf 1144031961552699456) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 96768432144426) (lf 1564735) (lf 1564735)) (lf 13208400238163494748198) (lf 3539321)) (node (node (lf 88520954929289) (lf 9150639029324633423974) (lf 88520954929289) (lf 88520954929289)) (lf 44535120437257) (lf 132507124760752) (lf 1144024265575612488)) (node (node (lf 15235063971) (lf 7969660049559096819724) (lf 15235063971) (lf 15235063971)) (lf 16174948559) (lf 3482023) (lf 109955995041820))) (node (node (node (lf 9740205138888510980100) (lf 16643981364) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 936849887629803542) (lf 62126769446957) (lf 62126769446957)) (lf 14967070879) (lf 3162443)) (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (node (lf 1144019320927797406) (lf 15973417070) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 130857656139978) (lf 10201653272)) (node (node (lf 120407194820755) (lf 5534689829625983565832) (lf 120407194820755) (lf 120407194820755)) (lf 936859236700815496) (lf 2023543) (lf 16107044871)) (node (node (lf 1368103) (lf 7010501415318493364236) (lf 1368103) (lf 1368103)) (lf 12470404365078690807826) (lf 3326223) (lf 14362001436)))) (node (node (node (node (lf 286739) (lf 1144014369366392876) (lf 286739) (lf 286739)) (node (lf 12416491657) (lf 7674539170375017906196) (lf 12416491657) (lf 12416491657)) (lf 122609976631447) (lf 3309861)) (node (node (lf 647185) (lf 117659958689846) (lf 647185) (lf 647185)) (node (lf 169328347742228) (lf 93469226123296) (lf 169328347742228) (lf 169328347742228)) (lf 7181475939) (lf 3457381)) (node (node (lf 47830433718291) (lf 128657491050586) (lf 47830433718291) (lf 47830433718291)) (node (lf 15369543875) (lf 130856782774366) (lf 15369543875) (lf 15369543875)) (lf 140203907735787) (lf 1138740)) (node (node (lf 6375596055) (lf 8191075019440519381000) (lf 6375596055) (lf 6375596055)) (lf 13960298636) (lf 16577650871) (lf 1080947480969183256))) (node (node (node (lf 1409359877) (lf 16107044908) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 96766955749396) (lf 26941055082509) (lf 26941055082509)) (lf 16711885001) (lf 3309873)) (node (node (lf 1187857) (lf 981894675969933376) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 108862657576996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603336999258325028) (lf 3482023)) (node (node (lf 13745439023113) (lf 136355548954736) (lf 13745439023113) (lf 13745439023113)) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 524299)) (node (node (lf 10625473221738958618640) (lf 12349145096) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 13893198023) (lf 140204243271902) (lf 139648178307096))) (node (node (node (lf 1105927) (lf 524340) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 122055723565076) (lf 12819243183) (lf 12819243183)) (lf 23354621980) (lf 3440961)) (node (node (lf 11879456905) (lf 1080989262411497536) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956079) (lf 108863462883376) (lf 69823350956079) (lf 69823350956079)) (lf 1071983720075411622) (lf 3359103)) (node (node (lf 88520954912905) (lf 9372063010803357253738) (lf 88520954912905) (lf 88520954912905)) (lf 12101460469257547055112) (lf 974899) (lf 14362001419)) (node (node (lf 15235113123) (lf 6493929530858903093260) (lf 15235113123) (lf 15235113123)) (lf 1974481) (lf 3178761) (lf 131948911951900))) (node (node (node (lf 7379382255801213173892) (lf 1026940568519524404) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11216124826914795126800) (lf 104463671476246) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 17114587295) (lf 3342673)) (node (node (lf 12013756563) (lf 9150566955237920948296) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 111063828348996) (lf 4765294659) (lf 4765294659)) (lf 1957999) (lf 2953019403)) (node (node (lf 18143888236565) (lf 7010429355525432049672) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 8121147447) (lf 16643981323)) (node (node (lf 10846928735012479320070) (lf 93467883945996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14698569923) (lf 3211543) (lf 15704342556)))) (node (node (node (node (lf 1204357) (lf 128649974513708) (lf 1204357) (lf 1204357)) (node (lf 101166211170440) (lf 828750302298767380) (lf 101166211170440) (lf 101166211170440)) (lf 9076798002144061571222) (lf 3260711)) (node (node (lf 1187979) (lf 128655075131446) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 104464342564896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504023779) (lf 3424615)) (node (node (lf 84022336846697872777953286) (lf 126459138850916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1026930679425286276) (lf 132507192058031) (lf 12214951990)) (node (node (lf 12819112095) (lf 90169080578056) (lf 12819112095) (lf 12819112095)) (lf 5436465223) (lf 206716307161176) (lf 10201071640))) (node (node (node (lf 2483200005) (lf 1026938369496236076) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 936849887495585812) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1794139) (lf 3473717)) (node (node (lf 5435957261) (lf 14630469696) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 104464745218086) (lf 16711622809) (lf 16711622809)) (lf 125909249589412) (lf 3539315)) (node (node (lf 48929945346057) (lf 9371972927815693402198) (lf 48929945346057) (lf 48929945346057)) (lf 8486466157489704943750) (lf 62129856716849) (lf 125353654517824)) (node (node (lf 2617548835) (lf 108860778528776) (lf 2617548835) (lf 2617548835)) (lf 16040714439) (lf 3162371) (lf 109955994976284))) (node (node (node (lf 581639) (lf 139646432968756) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 6272631657866327261206) (lf 12819226791) (lf 12819226791)) (lf 69825364451407) (lf 3227973)) (node (node (lf 14027202705) (lf 1117021358502264896) (lf 14027202705) (lf 14027202705)) (node (lf 11732417495893667069982) (lf 936853188446388286) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1630363545429098570) (lf 3473791)) (node (node (lf 119309428007061) (lf 5903588682303826657288) (lf 119309428007061) (lf 119309428007061)) (lf 119310502125765) (lf 1666396739890462770) (lf 15301959780)) (node (node (lf 55528894275619) (lf 7969687071156861091852) (lf 55528894275619) (lf 55528894275619)) (lf 14027399313) (lf 3178765) (lf 981884780365135900))) (node (node (node (lf 352267) (lf 1144040757645852724) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 118757322850326) (lf 1466419) (lf 1466419)) (lf 9371950412022486253726) (lf 3424599)) (node (node (lf 29138736029715) (lf 8855491107652069310536) (lf 29138736029715) (lf 29138736029715)) (node (lf 13356277955) (lf 130855037943876) (lf 13356277955) (lf 13356277955)) (lf 69826572574823) (lf 1138716)) (node (node (lf 18143888187405) (lf 828744803935240200) (lf 18143888187405) (lf 18143888187405)) (lf 15772278987) (lf 7986798679) (lf 981902375571374166)) (node (node (lf 15503515811) (lf 891813890684928012) (lf 15503515811) (lf 15503515811)) (lf 52232775721043) (lf 3326231) (lf 981902372551442460)))) (node (node (node (node (lf 1335431) (lf 981894675969933356) (lf 1335431) (lf 1335431)) (node (lf 58827026571307) (lf 87970862596116) (lf 58827026571307) (lf 58827026571307)) (lf 66526426882121) (lf 3260715)) (node (node (lf 1695889) (lf 8043744286519220420662) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 130852622024736) (lf 101717107957911) (lf 101717107957911)) (lf 15772475619) (lf 3441003)) (node (node (lf 118209782161559) (lf 139653278580836) (lf 118209782161559) (lf 118209782161559)) (lf 47834058006599) (lf 131407411994831) (lf 1026920777309929483)) (node (node (lf 14966579355) (lf 91268592222216) (lf 14966579355) (lf 14966579355)) (lf 6375989323) (lf 136905708208312) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 1117012562409111596) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 1071957876316946452) (lf 7449485359) (lf 7449485359)) (lf 52232909840411) (lf 3424567)) (node (node (lf 3288604689) (lf 16107044928) (lf 3288604689) (lf 3288604689)) (node (lf 1400987) (lf 122056931524646) (lf 1400987) (lf 1400987)) (lf 61029808365607) (lf 3424633)) (node (node (lf 10330573015638421454868) (lf 9150639022727563657306) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 40136939708425) (lf 202317723467824) (lf 13422911560)) (node (node (lf 6644097059) (lf 8781623031379431981064) (lf 6644097059) (lf 6644097059)) (lf 62127843385361) (lf 3293443) (lf 131948911886364))) (node (node (node (lf 1630343) (lf 15301640244) (lf 1630343) (lf 1630343)) (node (lf 35737416622125) (lf 91269531746326) (lf 35737416622125) (lf 35737416622125)) (lf 12913288357382309134366) (lf 3424585)) (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (node (lf 17114325167) (lf 13289062470) (lf 17114325167) (lf 17114325167)) (lf 13355938164155175485482) (lf 1105931)) (node (node (lf 119309428007049) (lf 6493884492663606050824) (lf 119309428007049) (lf 119309428007049)) (lf 119310502109321) (lf 1859795) (lf 15704342535)) (node (node (lf 10773348923200854310916) (lf 7969714092754625363980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6107619411) (lf 3211535) (lf 126450682822684))) (node (node (node (lf 1400971) (lf 963870381587300406) (lf 1400971) (lf 1400971)) (node (lf 3691405347) (lf 7674566195271317061658) (lf 3691405347) (lf 3691405347)) (lf 14564335777) (lf 3293533)) (node (node (lf 10182728842672787832836) (lf 125358687682646) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13624729795) (lf 122059079008326) (lf 13624729795) (lf 13624729795)) (lf 69826438324327) (lf 360459)) (node (node (lf 10477894764999764770828) (lf 84671522357256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 129207314768067) (lf 16712130791) (lf 1053962166686400523)) (node (node (lf 8486322024707295297670) (lf 114358605185036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232641470487) (lf 3195163) (lf 1080989262411497500))))) (node (node (node (node (node (lf 286725) (lf 100059853537324) (lf 286725) (lf 286725)) (node (lf 11879637129) (lf 7969669061156398088212) (lf 11879637129) (lf 11879637129)) (lf 119311441748119) (lf 3277089)) (node (node (lf 9731940485) (lf 1080963973643763766) (lf 9731940485) (lf 9731940485)) (node (lf 1466515) (lf 114359544709146) (lf 1466515) (lf 1466515)) (lf 14497218720) (lf 3375461)) (node (node (lf 10000416900) (lf 139652339056726) (lf 10000416900) (lf 10000416900)) (node (lf 1613893) (lf 122059750096976) (lf 1613893) (lf 1613893)) (lf 69826438291535) (lf 425991)) (node (node (lf 2080595991) (lf 7010483398720960593928) (lf 2080595991) (lf 2080595991)) (lf 14027366541) (lf 17114783927) (lf 10200776728))) (node (node (node (lf 1597603) (lf 15301640236) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 6494019607249497178132) (lf 26941055131685) (lf 26941055131685)) (lf 16711885015) (lf 3457325)) (node (node (lf 1695903) (lf 9150666024534118629430) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 828759099465662500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876069) (lf 3408241)) (node (node (lf 7896026205551422750854) (lf 131957099724906) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 127008023060679) (lf 9372026984762366017742) (lf 109955995140107)) (node (node (lf 35736342749209) (lf 891813890416492552) (lf 35736342749209) (lf 35736342749209)) (lf 14027448519) (lf 1720444884563640382) (lf 128653061865496))) (node (node (node (lf 11074183301) (lf 981884780365135924) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 111060607123476) (lf 7449600047) (lf 7449600047)) (lf 122060489179290) (lf 3350935)) (node (node (lf 11879456909) (lf 1026940568519524416) (lf 11879456909) (lf 11879456909)) (node (lf 35738356211759) (lf 12349423658) (lf 35738356211759) (lf 35738356211759)) (lf 131407143297191) (lf 3187075)) (node (node (lf 101715631349911) (lf 9150666050922397696102) (lf 101715631349911) (lf 101715631349911)) (lf 48933166948361) (lf 132507124760752) (lf 1144024264971190283)) (node (node (lf 11476983971) (lf 81373255860236) (lf 11476983971) (lf 11476983971)) (lf 14027448521) (lf 3514795) (lf 426012))) (node (node (node (lf 9731907717) (lf 17046683700) (lf 9731907717) (lf 9731907717)) (node (lf 62125695672337) (lf 972878684648833046) (lf 62125695672337) (lf 62125695672337)) (lf 14967038159) (lf 3244363)) (node (node (lf 10403111059) (lf 8043744296414825070664) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 108864402407486) (lf 175926223028272) (lf 175926223028272)) (lf 130857656139946) (lf 10200743947)) (node (node (lf 14698143899) (lf 5682263782215928414216) (lf 14698143899) (lf 14698143899)) (lf 972888033719779464) (lf 8523817079) (lf 16107044875)) (node (node (lf 30239724199971) (lf 90169349013516) (lf 30239724199971) (lf 30239724199971)) (lf 14698602707) (lf 3227925) (lf 14630469660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955995140140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 7969687075554907602964) (lf 12416589961) (lf 12416589961)) (lf 135804653068487) (lf 3162407)) (node (node (lf 385055) (lf 119858981978166) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 96767761055776) (lf 1499191) (lf 1499191)) (lf 7181492323) (lf 3539301)) (node (node (lf 30238650343447) (lf 131956025983066) (lf 30238650343447) (lf 30238650343447)) (lf 15369576645) (lf 132507192090831) (lf 900819990092513334)) (node (node (lf 6375858207) (lf 87970057289736) (lf 6375858207) (lf 6375858207)) (lf 13557596300) (lf 2039929) (lf 1143997876691894296))) (node (node (node (lf 2483101701) (lf 16643981356) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458404) (lf 855785094202769428) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14564270233) (lf 3375413)) (node (node (lf 1140957193) (lf 1117002666804314176) (lf 1140957193) (lf 1140957193)) (node (lf 12416639129) (lf 114360215797796) (lf 12416639129) (lf 12416639129)) (lf 125909316706469) (lf 3359091)) (node (node (lf 48929945346069) (lf 139654083887216) (lf 48929945346069) (lf 48929945346069)) (lf 8486430125394151096454) (lf 9372026984762097385646) (lf 1138752)) (node (node (lf 10805829785) (lf 104462731952136) (lf 10805829785) (lf 10805829785)) (lf 14966972619) (lf 140204243271870) (lf 8043744270026546003992))) (node (node (node (lf 73735) (lf 117653516058676) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 130851816718356) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 3473729)) (node (node (lf 14026940553) (lf 1144039658134208576) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956063) (lf 130853695766576) (lf 69823350956063) (lf 69823350956063)) (lf 1108012517094375590) (lf 3383707)) (node (node (lf 101715631349909) (lf 9372063014101892137072) (lf 101715631349909) (lf 101715631349909)) (lf 12101460473106039095304) (lf 811091) (lf 14630469639)) (node (node (lf 8338730055520019054755) (lf 82472767504396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712273) (lf 3211529) (lf 139646432870428))) (node (node (node (lf 1138699) (lf 1035947767908483124) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 107762206408726) (lf 16174686383) (lf 16174686383)) (lf 140202699612375) (lf 3277139)) (node (node (lf 14161240211) (lf 8634112164368642523208) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 114362363281476) (lf 5033730115) (lf 5033730115)) (lf 62129856929895) (lf 100059182235659)) (node (node (lf 18143888236557) (lf 8191020976244990836744) (lf 18143888236557) (lf 18143888236557)) (lf 12175256455500754599946) (lf 8523800679) (lf 17046683655)) (node (node (lf 10847144907794593103878) (lf 828759097855049740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14698569875) (lf 3227927) (lf 16107044892)))) (node (node (node (node (lf 1335429) (lf 131948912050220) (lf 1335429) (lf 1335429)) (node (lf 101166882275464) (lf 7305631310497920057364) (lf 101166882275464) (lf 101166882275464)) (lf 9076798002144061472918) (lf 3309863)) (node (node (lf 1187975) (lf 131953610063926) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 107762877497376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15772459235) (lf 3457383)) (node (node (lf 84023517438318590189256710) (lf 128658162139236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1630279) (lf 140203907735759) (lf 981884783385329718)) (node (node (lf 14966595743) (lf 6494001586253917896712) (lf 14966595743) (lf 14966595743)) (lf 6376005711) (lf 25233924184) (lf 963853888912883736))) (node (node (node (lf 4630683653) (lf 1080981565829988396) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 972878684514615316) (lf 3288719403) (lf 3288719403)) (lf 6376087635) (lf 3522869)) (node (node (lf 2214731785) (lf 15301640256) (lf 2214731785) (lf 2214731785)) (node (lf 136351858475160) (lf 108862791794726) (lf 136351858475160) (lf 136351858475160)) (lf 125909249589412) (lf 3252619)) (node (node (lf 18143619751945) (lf 9371981935014948159574) (lf 18143619751945) (lf 18143619751945)) (lf 1646665) (lf 202317723713616) (lf 126450682822663)) (node (node (lf 6644080675) (lf 111059801817096) (lf 6644080675) (lf 6644080675)) (lf 16040845519) (lf 3195139) (lf 360476))) (node (node (node (lf 1122439) (lf 13422362676) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 6493992586751244533782) (lf 16040452263) (lf 16040452263)) (lf 69825364418639) (lf 3342661)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (node (lf 11732696719070564040734) (lf 12752191550) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1630363545429098538) (lf 3506559)) (node (node (lf 101715631349897) (lf 6051162634893771505672) (lf 101715631349897) (lf 101715631349897)) (lf 119311039013063) (lf 2023651) (lf 15435874311)) (node (node (lf 29140078338053) (lf 6493974566855176880140) (lf 29140078338053) (lf 29140078338053)) (lf 132505178546321) (lf 3195149) (lf 524316))) (node (node (node (lf 614411) (lf 1144046255204073524) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 8781623039076013375510) (lf 3691421747) (lf 3691421747)) (lf 14967054545) (lf 3490135)) (node (node (lf 29139004465171) (lf 9371999941716876279880) (lf 29139004465171) (lf 29139004465171)) (node (lf 13624713411) (lf 111063962566726) (lf 13624713411) (lf 13624713411)) (lf 62129856897103) (lf 117656804573212)) (node (node (lf 2214830101) (lf 7305586267904576503816) (lf 2214830101) (lf 2214830101)) (lf 14698504387) (lf 7986798647) (lf 981902375839809622)) (node (node (lf 15503581351) (lf 12349177868) (lf 15503581351) (lf 15503581351)) (lf 52232775721031) (lf 3408153) (lf 1026940568519524380)))) (node (node (node (node (lf 1335435) (lf 1117002666804314156) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 6272631656766815633428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 48934106505241) (lf 3309867)) (node (node (lf 1433739) (lf 9150548930943806783542) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 91270471270436) (lf 105015777091735) (lf 105015777091735)) (lf 15504007363) (lf 3457387)) (node (node (lf 6715326495144419672198) (lf 128658296356966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 56630687899719) (lf 140203773485263) (lf 1080963973643681803)) (node (node (lf 12819095703) (lf 6494019600652427411464) (lf 12819095703) (lf 12819095703)) (lf 7449731147) (lf 16711876792) (lf 117657945423896))) (node (node (node (lf 11074084997) (lf 1117021358502264876) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 7969849205141493235732) (lf 3154468903) (lf 3154468903)) (lf 12765570287405265141786) (lf 3522871)) (node (node (lf 5436088337) (lf 16643981376) (lf 5436088337) (lf 5436088337)) (node (lf 12819259547) (lf 130853024677926) (lf 12819259547) (lf 12819259547)) (lf 61029808136231) (lf 3449251)) (node (node (lf 10330573015638421454856) (lf 9150666044325327929434) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 48933703852103) (lf 132507191877809) (lf 963880280480464968)) (node (node (lf 11208532131) (lf 122054918258696) (lf 11208532131) (lf 11208532131)) (lf 1513254010252492816) (lf 3318163) (lf 139646432804892))) (node (node (node (lf 1122313) (lf 15435874356) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 6494019608349008805910) (lf 62125695688749) (lf 62125695688749)) (lf 14967070935) (lf 3457353)) (node (node (lf 5570224147) (lf 128656283091016) (lf 5570224147) (lf 5570224147)) (node (lf 17114325151) (lf 13557497930) (lf 17114325151) (lf 17114325151)) (lf 131407411962059) (lf 117656804573195)) (node (node (lf 6789122479188201341064) (lf 7453115184498247565320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 119311039013001) (lf 1859763) (lf 15704580202)) (node (node (lf 15369281699) (lf 8191075021639542636556) (lf 15369281699) (lf 15369281699)) (lf 5839151171) (lf 3244303) (lf 139646432968732))) (node (node (node (lf 1663115) (lf 981884780365217846) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 7969714100451206758426) (lf 1499315) (lf 1499315)) (lf 14899937488) (lf 3277151)) (node (node (lf 83572884127876) (lf 126458199326806) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161600707) (lf 130855172161606) (lf 14161600707) (lf 14161600707)) (lf 61030076833871) (lf 1138732)) (node (node (lf 1302559) (lf 6125039683181291503624) (lf 1302559) (lf 1302559)) (lf 8634058124478159274122) (lf 16712130775) (lf 1117012562409111559)) (node (node (lf 11879637157) (lf 122055186694156) (lf 11879637157) (lf 11879637157)) (lf 52232641372183) (lf 3440925) (lf 109955995041836))))) (node (node (node (node (node (lf 548869) (lf 900819985864507436) (lf 548869) (lf 548869)) (node (lf 12416508041) (lf 82473304375316) (lf 12416508041) (lf 12416508041)) (lf 122610110881991) (lf 3178789)) (node (node (lf 79174300680324) (lf 109963377180726) (lf 79174300680324) (lf 79174300680324)) (node (lf 169328347856932) (lf 90170691190816) (lf 169328347856932) (lf 169328347856932)) (lf 1859683) (lf 3391845)) (node (node (lf 10201768068) (lf 125358956118106) (lf 10201768068) (lf 10201768068)) (node (lf 1459205866317692932) (lf 130855843250256) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 69826438291503) (lf 1105972)) (node (node (lf 4228112411) (lf 7453205256490795139080) (lf 4228112411) (lf 4228112411)) (lf 13960298692) (lf 16577781975) (lf 10200907800))) (node (node (node (lf 7158066364012550996100) (lf 15435874348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 828755799856988180) (lf 26941055131661) (lf 26941055131661)) (lf 14564384921) (lf 3178801)) (node (node (lf 1695919) (lf 9372062982216054931510) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 7010555471708161441828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 195719848542276) (lf 3441009)) (node (node (lf 1253401) (lf 136355146301546) (lf 1253401) (lf 1253401)) (lf 127008023044291) (lf 9372026984762366017710) (lf 524295)) (node (node (lf 35736342732825) (lf 936849886690279432) (lf 35736342732825) (lf 35736342732825)) (lf 14966989007) (lf 1720444884563509310) (lf 131951596797976))) (node (node (node (lf 13221666949) (lf 1035927976698888244) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 114359142055956) (lf 11879702699) (lf 11879702699)) (lf 120410617757850) (lf 3375425)) (node (node (lf 14026940557) (lf 1117012562409111616) (lf 14026940557) (lf 14026940557)) (node (lf 35738356211743) (lf 12349472816) (lf 35738356211743) (lf 35738356211743)) (lf 1108016365720846534) (lf 3219847)) (node (node (lf 119307280507017) (lf 9372063008604333998182) (lf 119307280507017) (lf 119307280507017)) (lf 48933703852041) (lf 16174940336) (lf 14362001415)) (node (node (lf 12013854883) (lf 6051207673089068548108) (lf 12013854883) (lf 12013854883)) (lf 1712329) (lf 3547567) (lf 119852807651356))) (node (node (node (lf 13490069641) (lf 1080981565829988404) (lf 13490069641) (lf 13490069641)) (node (lf 62126769446929) (lf 12349259798) (lf 62126769446929) (lf 62126769446929)) (lf 17114587351) (lf 3178833)) (node (node (lf 12013723795) (lf 8486466154184659615816) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028256) (lf 114361960628286) (lf 175926223028256) (lf 175926223028256)) (lf 130857655943338) (lf 10201686040)) (node (node (lf 14698111123) (lf 5903624711100845686792) (lf 14698111123) (lf 14698111123)) (lf 972891882211819656) (lf 8121147495) (lf 16107266160)) (node (node (lf 56628540137507) (lf 828755799320117260) (lf 56628540137507) (lf 56628540137507)) (lf 14430134467) (lf 3277077) (lf 15301640220)))) (node (node (node (node (lf 1106053) (lf 524332) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 84672327663636) (lf 828759099600830600) (lf 828759099600830600)) (lf 9076798002144061571270) (lf 3211559)) (node (node (lf 647215) (lf 125356540198966) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 891813892027105312) (lf 34638307581975) (lf 34638307581975)) (lf 6913024067) (lf 3359079)) (node (node (lf 47832447000599) (lf 136354072559706) (lf 47832447000599) (lf 47832447000599)) (lf 125907571875973) (lf 132507192090799) (lf 12214919222)) (node (node (lf 10805829787) (lf 6272631650169745866760) (lf 10805829787) (lf 10805829787)) (lf 13960249484) (lf 206716307161176) (lf 10200973336))) (node (node (node (lf 4630585349) (lf 17046683692) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458380) (lf 882806691967041556) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 16711884953) (lf 3391797)) (node (node (lf 2214731789) (lf 1144024264971190336) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 93469628776486) (lf 16711622839) (lf 16711622839)) (lf 15369781444) (lf 3391859)) (node (node (lf 18143619768329) (lf 139654620758136) (lf 18143619768329) (lf 18143619768329)) (lf 8486466154191170060422) (lf 9372022478413690945710) (lf 117656804573248)) (node (node (lf 10805780625) (lf 8191237149027105013768) (lf 10805780625) (lf 10805780625)) (lf 16040714443) (lf 140204243140798) (lf 3490021404))) (node (node (node (lf 188423) (lf 126450682822708) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 828750302432985110) (lf 11745452199) (lf 11745452199)) (lf 52232909938767) (lf 3522881)) (node (node (lf 11879587985) (lf 1144040757645852736) (lf 11879587985) (lf 11879587985)) (node (lf 69823216672815) (lf 882809992917844030) (lf 69823216672815) (lf 69823216672815)) (lf 1108016365720617126) (lf 3408255)) (node (node (lf 119307817394325) (lf 5460866824533992112136) (lf 119307817394325) (lf 119307817394325)) (lf 12101460473106039078920) (lf 811059) (lf 15301640199)) (node (node (lf 1351717) (lf 7305604284502109274124) (lf 1351717) (lf 1351717)) (lf 16174948497) (lf 3227913) (lf 900819985864507420))) (node (node (node (lf 106507) (lf 1080983764853276724) (lf 106507) (lf 106507)) (node (lf 16174686353) (lf 108861718052886) (lf 16174686353) (lf 16174686353)) (lf 122610245099679) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 8855473093253559795784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570601027) (lf 118760409858116) (lf 5570601027) (lf 5570601027)) (lf 69826572574827) (lf 1105948)) (node (node (lf 15944730714125) (lf 81372987424776) (lf 15944730714125) (lf 15944730714125)) (lf 12175328513094792527882) (lf 8523800663) (lf 17046757502)) (node (node (lf 10847144912193109417990) (lf 7010555458514021908492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 981902380672499858) (lf 3277079) (lf 16643981340)))) (node (node (node (node (lf 1597573) (lf 139646432968748) (lf 1597573) (lf 1597573)) (node (lf 101166882259080) (lf 7674566191972782178324) (lf 101166882259080) (lf 101166882259080)) (lf 9076798001593970114710) (lf 3326247)) (node (node (lf 1302673) (lf 136351656640566) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 108862389141536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15369789635) (lf 3359083)) (node (node (lf 84023517546408279848181766) (lf 131956697071716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 47833655337027) (lf 140203907735727) (lf 981884780365135883)) (node (node (lf 10671579287) (lf 7231871349203642138632) (lf 10671579287) (lf 10671579287)) (lf 7449747535) (lf 16712122584) (lf 1026904284635594776))) (node (node (node (lf 4630814725) (lf 1144031961552699436) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 999900282278887444) (lf 3288719399) (lf 3288719399)) (lf 6376087627) (lf 3359031)) (node (node (lf 3288473609) (lf 15435874368) (lf 3288473609) (lf 3288473609)) (node (lf 1564843) (lf 114360350015526) (lf 1564843) (lf 1564843)) (lf 15369535652) (lf 3375481)) (node (node (lf 48930482233365) (lf 8855464095949909688410) (lf 48930482233365) (lf 48930482233365)) (lf 44535120453701) (lf 202317723713584) (lf 131950724382784)) (node (node (lf 2886000675) (lf 114358336749576) (lf 2886000675) (lf 2886000675)) (lf 1712209) (lf 3227907) (lf 119852807585820))) (node (node (node (lf 1237127) (lf 14362001460) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 90170020102166) (lf 16040583343) (lf 16040583343)) (lf 69825364418591) (lf 3227975)) (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (node (lf 12819292319) (lf 13154844740) (lf 12819292319) (lf 12819292319)) (lf 1630363545428901930) (lf 3539327)) (node (node (lf 119307817394313) (lf 6124949611188743929864) (lf 119307817394313) (lf 119307817394313)) (lf 119311039013061) (lf 2023635) (lf 15436144742)) (node (node (lf 55528894341157) (lf 7305631306099873546252) (lf 55528894341157) (lf 55528894341157)) (lf 16174948497) (lf 3244301) (lf 117653516058652))) (node (node (node (lf 1155211) (lf 900819985864589366) (lf 1155211) (lf 1155211)) (node (lf 3557187619) (lf 122055857782806) (lf 3557187619) (lf 3557187619)) (lf 14967054497) (lf 3391835)) (node (node (lf 29139004497941) (lf 9372026963314640552008) (lf 29139004497941) (lf 29139004497941)) (node (lf 14161584323) (lf 114362497499206) (lf 14161584323) (lf 14161584323)) (lf 69826572574799) (lf 109955994976263)) (node (node (lf 2214830093) (lf 82472499068936) (lf 2214830093) (lf 2214830093)) (lf 15772246211) (lf 7986667575) (lf 1117010364392734806)) (node (node (lf 15503646887) (lf 107761535320076) (lf 15503646887) (lf 15503646887)) (lf 48934106488855) (lf 3424537) (lf 1035947767908483100)))) (node (node (node (node (lf 1597579) (lf 1144024264971190316) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 6493992585651732906004) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 66526426882073) (lf 3375405)) (node (node (lf 1302663) (lf 8412697182392592056374) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 828755800930730020) (lf 105015642742935) (lf 105015642742935)) (lf 15504007331) (lf 3539307)) (node (node (lf 7895918115861830975622) (lf 131956831289446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 56630687883331) (lf 140203773485231) (lf 1144014369366392843)) (node (node (lf 14966579351) (lf 7231916385199915925512) (lf 14966579351) (lf 14966579351)) (lf 6375989319) (lf 2089087) (lf 119856968712216))) (node (node (node (lf 13221568645) (lf 100059853537332) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 104463537258516) (lf 7449468971) (lf 7449468971)) (lf 122610245066907) (lf 3244351)) (node (node (lf 5436219409) (lf 17046683712) (lf 5436219409) (lf 5436219409)) (node (lf 12819194011) (lf 828759099868315690) (lf 12819194011) (lf 12819194011)) (lf 13208400242012121219142) (lf 3473785)) (node (node (lf 10330573015638421438472) (lf 9150621013826612281444) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 44535120453641) (lf 16175186128) (lf 981894678989979720)) (node (node (lf 11476967587) (lf 130851011411976) (lf 11476967587) (lf 11476967587)) (lf 1513271052884099088) (lf 3326211) (lf 100059182432284))) (node (node (node (lf 40133852274697) (lf 15704342580) (lf 40133852274697) (lf 40133852274697)) (node (lf 62126769446959) (lf 855785094336987158) (lf 62126769446959) (lf 62126769446959)) (lf 14967070927) (lf 3490121)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833775) (lf 13960151120) (lf 140200551833775) (lf 140200551833775)) (lf 131407411962027) (lf 126452897726475)) (node (node (lf 7969714099905612644488) (lf 8190984947447971807240) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 972891882211819716) (lf 1728691) (lf 15704342539)) (node (node (lf 15369281669) (lf 87970325725196) (lf 15369281669) (lf 15369281669)) (lf 5839151123) (lf 3260687) (lf 13422362652))) (node (node (node (lf 1155085) (lf 1026920777310011446) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 87971265249306) (lf 12282388643) (lf 12282388643)) (lf 122060287901856) (lf 3318163)) (node (node (lf 83572884127876) (lf 128657222615126) (lf 83572884127876) (lf 83572884127876)) (node (lf 15235342531) (lf 114362765934666) (lf 15235342531) (lf 15235342531)) (lf 61030076833839) (lf 125351036813319)) (node (node (lf 2214846487) (lf 6272613635771236352008) (lf 2214846487) (lf 2214846487)) (lf 14027415749) (lf 16712130743) (lf 1053967664244621323)) (node (node (lf 12416508069) (lf 828744804740546580) (lf 12416508069) (lf 12416508069)) (lf 103367511432038939215151174) (lf 3178785) (lf 426028))))))
set_option maxRecDepth 524288 in
private def p18345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6845944b87893613a2191c2eb06452e1628680a88c0306ac04085d50c012dae17c83129653095c5944b69892a13a25b3c49b09992d865c381aa96630ec419542a985520182366c3a506551b26143862f0c920b920e1c115038616e2363c66316d51b1607d85e78bce16e235ec2f306651ad60e081e08b9f173c03146b38792151a358c5cf00c11ab65b380608d57193c17342f985f20bdc2b040db80c22d9c06d46a98b06119c2d546a185261a7631b862c855317342ea808085430a842ac82a88233063408c469780a22d8232bc0510cad1a560bf86a888231044209469384822e92002c17f00091a3e1a38b3080c701340314061809a01820f5c05103d5020e037808282c301c40b0436f80ea0dba191c053064507be02881ee822b013c08a4117809e045a089c04f02250db603a836c810301bc040421f80e6087a345c6bd0d611a2635e86928ce71af4339465b8d7a196a31dc6bd0c7517de35e85f68d071af434446218d9218822dbc6b50b6d182635a86088bcb1ad42f246638d8a2da22d9c6c50b65194636286628c9f194432746358ca218d232fc6830cbd1a06355869c8cff1aac34a465d8d56197233ec6ab0d15177636685dc8cf71b3434b46798d9a1a3a322c6450d0119ae322866a8cab191432a460b8cfe182a2dfc6a10b7d0f8e35083e28cdb1a8433e46058d4218122dac6c70b69154e35985528bbb1ab42a9444b8cf6112a2dfc67908950f8e33683e2801b16fc00645bb8b7600322dcc5b9001916de2db800c8b6b16d400645b38b6600320c2c0510bb9036e06d804f03092dfe0c98b8c839701ec0e5424f80f6093a0fdc05903f5088e03d8222865b016c196411d80ae0472091c0570245049602b812480d70154035408780ee021a090c0570241047e02b811e81db01e4076416980f205a2197c05b065d0cc602d83308657016c1954b2f8af6165a587c2fb165d0d6e01f835a8d5f016458746258942009a2f8c6ab0c49113e05b8b7e8287015c0c88143023910a6214857d0b2d04662278b850232114c2f8861505a9113e228844f0d5e0b52199c05b0665190e1f284468c7f142c2d846158cfe190a308c6110d6a18fa2efc00d172618521acc03f06b107b602881ec8123177c0484baf81a62eb61d380a8975709b405445e78d42179a5b8c6510c9e0ba25b7c2ad05452d7e25f85d10d21195e5b780908bbb08f45af45d981222dc408a4007812217642ee86c50d6a172c32b800706450df603e837c9753199c1de4ba78796151a5d2c18700e22e92003c00700c5000e1478002974b036c1478b8497470f3c05445e38bc602425d0c0910bb21b142e5806296d317640484b6196c207b2357cba10121174636486af0aa5002e026802d00c1001609780b5046e000e02680030cfe18540f5800b000a2da2001c04d0ba217c40014b6f96de07ba5d0c5df0c831a843204b6d801a02445b685b48c3b19fc30e4b9f849a14ba329c6b50ca5196632286588bb7176c0484b2381220ef459185d8973b093429f4b9b97320ba210ec07304392dee03b80c516f52e6635d864a972f217c5cac7a501ee1faa5c9c67f0b751b562b285908cef1b2433b46bb8d7a1aea2f0c5e1012119d633a86830da92d5e094828896a32d4414346cb8d9a1b2c5ab4b91875202a25bcc0c116f12e3e02b819d053a04725c6c155171703240d84b898d6a18425c3c6030b9f1ad42e74b7f80a22dfa5c2c04f01222dc408c4b8385ea0e3a5c0cb510b212dfe015806096a72d4c2c845d58d8e1752313c62704d52df658c868496f701040434b6f96de18425bcc0770072021a5bbc5dd0121000e030800302252dd61d180a896e72dc4048462b8c5602422f6c6b50bd92dc62f68b6f8d6a1772315c5df0386044a2dec5bd0c5517a636285e88d53013c01680b5025e018404886a90b9506160c281128c1b1b1430645fb8d8e17ea5b6c6c70bb52dae2ff81aa8bdf17bc350861296d3044c0308b678bd21b142e54b2d80fa2cb25b2c5bd0c292d8e36786998d921a625b0c615012216f42f04b5f836e07aa134c2690c4f024431386a98d8a17622e1c5c30d512d762b285c90b492d6e1db8386963b159458e463d878e14fa2e3c5110b5907262e3863c838f071c0e485608b9317243654b5982360a9a5abc5650b4d2d562c98b5385122d4635c862f8d9218ba2e0c6bb0b82192c17245c98b921adc2c94b4f8ae60c741ff4b4d8aca164a5a5c5710b4d2d2632386378d9a18da318c63105ce17043254b478d961b343164b4584ea0a225a1c10f05291ac635885528bf315e42d645c58b8a17e25a0c5c10c760a52337c6cd0cdd2cfe35e86308397072c1288222967b043c2004b3b84ce06a4174424f849e088a59cc379070d2cde2d185350d961b343514b358ae20b241494b3380fa0eac17d837c96630cf44d941c38d4217ba0e0c1c103861582208c5870822016c1d5832c965f016c1d5832a965b0eb41be4b2b8a7e151c1268b29876a02a21adc0c900aa055c1ad806a964f10ac2ce4b25819e09c2591c6c50ccd105620a855708210d6602a80cd06b201aa590c59109522c7e35c86878d921a1a1e2c3c507a602a258ec5910b4a2c6e35b8b198d9a1b2a58bc569083e164a076c0ed02d12c562b585929627164c2a582869623098c29d4b0f838a093c0fd4b0d84c608b21a4c31d0691) (ReplayFast.packedGroup 6 0x1d2422e84149493025400780868c0305cc300465f8b1e197c1a54a4580b601544d989b1066e26da511c47b1319045e08b80551356292408b8a2294830cdc4d84a2380aa32dc4b74117822e3312002c28f0009283e09782a996c2018208bc33f0676045c576833b022e0aa4524833b022e11ec507812f1529283e08b805b1952292408b833b0dc6054c52049d788b219142f942a980ae29b208bc9d7149232dc6598cc5073e292402c804b199633341fe8c9f148e288c1bf838508f629144e28a1b00ea02b409782a9022e283c15c8a3e999b015c5034ccb998a015419f896e998b016c6628a42999306cc0f54cc593ae32dc5244cc189e612fa648c4f3059230ca154c12f0551275e02d8c9113ae28c2648ccb31492015c51c8a6707fa32442138748996b25a4518833f14650aa605a82a89957016c02a89b294930154655896f195632d41a08a48995732cc02d8cc5195611346604cc5889a33046504af980aa2c0c662434595d20d1457c4aef86760d045774b0386822c0a663c05513712c0e19f8b028007000c55a4cc199821202662c9b900aa0cf44db4cc38d961b52660c14d19210ce619c89b2997f015419cc339136132f62b58b81168932ee02a89b6990b16146424cb9867e2b6a659c9d7196532de0a98c90868f2bdc1a38af8996732cc65ac05b148532ce64f833f06822924523847514950aa60b682a8837706ec0dc85dc9963163c657c5dd0d6d32b624984b08cbf197c36040038482000a267c62f0515132e2678555099532ae570834115b532a656b833b15b529e61c289f493af00640078104939f273c53c816f13ad273e0b9816b139d329e2b285a2994b0de42714117851e090408b4669836619a2651c09f003205a24bcc62f050d259624484a6929f25444b3894f02da25924a8c95112a605bc4bc495182e605ac4a84ca180aa26aa64fc05512dd327602b805512ed326e02a898c9927015c02a8c928d9309d43644c9997fe302a64bc5790b2d2cde2b684f3166d324e5278c9312d2015c02a8c95825225ca649c057149e01544c14c918032003c07f4a4f949e04bc09a89fe949f284c0958a4e991f04ac5314c8d95762c2e57d84bd16150a9e02c80570afe09f41534c8b85922d2c644c2e5190f193c36b4c6598ca1b8a642c05900ae0b6413e82aa990715e4640c2b30b3131fe24984cc98fb15e42cc4669846e1a5a2e7c1b3048607b2060c3bd0b9e19a201cc039018201aa329c39106da0c1c329866498f7146c24d84c698f316142d64c778606158263acbe30b2931c6638856b174a0b6444a4c73884611f414c83c498e315a44804c6f97060e2a636c36b09a531ae42d87e718d303dc3d04c6787961212632c6ef01ee1c1a631c51118c316042d54c5f8b1615822cdc57f055e166a62ec48b094d105e1f2844116e6105a62dc54b0b2131661bc838c98af124c2574c558b16103a629c48b0d0a19ec269430f89da1234269430986120c3c0134c5185920b9a5c3c07d00f62e1a341c6830d4d313e24584a917ff2ffc346407780fa01dc1c54c4d80fa01ec2aa84e88b8f16042e34c4b858616b24f3c22b13cd312603e80790889311e2bd85989873109461c4c4596321692621c07d00f62da403b801f00220e341c583c7062531062548c3f8cfa18ca553c27501ee0a224f7c229044a27ba4f1c9e3044e2a9a61ec07d00ee0f2c1c54c3b891612a2379c07d00f2118422246e78de61b9c07b870a968715dc5a14b4196821b42321c07d00f2190a61cc57d0b3527460b9816b13a130de34586d093b705bc4ed43ff8a9215341ff45b380a206cc2d9439b80ea0e6c3314c35848206345bb40b1816202ec4a94c338ada1692618c193015130be0678195015130b65198343145d30ae1d98330807b00f403546cb8d961ada614cb1f0b210a6602b82988957122c2554b6b80922daa613c55b099930965ea84d4984714dc610c5c30d7d307e5f18b14983b15f460e48a389121234451429980b61052148c2910a960a6260ec4250b2d306e01a80fa98330a140134c178b6a17322ecc04f0bb13056064815700d5304e2c485609823065c0728124981f101c601c3b106612dce1d58c02822f05fc5b98116981b2cfc3254c0b891212a2604c4c1180f19e4342410787ca110a080c10700260402602c4ef0b49300e17d832c98031a0c34d4bff8c6a0a1a5fec1a309012fee1bc8bc297f30f442424bf784ea0b2414a461f8cf6187a5fac379088d135e27784d697e712542714bf186f211025f7c499004d2fb618284a697d7126424b802697c311845f04be98aae11025f3c07500e6135a5f2c51701512f8e5cc82e6845f098c1174be186f22f762228bdd08812f7e12b852897bb155c5edc2b90b5d2f660df822297af01d40398bd297ab1aec34d43a7874e2e8a5e9c48b09b12f4603b80c301512f3e179835306552e0e5c1837c975b06540688bac979b126c2714bcb849a14f41d48528828703940a140ed887e03b25e4c42d08fd2f1e2b081c1004e125c0f04bc583120a3c0894bc387ca11742204bc18b96018a5b3c52d16ce14aa312c4a30c492efe1258270977b119c23e4bbb832606c25dcc2ff05fa15825dbc3a506590d561aa8330976b14542d54bb38b960e543314bb180ae06740544ba58b06119c2d74b93892a12ba5c6cb6503090aa601482a89653)) (q (ReplayFast.packedGroup 6 0xc663cf84490f090c5e19f8cce85e30aa447884ed11e90aa627984ef11d90a6614c89b70d1e26e214ccb03068d093e0d9824103d507b624f8026806b159401a41c585e61b320afc1c5049d0466250837709c5045e0ce82e2822706f40fd40b38a4a029c29340ad8912302c2798c088117010c043404b802e0caa00dccaf0b21002e02b839b0016006c64e834114e5006e005839b022e006c025847508f6015c04580ad030629da056c05714a1022e23d805714a20cec02b808b14da015c1c289cc811704d405a802b02e60aa2025c05700aa002c4bb401b801632741cd800b00ae0cfc538400b8736002c19d833f00362bb408c847b022e002c095839b067600ac00d811901ae11d454a80b506320a62005c119022e002c094804b076e022a025ca450037006c08c81170096002c095808a811f110c1be408b80aa288c4db404b822e04a4005c00b0dc500d62e485a28037045c01a812900161b6405e817f07360cfc00d805900aa022c4b0899b070626d402589a1011e00cc1048992809704a411b804a811f0e6c1788055067e01644cd8117025205fc05e800b0db2035c00d89a10412264c2d985ff011d022e01886008107183c0f640358736002c19f809f012a06c464d400b806a046408b839b0036002c0458083076e29241c5404b817a05fc06b804b02be023e0ba81aa811b17042ca408382b2049c02c8055009602340418999011e2622041c08d02b2049c041803100b20154056897d016305fc0578600815b01fc02a804b011e26044c380b1046e0e6417880ad031611d44c540ad8096023c018807f00de035c02a862b015a0a3c2ea8cb7130a02044bf82bf12a1023e018806f01ae05fc057808f193d02360ac812701ae016402a8cbb070a25744a9895700ea0e64041895b046e173c1fe847512bd020e1e580828117046401a837f0016006c0ac8127022e035c1cd805900aa012c1c1844f011602344cc898902fe05cc0578cb3011f175c2ea85ed015a045404783170225023608b80310016046400d8159024e02cc64d817f0c01022e00583f6806b002c08c801b022e0e6c046831b0bbe049c0ac845b1936035c23a85eb05d600d40bf805507021734045839f0c02257a2e6c05900aa012c2e689950226256a2e6c17f01ae016402a80bb0c02255c2e6895e8bd705fc02c8055132e267c4d7823701760ff41cf85d88bbf29241c645cf82fe02ec2ec45cd83160ff405d82370bb1116e227807500aa0e044da444f80de0fde02a8960815b17ac05685da8637002c522415f8c0617fc2f68663015b0c6c08a408d8016006c1cd8117148a0154041853d137e016402d84cb00aa035c02c804b0412266c4d88993097a0bac01a81b30dbe177c2e7408381420254138400b8232006c0ac839b067602340af800b070a2a52005c15f0232006c0ac80591512057c1cd81170056046400d80d701060564093804b13be02b40058209150d020e0af808d0232006c0ac839b022e020c05680b713a9020e0ac812701ae2a3422785cb0bd21ac4041847513b9020e22785cd0baa00ac04180d7089e172c2f48bc50b9a17540158081044e05bc53f8a93057e2a2a0afc08d07360cec08b811902fe02d4015812701ae11d418c860102be1ac44fe429982fe035c14c85ed0c0606ac0b989f6863302d41c286ad05331ac4578415f816a1ab2046c39b022e04640af801a801701bc0d9808d00160c5c60b408d836601bc056800b0b9617a430685b3022a0c6404681ec82bf056419f8095001e2a645078173010e27ea08cc39b15f2045c08c805501e2015c0af8c6483cb05cc0b589d282330e6c0f28117025611e414c81190dd20ff43054119822e11e414c81a3073607941a0812b01ae006c025860b03160e7c1fe86b107ee1b7439785f30c8a165422c845b0d86193c17382e905920b2c05b81188c170e6c1a08b0887ef0ff430541e587362be408b8cc707360fdc0f2847905321bd45b084490ee5182e159877683cb04b41fb80f100b6015c02a815f0dd2105422e8cbf070a328c02a89510dc1006e08b805500360794305812b025a26a2305c1e50736015c02a8973068229920f2c11701e2006c64980550736015c0f28973067e11ec64741e58036045c0958ca08037015400d89aa822700c403780d702fe327c05785d70ba617b42db866303ca044a00dc39b00b60cfc00d80ad195229e456f436f8c16076a00dc117005601841cd833f022e00ac050805b00b2015c025801b0b9617343288ca91562299c56f80d706fe2b741cc82f106de32dc268822315891ac60c583fd02290e6e02d8adb0d6232ac02d8ccb15962ecc66986b1022e32ac4fc812b016e016c02c804b068e0dfc55a8af5046e113c2e5847915f6062c1cd4bb3822e32ac358847b176533560c581129767056466589f902561b6423b812b00b601640258ab515ee2b2c57d82370172113c0c58bb299a71ac4655805b068a11ec6674cd184c60ba2667cae906862bda666c2090961332e02d80a119960d1c1e58b249997027c04a815903611ac6358805b152d283e0bf80b50056283a662c17f016a283a358c6b102fe27e602b805b14dd1ac66558117026a02d401589f90d62180a4fcccab022e04d405a81ab00b6045c524817313f1327e0b98c9e996f01cc0db85b4996700c464fc0af01012d8620c805b00ae) (ReplayFast.packedGroup 6 0x30942c84b9d8ad6159c4484b9b861a12ba5b8c32b09952dbe24684ed09a907d626684c703ea14aa141c28318312d8e24c81cc90f715ac2b4887a96c3098c1724b558aca2d525a8c4ef194d2c860ff8598962716240fb8493099127562c489d4961332242d24b0398461b5257cc4f30a692bd626684c915df0ecc19546df8dbe188a546cb7906c50d7e1db835e9517075c2b28a8a8ce318bc33846c984c6075c3644a8b8daa25e659086b90a9e25e2522c54b17fd18c607b81a70c6124fe246893e93f71a6c34484be935f2c7c2c7498b8932077425844ab951612aa4c0c0bb0cd118ae22487ea820b04143154837889221622e0c5c10b21202e275878d84b2150a3aec27d05811a7e16486c88cf730a462e462b8796120c4c5837d1706005c1c2461f89f615b42d145ff84ea32c2227c1f7089d0f264058837021e1e320deca7f1301041603e837506e226240de89fb0a2e1a7c56e83c90c56041403e85ff0e5219ea2ffc9870bfe01f42ea80a9079e187c2e6868d0a8e0b0c0e782590d91187e241847d035e10c22c9c31d0836164a2ffc07d0e1e19ea1e4c1bd15ba1a7c4fd851706e201f41e4875d0cf50f2656e89fb0a2e13ac4c38c6306e201f41b583c90b9a0ae422183d9135e09d452286530baa02a41e7861f122612342ff4a45904a209c24585ff8aea17fa4d7c07d06d62024447870f1746187a1e4c07d06d629144d78a8d07920f3c2ea80a895bb059416e8a958886155c2d74a8d8c3e244c54689188c3f122c0eb84d31802187a546c48d09a61a6c35d8b15083211f24d7c825105a209c24589af17aa134a522c8971012223c448848b03ae291234fc1bd13f6145c2758c6306e201f41b5885f10ba1234269869b0d76318c42e8707135e218c34f85cc8b272a342c94a938cf21ada546c6bf150f19fc25f41058b062f6c0824a7d83ae122453bcc41133d29262448a458ace2c822ffc5ff09a527f613a85750bb927ee2d885ab0aae0ae4221469f85ba19ee05483cf0bd709bc2a341bd931217ac33d87f10faa06f43f783cb08fa120c20c81a313f906f6377837106ea01f453e868d0d3e1a3429f854714fe2dec297838f092615ec1888027037a070426683e5179d19ee2f5836b07961ed43f587c513f61f9a2f5c98906e201f433d862b079611f42418a4914ee17ac21881ad00fa1754543469f86fe12bc2ad855d0aaa077c5e3468d896e12c41888bee8cf70dac1e5847d090619ec217868d1096203c45a89fb11711a360d1868d0d3e291454989fb172a18c454649fb83ae27ea549cc690c62276c4474a4583461e1c07b863113b6202234fc929105e246c3d581d701ee2a2c30f468d90be219442d848b13b614fc42184eb09a62d8c4a8467b879611f420c848306d619ec425880f116a075c52288b88cf7068c5498a950cf627f4493467b83461a7c4fe891903ae122c30f86850d1a19ec32784d309d6255e4ab85428d3f1a7c4124a9590be1a7c42d4a9390ca24a4417891b125e075c30f868d0cfa18d435f8b12951b276c4494a8b987e0a2a543c0a914ff2e742a34a7d965e165c2aa84af06fe29e629f8b9f0a8d17ae2f585470886155c2ad8ccd0b3129de083842702ca06c2524c0cf0a8d18ae18683c9071e12bc5bc855d0c56016c186838f095e12dc2ad855500822f1a522c3cb06d627ee24589fa9447028c0d8469f89161a7a4bec97d162927ee4fd861e941f09bc05449fd8aca164c361864f05d209642a3469f834614fc2a384eb04b21a7a30fc48b09560c141c7853f0a8e01fc275825909a6187c11949fb8d0a19ec26984eb0a7d27e6606828a93ef0f2c24149ef879611f24f1c3cb0a7d277e1378baa93bb161c192840e93b715fc157859893ab07dc5b749d38af216aa4e6c9a1105926be2b385908d3f1a7c26949a183ae267e13a828686030c0463b499983ae0a2a4cbc48d09f6134a4cac599040615024c9c3af0151113e2c4844e93170ebc29f4631859218c2461c56911851a7e5b8869e93130fb40b38442930f0b644c2c5850b5d26061d7852e8d571aac36b497f911a0b24488497d84ea2d42267c4cf0b25258605282e292bf0b2460f495d8046005c081495784b20ba24a9cb9b0b2525462b882c90b4923ce23e83b70a69006e246856700350c0e18182f5095d0e062b38381061d23be37a86018c021b42476c30d18ad1dde0cb80e502d118c63188b448e731ae42c8472f8d321a9429a46f58ada13cc2d146e18dc22492374c57b098d1b86279891c8dbf2cfc14546dd89de13ec47746d989de13ec48f44cf899e1ae2142c027050a1b361f485608d972d1460682e88d6313b449146ad8d96164a347c31d097d0aa615488f28ca70f1c215847c8ca30c3425a464589de2d72315c3c90c170c341b146018d761b522ffc68b0d3517ce2798c328bd711f4241842f031e06c22efc18f0151135e5ea84d68bab002c39c45cd8af216ba2e4c2510a55030605c80c08a4f15b466042ed85da194a292c9ef13c5137e0288c34862f0edc18b44a180a232da1a2caef068911b61648b4a81db066c07641cb89be072a203c3b1080e2f3a22dc1d70461113e13e82a287ef0acc2ce439b8856165a1ccc01300460c4a1c2c0c3010d0e065ea8592868f15742664341892a12c218dc3af04a21384294410588da041a022c045020907960f289db14f9))) (q (q (ReplayFast.packedGroup 6 0x4bc39e8209155a00b406d473d8a8e0a3c1018ab688e71cf4239440d8a7e14240d08003081a1d0c576833b136d1d0e19f8a40881b151c29f85090342000c1068adf066e2b5a14cc2990b3906866078c03081a165a001c7230a7e143453f85470e8626cc667801f0006283a00fc011003e06e4189400395ee1d0c4d980b90a8e05f40cf81a1032a29bc5728a97025e2b6c10180028e87151c1068ada8e7f13841c5473d8a8e1c8c231826f16551c8e005873d0796151c4fe874304b21c8c64589db0e191cf61e5873d0b2e10bc226809f012a06c4241473d889a30744fe855717e2002c3a1873d08a21cfa4fecc970a16274c23a853e938701f403d84e8888f01f403d80790582157c22341e583ca270a4e7cc2108d927061148227143d26460958a2c92b70f6c4fe4959939e27024aac95913222554112895a9323089c1148990933b082c25843478ab20d1a4c7c07b00f20b643ae42a38b1207dc266855d054525664ac898f045626724d7c9af18b934ce1b8845f088106e603d807d16d103d613c80f5051106ce0d981b9050d2e062b58b81133d34c62a782869a5f0e4c1de40c1872a0302696c56b17c51ea643187a901ee1fba28bc5170a812e8e5d1853e8a27144c2a04d2b835e1212694c58905552b565588a67051e2b525cfc48d09da2e7a693c5810936146427282b70b5934960fb8519093616042644c4b85ca13ac6254d2383ae1522366c6cd004d2e8e1da8ba29a4314644e94975809a25d268fc277051125d6027805312e910062b784010b4d038e27784d481c3038407184429a3b0f2c1c34d1b8a122f3268cc24103dd339e2ab8ce68bc7060405e85e29a2f0e941984c878c7619cc14a8551080530866438c50941311f40688480938328244e049c3938628340b68a18941328540b68a088a77308429d4d15948e0cfc5214a4b8cd60ef2522ca4b07fa290a0b4c43302d10d461a881c4847b0dac2204197833e048a041c23d0105039607281968667048c0908097002601aa17dc3ab05f60cca250c04f00a20a5a041c4a1010517b62f685b707ba04520a0c4610885037e0a080df024125e60ce81228a9325e42a48a4492f325e42c84d1380920782688c49d064e1332687c56709f6168a61bcc370b4d1a0e29a8683094d343624d84c899130e540c68c889a170b0c0f182a29a1319fc3694d07831a0b3c1344b7d8be62df46054269817e0e54134472f8e5e134a682c04919dd1a762b8869c968315c45a08b4a96eb063c03c80d116e92e860268ba09a0712542724d018a161392031c0b700c507a60f484c099ff0cec5764c219842164267ec12905cd33ee24a8b9a99f304ac094898c978300b42d98bc099ef016c02c80570b122a7c2ae82aa815b15b405642b18afe0ac267ac5790b56095c2e64c95807601aa5f2c46b09052f8e5f18590976f14545f24ba3849a30ba532c461090526a651a89a9025629925acc07900fa111a4dcc34513712b065b98bb7070d0a9615281ff05551b3644186cc8533083414c454584da144c2a24abf86222e8a24cc58903ee2bd213fc49903ba07c413f81cc954312640ee81f103992a7e2c484cc949f09f45ac43e78b160f9a297c52f0a85091e28782470a8527a622e81069307293c4c18c9512d1279e55f89e7153d14962928ac113d208ac5504cef80fa33ba665c88318bf0f9462f4b7199962dc2123c247049a13920cbc197023d33ce02484ae99e3065c072811c99df0bd4013411581ae0452239c09708e533b6151814905552fde2b88bf68d3b267c34e8bf68d9b162c366488384fe220a297c099013614ba441c281004d220644184fb1101337666e88bc99d7162c1f482810ac133a61ed8451169d2d662c58b5899cf157c1514ca785020a8a300c601194d339648287ab083a238a671c8b1115210743c943b187620d9a670c901083e1e9a66fc7ab083e241266ec8b1083e1e4a66dc79f083e23e25c1cb83071533661648b1c99af23fc20f87a499a7208420d8818999b237420d88fe9997161c2644cc799261212660c099012e0b8a65fc2f3065d32ee24584d2967b114459e45c784960b8a1d3cc630b8e32ec16d83a69977318c28885c708d2151416d8a0e996f0b241724cb389de308c5a64b3d87b62cf22edc5b504c2176a347c4ed0d1d32ae2b882c9195532c62bf839a80d30f1c034842d06d132be2b784010b4532ae2778ca984c62c225c1c3ad1705328e1648ca18d56254264fc57b073511ce04d8472993b10ac64b4c9b878e0d9a649c3cd078202a2522ca45095107b624e81ec83e7127c0f9467580d2084a200c6750801323e3008b508d5b15943564c89847202fc1344c778ad215ac44d4c6985c6095c12984ca8bff1884324439d8ad617fa1b6c39d06d92c7e2c78b1f1875311662286a28ce30a243388400989f0244336845885630ac42cc4c4188da2d1c4cf4c3f804a00841f74c358916135236fc1d70dbe08c2614c275184b075c6274c1f84c62c4460ccc0d05c9305e31785f498270ebc180837c981b170c3264c0981d20482600c5810b592d6e1b58b5a87cf0f9c2b04bff89de2c0a5f7c36b060a0e1a5edc4ef12a1239e2b688e697ab098c29b46798cf21a8a12dc26104b602425e3c4ef0ae2168a0f9c1f3099912ce24984b2978b13bc29a4bb3807e08425d5c49318252e8e0ef84b6973f) (ReplayFast.packedGroup 6 0x49c2ea83350e52016c02c805700aa006400780a10e0e040c36d81331306068c23d842302721d2458b86b90d8618bc32782e705860a843878b45021e0b1c07c8a6112e629641c9847281431da41538b270142027c63e82e300161c3402c805715a90c5e652855b17e104fe09f89b719fe2bda09fc3170e8626ca05bc1a912a602dc09f44f1943e25e42e643b9821e1a720b7c4f1077214d20b6c2d90e6105ae0b5816f02da285a0b5c9c502d6276203cc0790bbd089611289e08d9b0f9c36643db87b622ca62ac56107d70fb41f5802695372a6c54b84bd151131360a28412988b12140ca847c986316bc2408ae708f92e7e2c886b90d322cf411284d49637159c5cf49919322268a237cb15163625420b1c16308de041a613c3e5082527063c8888b083e225a4a3c9c11389018601580b5026a01824a1c943128d308e1e58c218a8e0e2c0628c188d571aac2f94c198716022c1c34c1786f22f32529ca5305cd303e15787d2979311244374bb988fa121422681a3139d2e661738b990da92ed63d587f101ee2192438c8710f990516240814503222ec24d4c44911651e7e4d4879e90e311244384bb1941206c42404ba38892243a5d0ca1b19f229425c8c45d13dd2b9e0688ae6956f15b455b453d81a614f25c2c5871a2100b61ae802c969315a42c94add88e22b724ebc9d70229071658781c507152d1e08982148313013c0c485e08eeb15542ae87748d7b0f1c186838687ab13ac58942938c760a4a1dac2c316850da62bd8cad03fe31fa1b3c3d505630da435e8366824b124c63f84c704aa0ed208fc11f0562049259ecc230b210ed61da852a967313cc58e4b218af6124c6568b2115e92c0e2798ca293d713cc2b689ea87ef10bc1fb4ae787521cf256dc9f70796041468e838b15af010c1c24ac3884e10524a6c0c51705252e1898043071525160eb8c989287250c4a284fb1291250e27784f31285251e4a3894d09da252a55bc48d09f61302356c18303021ab2556c3d108612aa624486f51a12149a274c4e909c62a8e128852c93d7311429a468389e61a0a4e4cba30a8d0a664f5829913912a66156810094c713cc2f98d0909812976087829694ab043c3d641cd84420732129c57f0b3106de12981fa810706dc041481b8892206a529cb490525293e2798b029483075c343862f1a6212a2516c9ad0ab62fd2511c62509d1287e2048196941f03dc3ea40c7892a26b432b8c59037e010406345218b0211a429085aa93fb0c3425b429f875a0a7a023c04712ba0c4a4f5c07f0532294c1158a5c844f01fc11389e691cb2ee419548c18132288a44dc021004a1a34189487d8fd21e8c07b885c906316042d74473848211ca3b9c2ad0ee51eb607b813b182e2d123bacbb9065d1dce0fb8a4e82a3128c4d6402d82a200b2398c50b0b59145e13685168e33267c5a389508e2b143c5c2440f834e31d20cec40f033a1aa42b4856b1136158c16c85ac8a2307dc265419d833a103e2b28910833b27ac288819d18e10c9660c8536853f0bd41be419d8a42148c2b585630f5a0a7c38c871518ee22242338ba5064a108c20a840f033a2ec41f483c513fa047214fc7ad0e62119c5d288d70ac60c94211841518aa0a7c613473189d6148c29087ad0e6215a447282d90ad2158c2d7846b0ee620c42ca4773883215a43b98775078a02a424281af19b51cc62b488c10ad6119c5d2887d05c21cc463988aa93fb06bc5e449f188ce261a3d6c8b30a42148c27585690ac627c42d78ba508d61dcc3ba80a91062165420c84210f5a06bc66348318d7e170c29b8263106127c62b582d9111927ae2b3890893cb1fb407b886093531f9407b8858932701f402c825513251b2e36589f113ca08944f549a7878e0e3a09cca63146604ac4d34133935204cc4ff813912e504ce099812d12d11a0e2448682939713b429a49c789d6340a184c22106122e4a4d6c37909d1031e0438099018e2ce4111498d871a031c04348e7872a0634331473d84ae30c2391c1270202260a11dc0bb04751b2e3658ac304522aa2365c22b044e2a8a29ec24d0a7a09c2349c3731799183630681ea8ce70bcc195423b84762dda32bc495096917ae06985ea82bf057c16045eb849a2e42286c01700d511ce05c8ba0881b067c08f41138226085a14cc299045208944e54299938e089c52a428f8f0e1ed407b87fe834311a45da40db8af6032e2848d0c807f06b4240402d819a3252001c3cb0e4614fc2868a7f0a8e000c2cb8c4d185e1212001c0030a7e142428684eb0a8e29fc3918419183a10bc01f802d11aa276c3cd844d0b461b44339873b110e2cf446b8463141d00fe4fe88e2805b15bc473401f81ee1b2a001c53f0a1206842a38299081a000c065803f085e01aa001c0db003e14fc28481a1000600b419f8976803f151c29f850903420a64206801f0a1a29fc39189fd033e102423980a881b71c8c29f85470a120684001840d003e00b419f80db135a09bc59440db8a7e14240d08003005a0cfc2a380db051e266c10189aa81b714fc28481a1000600b419f89ab0e4614fc2868a7f0a8e14240d08003081a007c617802d067e26340bf80bd072609bc1018b2b1336066c4bd824100e21a4c18e8656805b1c8c29f850d14fe151c206801f185e26dc54c80b515be17ac5958b29033e066c5738a71150a)) (q (ReplayFast.packedGroup 6 0x18bc2c9840f10b631ac5a2440f8ad6163c35b86370d721a64317868707e2317461d85c50f1e1f140d3840f12be10e22e2c9a1047d164e45a880f1342212a21cc2c3174a219211fc03717ae122c2b58275168a074c1ce84a105de03642dd85b90c3a0f8c21c8cbb17a608fc10e44ff83460f1c23f400f801e224c2c682b509fe331a27ec843111e0626691880882e3123400c84ed1032164c410400f8b1a33bc27f888b0ad2213427e85950d86193c36085c50d7e170c33f86b90c5e13fc44a879110861c4459d81710fa2224407b81a7081e0c8400780191636347c10e813b0c3a0622124c24903f5213627e84ff0b1a0ad45708aad0b2a1b0c32787910a8e096417481a70fa113fe27f879d09fe2c5435c862f10ae2a9c3f144ff8b1a0ad458a86b90c5e13fc3c3878f133e348c0e789fd0f411f5e45b88bb012a22a227ec4fd10f11e5611182c089fb21ec2c786b90c5e163415a84fd0f2613fe0878a67024230444bc80e7164a0b0227ec795109a2a9c3eb4321891a13f419084be83d3123427f81e896bb05d46684b258242048c01080a304452b9e2c18c7285af0b5c57343c58b060f1244dc01d11351a365f8868c857b156415e4a9187960e3a540c24b1649001e02980068bdb03742f649f58aee321a184c07b0611089e12c82269137005444d40958ae602520b8c58d056a040467b8a39172e23b42ca86b90d0e163415a8101147231ac61d8b5d0b1a0ad40808a390f8a05d40bc8171152227d466d8a8099ef1634677c2b5198d336e4608a51031e235a667c793084222a2665caf315fa0cec4df42bd8abe0af40a04cc788622b8264dc3cb187a1b6a649cc9311c5325621087aa9927106c4824c858fc6112447c4c7f911a11243e84c4b8d86193c35f85c304c6312c5ea4a598fe2296441743db87b622c2237c4ef08dd31b62c08c6c98f713ec2374c77821e2fda639c423078931b629184c898cb160418f4bdf974a2f7c354421586ba0852546c38f05f62a32631c3af1831316622689ce857b118415e85ae98ab15942d24c3185923012617c1011389309e0e78cac983f18b431b8b349447288c1424c0d883623ea5fec4eb13c52fc624b8a22978315840748bc097d7019c1584be9965a16aa5e8ca5108fd288e18584ae807f00fc2348a2285e7124c63f82f315e92f361eb85469587046c5614bc185b20a925dbc30d00d12ece1f58440976332b4259c98b03be009a11ec997089a08f2092c4b306821214241840702490f3e24a8cea87870f3c1e180a885c31614170846b0b5d2ebe4f18baf184506f64f183cb037a308a5d7c4eb18d92eb62758c7896eb241c22487e696bb31ac0eb828e810b0e2c220808507d5252e1e5894b1a3925364a68ba696572ff4173404980922eca594c62904d52a0e0d7873c878b119c511403f885a00fc1e28a82901725444058cb69037206c3d9441588ba309a208c44d13dd0c9e20a8411064e2dca58bc4ef19752bc624d89ac95d701e447143ab8a3631ec1d58bcc95cf09f40cf819b02be0aaa3d6c1a70f5900fe235803e8f1b27643c64a839a5602a2535cadd08c22ec2511ca230b5529660d38cd094ab0edc60f47cf8f9e112444441918322048a528c09b014a06c202bc57700ad1cc62bc8a2313a51b6e4f789c909090e9e631846b074d18fe0d38a5480f31cc43ef86db08c218fc56d400b801601e2522c00b18a90fae00583ea9447002c61846cd80161b3250bc00b15cd272600589c893bf002c4ef4a158016288a184c00b0611226e005889a83db002c0f6471580161c52508c00b1a0917ae00585ea8e7b002c39e49f980162faa142c00b050927860058b7493b3002c5db49c7801633ba4c1c00b19950e9e00583a692e7002c64948838016220a141c00b05051a36005868c92cf002c61748d780162f423b7c00b17591da60058b288eaf002c5d7474980162caa054c00b01510f1600583c4804f002c01347438d321a42398c8d911521ca43988c830f351cc63ef88df034e215407b881903ae27e4668472991c2215469188188e1f11844c34671801615e423384250ce11c365f481328c7f142c230813309ba18fc2ab8d01057e0502176c2ed0a691c1e1bc84448ddf2914503429d853a25e2371c7df0db7112446b468f9832021c00b8b2c8ce330c4354462595e22bac21d8a828bbf02141c545d58d4a2f5226ec4610ab6155422084dd0265105e0058624863f002c23086f3186204ca12fc3fd189d04ce23085aa82170b6c28f85ac820733446068bd481ff08644e340b78862160c0838cf1082d028628c8c60813f11842404095891a1a3a02dc12f1535016607b8b5280af043c13a867080ab073c1a0401989da2f52007c25f0271002e2ea810308461bbc09986e30baa040c04f8095026606c4215872900ae069c3b4874914a21ca458b86c10b8a02843ab85670db604cc00c800f01fe027c04a81b102061064005805b00b20154085870718ca133c05b89671422285418f8bc0814302842ea447384ea15c416489510d9e1b44651862f0c762d5c14a40a18142040c2158768814311cc64281330142163415a447380b2016c26584eb020610643948473058633dc3b7846f0e1d11ce02c805b099613ac081841916ba1dba153c10f14d504e62b384ed1679028605086e30267175421681038baa016c02a8c9a8143) (ReplayFast.packedGroup 6 0x3334493432198a630ea014c02b00522712178c2f106410ce61a2833886db07fc57a4361935632e456f43218dba23da168cba30fdd0aa615488f48237162c213811b08290b3e48684490fd90876549859083d30f1c36d41ad891a13ec30f83f5097d05be41b87c4827326a43ea412d8d0e1a6462e8bef197504462b284ef173d00661e58b8313dd003e00780191125003e00c800f022204b42138c7f08ba2f0c321837506d60f144c488991762159439c8699132e2242096c019025a003c27f8110825b21e44458895101215a41318139167a170444884eb09de0b0c60088988223006427e405984aa16b200cc0190ad6217c2c8827516a61b0c3278059022220a43f58b5d1249044600c81110ec20df400741118032217c48a8d231051016645c8019801e006402c812d024e109c2b585910d86193c35b8b190d7218bc0b78bdb035a044441785e310c905be1f887ed0ece0f140b741ad8b060f1462586fc82df15ac2c886c30c9e1adc31b8b190d7218bc3b2892d10c20b2465b8b9912a22fdc28180f50a02173a02cc019001e04b402c8427176e0fc439683c50ad6164435b8b190d7e170c3ea872b0e4e22ec45f88a909de2f1c602816f167a14d416882cf089202fc627412d8032003c2138c6707962e444f781af0d1e2e0a088c7ed17b61fc200cc00f025a0064088836102e3215420d885682230064096856b0b721644361864f0d6e2c6435c862f001e2e045a281cf02222edc00d817102ea334466941718fc6106c3ef41118832319c61e83cb13fa068c0d681af10160ba43c68c928037240420d88de803304b42dc800f003613fc00c401b825a16e4007821d06c22e040e78cad0ad6164435c862f168a1b0c32786bf0b86006c0b887e916ba209a00dc56b0b221ae43178b45170200cc35b863704ea128435f867f0fda24043b2891f105603d40ba8111064207a400d81d112a60f742ed4361885a23b418686bd078e269c17d8b7906c108762c9812d8b72003c10e812d0ad6164420c86c30c9e1adc58c8857083621543e28449078e21641b6886117b62194230847c86db10644f7880b08c22192096c419024e04b411f856b0b221ae43178b450d86193c35b8b1906da0f1c3a98bf9101631140d181af123627644ab423f981a236210ec5b9001e087442d856b0b221b0c32786b716321ae44d78305047e00662b585910d7e170c430846f10ca1ffc00c8c4b0b02217211fc6990ad60f2c68e880b06d632ec275854304b2254c0d187c510ca11245328858843b049c10e856b0b221ae43178b450d86193c11f836d922e1f9c5ae8824847f15ac2c886c30c9e1adc58c83cb10161f9c48d844915b61184483421d8ad6164435c862f168a2e0401986b70c6e09d42508699091626bc5eb85c51852074c1ce80f5089205d411f83dd18ea16dc16286190cca087461a836d17a517162b58b1f135e00dc2c886b90d322f5c24586b70c6e18bc13a8b4503a60e7425085c507ba0f7c36245e797921f2a088c2c702220a522dcc5b900b2003c2b585910d7218bc5db85e710f632b22f3c56b0b221afc33f87d7116116e602c8593801e13fe61e837d97e2308c4f18ba7075e277c1be81ad08c627da21bc2fb06c110462308c6080b315ac02c859086cf026c1b34307929a1d2202cc6b90c5e164a007c059112601643d28307001e108402c8419117223743b08ae712520b24661844d09fe34b2183c00f083e23fc02cc30700b21e42183c059001e10642c68421138221e4443871318fe0f1422e83e51132277444886d50d6e2c6435c869909f6265c30f8b1d06d610dc5e1897e80b3003c20c856b00b20c1c2c886b716320c6453587ab0d8210442364059801e016418343e394b224b2183c00f0ad610642c68ccf19ba1cb42c883070d7222d434c83c50d7a23b445f836b132e22da183c80f1852212a096c56b0b221ae43178b45170200cc35b863704ea128434c848b17ae19ec0e985e70ba203d422482ef0b7200341f1865508360c1a02cc41f00b215ac2c886c30c9e106409687c50e16069c1e28c5110c904b620f80590ad6164435b86370d7218bc20c827516a62a9c09686e717ee0f143f840598ad6215c3f1827500b11b063d58c310f4d179e01985910d721a642458bd70cf6074c2e880d905de179c60d45e399a205d45a244398e82292c2f1440f965a0412092ca0f0f25003e092800f1125058e12c8ba6801f103c092800f18fe0f943218bc306ea058c2c38493195a15840ef828282c704940b184390b2a1afc2e188911012006444a4439824a21e20b1c00f081e262c1e58c3d157e308c5d389e317e229fc13783af004e02a40b1837c881f049427e41fd89de32cc3228b51191214d2092c56b024a163c35c862f10be2e545a24125881e15ac007858d056a163c35f86c30b86193c4af84390d82124c2c38101147225e41478bd519a2098c58884eb03462b1c17283b709920b0c0fe8ba502491b062b5858f0d7e170c51186c108de1c42511c6a917be026c1d48c628873163415a840f001e262c21c84930b0e32b40ef810114721b9c51144398b1a0ad40808a3910fa12342b5843892f327943d3495f8ad6163c35c862f0f26212c55387d490f7073c4cf884a909b2d5c5fb4711905e006449146c1925a31ec48f44398b1e1ae434c8bae881f15ac007858f0d72)))) (q (q (q (ReplayFast.packedGroup 6 0xdc41ac837f096612d21b8c04115ae12d21acc6f308c20e3c18881f103ba2d8a183c46117c227dc29442f380f6103a14dc395047202fc347426f8cf214d20dec509100500f61ac803d096d066e14d8120832b214c43e831d0f39059618e80de82a333cc25840a587ae276204bc0a5079605445328be513ee30f404b830682a3054465683cb012e05941b88abf010d05960a880a5079627dc04b8cad07160eb453c4151814a27dc1e5809702a201ec5c1415187962dec2a340a582a211ec2a380cf012e11dc052415193de11e461e89c8820b07fc17940a5820a306204bc3cb0a8e02940678495079606e42578abf0a7e0c2c3488c210326063c04b40a5892a0f2c0dc89f7174e12bc55f853f04de0c2c34887690336308404bc4e10381023e052809701460654005808e818b0314108400595962ad45378a9715ca00144d9407b80f606f41bc85e3145a0544273837b02ca143c38a83c30bbd06f60de8c2286e3031429741bd820a0dc403e81bd08c6147c4ef8512837b04141b8807d037a11c428b851e80f7308c1bc837100f6041423189df174d24fe0628bcc925f063416948f78f5230ba46eca4318562932461c0f710850da624984af179e0da210ec3ed081907862b3821d09810096012801703c1229e1648b0888df33c40cb8c0908850e46230813304ae16ba0a5c56708dd03f603a8391164500ee01d814b01f921ee13a8c1f168921d62ba82c909e62c22438cc271701132626484cd07661722346cbf109661a3228fc9df0a3d08f611e8d0e90a71e6c3ef80f710a91a3e4738ba886f7059c1bd465398d606243d4446f8aea15b4453432f91ce199a06fc28d021e049c19a80df0a1a32fc1978d170046048423740df824e29bc0c880df06662a5c521813513650ac660e842b0ca60f1c158412b825608ae115868e8a072bf42818b06906f043c5a18b410c7611343258b2a803f069c00f45d594821752405c1cf1701200e24d8d1b161e1ba2035c3f507fa29ca008c01100d520062c886d50ace23c206bc0d719a9070614182c081d715840e080eb14211fae11b8cc88faf324c49747d598060cc468b8bd08f9b069c581416b929e05ac19f89588a1b0cc4197809b0a1916ae6018c2b0b551f2e010801303c11f065198a2f066e28c2296c52d13a505ae0b58a7b02d6274450547b18ada298a2c7c5850b1d1ebe60182fb065e0bf4220461185f6345c65f83868b1f0c7c16f8a64861b23b41864385892a0a4a186c3c70d7a0c34546421b956e2dbc10d861103090e062c786bf0b860e0210dcb6f04360b4a020c04107091e362498bf109311dd624a8ca48ecf1dd465f84ae8ec30c2c18888828ea70f2c63746918e2a14fa115c9c5128e08ac512437381360dcc1e08c1883f7075c0fd46658d2219920e2cb0f038a0e323a4c56511850b8613e81cc85bf0b842c282de825b13bc096470b96b234cc054437786ee009a375c4e9105d046608c84e50442009a2f3cae5097a2aca1b2c50913c50626007818917c217b218bcbe1001d06263a4800f03120c5c691882f001e1d240c483170ad6164469186c30c9e32f41b2817518a2203a1b2cd230ad61644361864f0d6e18dc58c86eb0f610c5e2b585910d86193c385831710ea214c40185910d7e170c35c868717aa1d4c58884eb06f20edc6528365070d0c5e2b585910d86193c35b8b190bce1124425846d196e2544226826309d60c5c40045e790a211b44a8844d09d60c5c2f3470b8f821f343e58cb704c61eba0c4c18910851bae3de86eb0f76324438544fd92a213f423647539a4621c23a4c749001d142e285863c8e9317b41bc8c228bdb17b40b7416d8b0a05b23a0c84b0e73348c407470b970209d466c8bf7196e0b242368b3509ee062c4c08d2c8ceb07dc33a46e789e62d222f6cd230c3d024e02785ec810b024c04242ed85da32ea274cd2310c907c64e38bb2839b07c40e6429386f23294274829307523062370c91f12020c7446f46dd968a31fa077c221057603bc01346db992a238a36cc18b13ad1b1609f836300f1071e61f81c68a3f0f0c2a343e98b0a339c1f482aa85bf11d44b982df0b5d147628f851d01511b062308a6502b211f2358c31109690ec65df85b085630ec4158452d99ea14a2035c09300d50d861b0807883f70c7429641b79206248418e88e0807f10b401f405983f606dc02c440b832616ba1f4c3e908162e3c2d7468f928e2872065c58903ee032a1b2c48717d90ce61b2833900f1178e2f189c286f7009c1bd8a14815b2df468580ac8703272c5ad83808ccb1224260465589e62f52321c427078904b629a83b70259187e3da84491045178e2ad8b58886f10dc1c345db8a16278a098c13105cd173e68a896e89fb11342758316853304bc18c412b853204ac4aa412f825e13f44b745c59856345c29f45b9961e34722d2cc45036212120f4cc3d03d1029e05389608a5b122425f8c070951085e10b86d90dc10a4e04c809b0a5909c61268270849315c42d282930da1085e49686b11251084e10b8249042516de051809704e1164e65d893f09a5140e19b8af28a03264452f44ff887626d2097cba1026a04bc5034339867226e2237c46f12ed13f667c897688df29c41a18a6c882b2c3c6158bf287132c3c1c442f1961e04fa154c2f105510e7618982f507150df62628c2a868b) (ReplayFast.packedGroup 6 0x30e0e780ee806f1b5435b8b190d7e170c33f86b90d321a1c2b483350866106433d8c3b018600dc0f4815b09de0bb20adc1cf19c203bc48f4157866a001420c890511fe055c0f4890082af1d2c3a380b682ab11ac2058be482a7276405485ad0496150a0a7c2750d422d120a6cc3b03ae1e3a0a0c0ab0be504ce0028318816f1b542778bff0d7e2c7430082390b8602dc29a412b821e281204fc509013d047664f82b082270bdc18940ff91da1e32077c2ad0ce9039e25182e081c3039c0cd40db8a361a4a068c74501a1034e14180ee818715b40d6408d8abe0fa2033cc4903e1018e0338366805f15ac16485c0804f221c46c89db011a00bc39d88e106220c2c13e809711be1b8c06189f91762009c4c18aa111aa0864069806281871b8c13e816707da27a45d588d501a6238a031c0c311e900be46c8887011a036c24b802f096e2afc179806316f60e32031c98d0a8d00be46c888701b612dc249808d01660aa44ed802f15c60824566402f81660aa446f8ae3041607fc070880115e626fc55e86b9005e018c11b862f0b9606cc30640e1915a098c40e40db895e2362046c9db11c206e424a827d011a23542c583cf07ce12cc0e6865706220a12046c09711be0fc42b4878d0b221afc36185c30c9e034c3a288af103e1f5c588826319a22f540468397048a0342069c5690b221adc58c86bf0b86206446d86f509e617cc5278af908aa2f5411c8265077a1c94390832e81a302f421c40c3963623c2060c6d50d7e170c2798b1d11de293c14d8af8816f02fc1ca868e8157122427986cf0da21b4c34386890b86259429383370a6902962ba84f3008902862788a60813f15ec4ca80da812b15ec1d58368808b0b24654403b8b221ae435f86210b8600b658680ff17a900a601481d704c608cc0168179051500b6317864902ee3342014c1d70c4617c459f864d16ba0a2a003c9650d0e1a943428b1909e617cc34186f51922341c29b4005800a11840508007130e003a003c007000a118441882b90281001e01d83e5005a001c00284110a4611844188c650a421bcc56e80a912e6299454188d701921ea42188a3712d228cc19a8029018100ee00384610076261c15a403b800a104429186f300761b02016c101000a31940a7802c80772b744b9400793b60014632846108220284217842b0de614842918add0152001c01d85811062285c46b80c9057a19c447280ab09e207cc4c4868d044601e409f8b6b008a1b2c3c3404582560a3c2e7403b800a00b6208852315ba1bcc4b98a64800f033c0698a64800b001c01d800508c2001c53280450a5a1bcc67a85cd12e60664383400581c2001c5328045000a028c183400581c2001c53286f3014a1bcc070800714ca027c05b842d0c861ebc0168461018603442ab85850b5211040a08c11012a056c1e6800481a31bcc0038a65072225ca061c00714ca01142aa84dd01a100161b585eb0c8613ac28e899306fe003c1088921095e073c03c80c3000a0c8418e8930812b0dac32184eb02ba033428e899306fe003c257807915aa025205bc0070de6163c070800714ca027c23082b5023a095405b835d0a7a044a08ec2b501c2001c5328045005a027c230811d014602dc1e883570a522e4c3298a38823b03840038a650de617ac15a800714ca027c2308215016d038623080070b6204cc2ab81410332299437982db12e5011623083a307521c32016cbe1000e299423089f7078203442ab8141005a0ae42d8402d800e299423089f707820f1c296809f0de60b7c01680e117960c1c12a80b702a60112068c3910a5204ca01dc46113ed001e003846101c200ec56e811d0aae11040a080d1020211f4504814d13c20b6c2d8824d13260116022820e81a30344003411d800e0c7c068c14f020102ae23086f30e6200fe2178100800f1c3c03d83590de6118401f85cd0b5e16c45d2855709d611040a0836b1822063c003851d132602ac06883b7001e248456a800f11262294451872e81a30dfc23d85cd174a0bec15a81550671030e4a4885f107a25042ea88d2815711842e685b10b5e155c0a0818f0de61474007844113262e94608836b09d611f40558079012a2b540ac82b4812b248444988a5113a02543a185928157118423e85af0aae05040c7842d0361001e01f8ba508c216bc2ab8141182216c4220831b05f617341ac8271015606bc06880c901860ad41b083350ca627145198a27145225a44ff8a37146201bc1ca823503160ff4003403f84e211840c9803f0132026c05581af01a203240618989023a055c5f0852c82af0dd4099855702820afc35484610266155c22082fb12ea0ad4219831711ee1ea40378a33144e28a44ff8a37146228ec1cb82350316097a01fc19306b21bcc23083710e7a095c50b85a9076611f40d8803f0d82055c1b0437183260b6c1b8427188c209c21b8c1330aae1c2a126c0cf08c216bc2d88557049a11041d7837086b3118404b835904e3033c13883b086b311845ee846106b204cc2d885570aaa05041bd83ad05b627843608b46875b055c23e837f095d0dee23083590b62064c5c5846106b216c4099855702820dec16d89e086f711841ac89d308fa1aa417d860b016d0d6604b83af06b20dd65f0852886e31bcc230800b0e7a2a521acc3910aaa156412a809706361bcc23083751312)) (q (ReplayFast.packedGroup 6 0x6401b80cb1269006604080190182165420c849b0a122e1c1e589ef18ce036c2a0824712cd00662ca841902da0f2c4f78b910032319c62284650a8a235a0b6c081018316442b386d5124502062ca84190102119c4f7408182da00da03ec1cf0182188c03e8227043208c403f8585092a06e40ef80810966220c5e040818b0a09f418082f9071901f60e780c10c461a9c01681b9030a0864116823104ba099403f807d076e02042598303071502060e780c10da20f3c3a485910d7218bc143828b0a9e09dc0bc8031010101f60ef81dd039e0304353853509d62c4c5f9807d01821a9c1e787490b221ae4317828b02f21f6c57c87dc81030f3c3a485910d7e19fc03f828d076e14cc04085d70ba62e240f584c10e7e2c4c467873518aa07ec3004185839e030431186a7005a06e41468d0316d213ac29b825d04ca0c0c25983cf0e92164435c862f050e0a2c13b8185046205e401880810bae2e240f58ac503fe2aba0c2c1cf0182188c353802d16d2340c27583030a6e09740dc84d1039e0304368828d09660f3c3a485910d721afc317867f050e153c13b821f0c32186c5c48641030a13041148c55125e1802114c0ff119d089e0e780c10d4e340c2758bd516d2161424a81b903ba077c2578a110502291409c40c1967e1aec62d828680db01b406041c380da070a0fec06d03f9085603686c6841f01b411d41fb80da239a0fcc06d189d024e036809283e301b45b641e980da09a20e6c06d04b506ce0368668835f01b42d941ad80da137a0cdc06d0bb10036036800c833301b42da409180da02420bdc06d0cc505de0368b7682e701b42f0415d80da16ea0adc06d0d2d055e0368626825b01b434a40fd8ae607ea077c1d714ed03b60d083cb187a2e9c0aa89de815f244405780ed01de24f464e88de81df244405780ed012e01e464e82d081db03bc03c80ed0a16003c2c282d9131e31e44c2851505ae277c35940ef812e0b3a076c86f1072348c49b40e9868219442ae8555092e1af46098be8815f244407680e911d6231c0578cfb11da24ec49084ed124224ec24680ef0d32134c1b586bc81df20ec131864905ca0b0c5d2830c815f03b441d88c704c61df442c893903ae03bc450827513421b244a286330c5e0b0c16382c5124217c434085c30c9208cc66880af180213ac28c85391276122c07e84d281df0b6463c883b09d61752074c91110b2208c691812d02ae13ac07480ef118903a64fe81490b0a09f416c82a501d21ddc16040e9839609442b08bd901d20c220abc15705b231e20abcd23001e13440a488c5113e01b42b582631a461de45c085c1197a164459e853b03a2091416386b90d860e5c310864f19a202f42f0861d043e08bc0b987f4829333ec007412d9156098c03c885901de13ac09685910b821b0c161864f18f233444448cbd02ea1f82096c56b0ace222458988e881df098c0ce8b3c81db3274371408d880a302203ac9e7044e08a45524073829233c2038c551080101be4cd89b3097a26fa003c00700db03bc03786b900e216442b3875900da3494077806f0d720232038c06f0d7203bc038806f0d7203bc03986d50e3d01ce002871708921bb2038c56b0b2101be03886210e5601bc03986fb045e025c3b240718c4201bc03987510df6116c384406d80e203bc3af8bd70d361aec36a806d0ee101c63af807101de01d434d86bb011b1b543b8407580e203bc00780750eb202340968be707aa1e02046c765012e1d4203ac07500e603b2038c08d00e21d6403686b90d321884077872b00de01cc0ab822f16361c020abc09700ea01cc3c180ed891a1362046c0710eb201b435c869901de003c03a80730efe123416c8bad09b501c603686b901de003c0ab80710efe0b640ad407181de003c0ae827d175605dc03880ed04fa16140af822305560234010840d106101c6077800f04fa2eac1ec867700e201d40bd844d087e10f40ad877a82f703bc4c2800e81db09f416080ed106105de24981f918d9055e0ab815d81de0b64007415781de003c0ab82ad0545056e34c8be709d630020abc0ef02ae00dc077800f0b0a01d40028c011666131413e8ced1601055e07789f1001d01b60778595006e106403683c4825b03bc03a807309ae1b52077c72b0df61dac07783f70dc903be38486f10ed601c40378073034e03dc07786df02f617f459f8aa7025a276c04b871a825b276c38e40ef80de01cc11785ff19a101f603e837681c306440cb8480816f3024070856080d31e4446187d0806f00dc0778c85083e15a420d83190dc602dc33d830500d103be01b8c85006e107c20d86e316ea2edc18c40b78c56242a01bc58d006e0d1401b80b701de1b5435c86bf0b8601ec096801a81df001464940b7806e0014649823f012e006c27784190daa180435f844d0b8623ca01bc1570ad2001420c803719be24a400788bf0b221ae435f86870b8602dc48d867b18760c140e780ef000a0f1c0ad8a9116f210da0adc9290e2224b205bc699012e1af4476892d06d60c3c491403782ae00dc0ad8335083205740bb87510e9e02dc0f4891682ef0cd404b88ed123e1d543ac80b682bb13ec24685690daa180435f83f5150d056e19a89150eb61d7c04b88ed124a030448e403782ae0cd40c480370eb61d7c66b815b123a030403d892482b70624061854910bd) (ReplayFast.packedGroup 6 0x43c0504079800e006c48c8c1d017e223c00d8919193a01e464187a110b623ec20e810f0f5a1f9a05fc01b13b6246200dc01b012e02fa065c61f02de348c5ba401b801a006c16c85ad09d6006435f85c3000a001c060844910462f5448640c18f6a2f543f640bf800a2dd400d80190d720014041c16f1482187a00dc189000a2dd404b8005059e003c693800f092a310c0068b9d0036195c358830b050615841ec85910d7218bc04b8189001e0014006808302de31fc0658c4b168a09d401987b5104e1be42e880f50922123c1b7815c80372e7404b800f000a073c0658082801b15e406080bf012e15e42b185550b02164435f865d0d7218bc35b85850106003c00285830aae032c0e780e90cae1054182800d18fe05bc371801b121202e622487e88037073c32b86b10b221b0c32786b70c6e1afc2e186b90c5e09d42508b450066187c078830b03722d846688bd51622060416281a309d613d41db83bb090a13945f9811902ee10c406982bb070603542f28127028e05ac07d400d8cde2404430891f112a1d8c415801b121a1fb437088df12b607440ea834907fe03d432f848f072a02e41df866b0019032e2c886b90d7e18842e180cb170231fa065c7ff005a2182060c00505a102fe2bc8581017e2484002890f0b0a225c2c1890310c62464244895b0c5a273205fc0050b0a06245ba4059838e016203ac9e700ea08944f6409f8326171a033c98900cd01ae4b8896b0b4225b202bc95108da0e8416482750c9e18d40e482e505ce267c59a80bb030606ca003c00713b6015c45a880f117a348c425405780ae22dc003872d092603fc13e8ceb07ce2ec202bc09f117601ac2758057116a13b445c8775027101ae003806b13b622f2040c0bf072a05ca035c06b117e001c146809f11761c9c0608b1d0d7e170c40788ef031a293c57c823904ca0e5404082d280af212c02b87391179015e02b88bf000e032c27582d90bf1032e02b88bf1096001c16c880f0196251452081e30a961992065c057117e001c2c285cd000e0abc2cd82a1194e067c204811e80af001c04f88bb015622f42bf8057073622a205bc56d09e6122433e867f18161fac26040ab89e6167c244828d018207844778a4f14922c7435f87eb0cfe170c5c4852715f20e4c05f81ac80af027c45d84f30b3e122400387270156050442586f5031a015c45e80c103c2293c54586bf0482170c0f48af880af027c45d84f3000e212c2cd8425116203f4407400780ae22dc04188bd000e22a443c884b07ee30743c98101024a22c401b8a388107003c0c488b5092a027c02b806b052604e2035c0050271015e02b88bd00d6212c02b88bd10e221e202bc87900ae22d442582750106032c45c4083983a22c443c83f70f26043c2bd8599000e015c24d80b7109622d440781d714ae00941b6405780ae307406d8b2e80af027c45d880f10f2212c13a84b9000e22e402b88bf0ae213bc60e88b107ee1e4c671810f01ca168c65786cf0da215341ee83df0c5e1a6431d80e3133e0a5c0ea808281cb015c45f8c1d11621cb42268451116626243464057909615ec6418c97183a10643c988791162001409283db00ad036e04a8c46800f036c45e8007073615545cd40db8292001e00388bd00d7062445a4007800e327c45b4007800e327445f4007800e3074458400790f2212c13a809f117613cc45a84890aea0fc41fb8793021e10ac0038aa916be0f6c1f9846f14e5001e393809f117621e445a884b07e209d418a894501c2001c035830506be2cda04fc097116a203c42581d701b622f404f88b713b621e44d086330cfa302a06dc7411169027e04f88bd012e22d4425872d101e2a2c1d388be813f027c45c884b13b621e413a8097116a032e612880e80af09d45a280570c5a113431b83b50b5d00de1f881648027162406d803703ee275406581451a521d7403d80050992156c24f81cb0886088c28883c7081a026400980870b4a0d4c4d34037806e0adc578403785b20b0c07f80190d86193c35c803700f60394414882f0c8a20aa06dc0db15e20adc0a2c37903ee275469480cb17ea087422240db8b1a03fc03d81f700321ae421984b90d86193c146803701b627542278d29019610c43ae8161028a00143098ab91a3203920a2c1010866051420680210026088c04c88c1010e07942df41618202006435c862f051a0a3c51e8a21141a34640c387ff0c1e0a242fd827902c1036e07f80370b1a07dc00c86b909721b0c32782c305b205b41568a990862039414780db1441039601b80e482db0b6416180ff006e07dc00c86b909721b0c3278ab101b603960728b6102da2904425416d919a191446440e590c2348c48b40db80a20064361864f0d6e2c6435f85c3051a036c1728c75017608dc0f78b890c5209ac4178b1d0d5a13dc10740db902a205c0fe8812819707dc4ea80e51a51030e48584ef121900662ca8019018200dc69285910032159c2b488fc818300642c885690daa21a42ca86d50032337c64985910ad2159c49a80c11266030c2a440c18b2a1b5400c8c930b22159c2b488ed1269006600c85950daa030441787730db623b4274891a817b06041cb80bd05aa020630a81728033165420c80190dfa0f1200ccba50586164400c8c710b2a10641e28bbd14aa1cb200cc0810b2a16442b385690daa))) (q (q (ReplayFast.packedGroup 6 0xdcc07f8aa280b3088413f4035801e12540a8804902de2fec3ba80c719f613ac0b8806d006a077422680668093006c432404788ba108c23e404180321adc33786bf0cfe0a3420d831d169e12fc2618403048607ac2f780d6807f073c01d4037888200ba009c01b0bda004c0c480190d721a64343827d1786317c1b5848700f62fec2548037007e1ef43dc8b170f7500fe0c480190d722904430885f0222219201bc0370312006435c8687007e1e1c0a687a4807f062400c86b9000e1b0c3278699034e0ba401f804110562904430404184c62c5c414403f83120064361864f07c5004e009818900321ae403d8082806f129401f801300f6032a009c18904fa129401b80411a46218406580ab00262172020c189006e09f4252882b0156032c0098826807f0624252811b019500de00d86ea804b06d40f84011802200dc04c803f01160e2c01f8037004a00142bc810b053d00fe64b80110856009c212838f070e2de41784037992e10bc01f8011085601dc012846b08d202a4212800513b613c423b8037007201941ce838e807f325c0128477002210ac212842f000a31f44ed84f1006e00e41058341170500de0808298804b00440128037096e0e3c0208482806f009464b842f084a276c4e984eb002210ac24181a306b6025c013830b02022c843b385cf12f201a443e828f0206049445880370f1d00962bc80ed18fa276c67a89d30af216bc0088c970856009c212842f000a0094023848302aa2a041ad803f03fe0df402c889b0b9e14846908223051e235c365403f8092084408986b4804b325c4e980110856009c2128579007e2de409f85ab15de131400b8025018a021a01fcc97002210ac212838918fa15e42d780110d8a2dfc2414011802200fc64b40118af2325c23a85af08f610942178c7d053a004409780af192d004664b842f0af211d42d789d3075233d42158011019a0b7405440af885e04ca056c57714b9028624a81b9135a0aec0df83eb17e901f64be889480db01b41a0800e80db062402bc057111d00de19a85790b560c7401b80a080bb02ec0fc404b99f6009a017c02f05a20fdc0258318805f032c017809702de243402e882300fa0d0202ec1390032006c4888097121a1afc2e180c317aa187a017c139015a025c00d891118fe0b3c01782630c3d012e05b805d009602bc01389070e9a025c476890d00da242205bc16f00ba012c0578a8b10450176003805d111a276c487405d816e01740d3804b004e243c64f80af0c620b2406940b780ba069c48780b70096009c21580af10de32c41e8884518b211f205bc04b015e0174487863113b6223202ec90f009602bc01387c70fb21edc02e87f9012e32c421487f50fa6036c3f9405d809602bc0138c9f0fee15b43ec84f304c6229c65887d2809705bc09387e50f3e0174182804b0842006c4888b55169a153c35c86c30d0e193c00381a7094e241c04b890d19a2208a025c04b05a1017602582d10842006c4888b4d0d720174520882280bb1084093879f033a133c0e78907012e32b432b890b121a0e04484404b983a012c02e87f3083a0cd409380b70faa1fdc18e8ad901be303a05bc04b165d0176093810110b203dc0258007034e307447c841d146a2864157819102562232025c04b0272069c3f2404b884a321409384250202216405b804b08320abc02e85f50276043c63f405d816e18bc36e404b866a284c528847b00ba25a41ad8c1500961f0202ec33500ba30b43398cb481a71aac43640d18176055a05bc0f70fc902b60c4890680af0a340c488b500ae0a340c4801b1235015e146800f031215ac05685910d6e1b0c58c80570f92112427e886a815b0b2459c856b19862f8c22681a313ee0a340c487fb10c205d465e40458176060c0ab40278fbe001c06889db015a009c068857b10aa011446c80b70c6232043cd40b78f9e201c01480d2815b009c575804581a215ec2cc8c1d195a041462b402791b6011401388e2808b00143714027804e01143fe4027804e09d402280ad101a237c1648c910d561b3c317828902ea1eca013c045015a237c013880c815b01ec40d40278b3e13cc01380ad00a202dc16682cb01c6326460582770d0a1a1c0f58b190d4a2d9437a8535010214da071c0e305960b34028848909e615b40ec81d3049e183c30b8b890cb205dc13385370d4a1a9c35186870d122c644b285270dea0bac191819907f209e434540e3891213cc2b680e3155212fc1ca826e81c70e4c1cf8b36816f12242798c330d560c944f586d10da602ec05b86890c2e149c3358d2e815b122427980450ada1ec426082cb0cfe1a2436986a70dea14d429b839504ce0ef433386f703f501162cf804501ca237c27980e301d2038c07288df008a21dc13e80d10afe167c01382af03ae02b2074c5d5004d038e02280e31081039602280d113b601ec3e7404581ca011446c8a7d1091039605288df17fa011446c848901de03441fb879b1946069c3e140458ada025c46f84f3008a22a2071c9db01a1036e0eb83b881ab0b2441b40d380f6237a068c0d10e522362068c8e101a2215414684a50036009a068c097000e237c06988e1110e006c131856b0b222cf429d86c3072e193c6688b61196e0b1406840d391c2001c443856b11be006c2c886b70d862c643fe881f017f324402b40a1851a) (ReplayFast.packedGroup 6 0x1204ec4250009026e2bf8004813315f400240958af60012046c5990009022e2158004810f0acc0024081803e1f4203fc01f0f0901ce50f8191090501b660e800480c7001c16488428027001415782b300e6287c0094037803e1f12016cc39000900a61298004803f001401a802d000e0044011889910ca00a44968037164e0acc3d5801f04c620ba01bc0050022219444c83f707e2001c3d58ce50c7d00a600280230022219401a8899005a0fc400383f700c61eac01f863e804700141fb8005006a00b41f880070046327c031807f0052210c3c787cd10b900a60028035005a0fc4011806300fe0e6c2aa8c9f164e001c01b863100da001c01a899d111e00a4404406d823a0012032c0050856327c04d83d317d500de3c880370f45018e002842b193e018c1e885a48047040401a802d000e008c04b808100ca1e443d0878703ae1c64036869e80cb00d401683f1000e18c407b89e300ca30ac448803d1485019600281bd1126202404b8065111d02062b7800710861e3c164810f034e00fc0388c5108aa115c32586470bee18ec4fa8b19027a0a54148803d0101008e016856f000e00d403f802310861e3c164810f034e00fc0388c510d56115422b864b0c8e17dc31d8b19027a0a54148808192a2010413d824302b5008e002803500fe001c01683f100461e4401b87a30af616642cb8787005232ac3d080950f4900de003887504c61e1a011c03500fe00b400381a70c6203dc08083f10046224401e84f311b9008e002810107e215ec2cb8a1b0322294423b847b0dde005e3398b0f0656005c17e8c15004600da03fc00700fe218201ac9db000900b60028449005a276c0028011120a001c44580350c62215a01ac00507ee1e72016c005187210942be802d006a313203fc7a70c62225203cc2af0009011e01087cb0425008e587832b008e008c0404059810e26c402c89b280af2bdc02b89b6808f01e4312804700fd021e023804b15d1021665f8d17159e011c569402f805e0e2a041c2750ae2294a040c18f02d101fe5428b0508762bfa009c08d002501f650089630096280a03dc101147101c60388b4080f326f427f897a80db13ac12c8540804f0d2c0134067869a009a02fc34f004d016619b802680af0cec013404b867e009a023c343004d010602f8026807f1074013403d863a009a01dc43307dd00be1bc802e806b1174017402d87ca00ba00dc3a506a9006603c891a801f013c0e14005806a00140078059008201ec00d8007005200b2002c041000a025c00d801911da124c656803d095e2fc44c5815100761264050806708c6117c63481f5088e1564346816702be07042e48b70807b124c47684af195a2fc44c5803b161e07141a88b31010a022a01dc45d00d9006602080050a62015c01e803f00760e1400c80b3008e012c3088afc809712340028bc302360dac0a589fb061d011e02b848d004e010418a804b13d22f0c22e83e51586109c193836b0e5e0edc19e833f08fe050c4dd403b89d61dd401d403f976e00f6020803d078e011c186403d80820014298802717e200fc0638ac1007602cc6658503019a00f201fc00500fa12b4149803e80fb00141a0803f807602cc080803f149901b61f281070b0e03ac220406583ae12ac4cc83050c662a442f8807f02c608ca006c3cb187a176c002800d034205543a9893f02a5003e007891880b3003c4164057801e2482025c00f036d010600782d0807f003c3d4403b801e250a01ac00f10c500b600787ee8037003c4954019801e249a009c443005d003e01a801b001e20bc0098097125a1db4003801900da202c44c4019851a006435f86c30b86193c5ea8b1119a22d8412280bc801f001c00d8013012e00b436a86b90d7e1adc34c85c31632003c2ad8493042e00fc01d891f124a08f4017400f801e004c00d804101fe2c4c0fb8a9f170a0ca4675852b013a2ec2020c6d50d7e170c33f801b001e15940098217007600bc01f891f124a09f42468c5f097e2e6c370403f963a0b3416586010daa1afc2e1867f0d721a64007828d0aca2f5459e85350df2209c4148081091a2adc5c684d480771124060402d802606e404b803f005a073c01d86570ec212540a880e70d9a32b40418027169a1adc33786bf0b86006c149802f008202e42798ce917aa2082020c91f19d22402016c03b0106009c5a686bf0b861ae43178621002612540a881b9006a159426782870a9e15441398277005a016436680ff00ca247c4f28040805b020c0138013092a05440dc8565005a016436680ff00ca1b9c413403b802600d42b2806d039e25f403e803b101100fe009809700ae00fc025408399f6004a01fc013092a05440dc8565083600fc00c86bf0b86020c0e78cad0cae1d8407386cd104223f432a89008107006435c862f002612540a881b9006a0a1c139806500b21b32032c013104200ec480403f80262254036803f1011015e01a828d101601b2009c01300ae006435f85c3002622d400d891b104a032c03d891704c62f5432a8bff09d6244c60b8914809309642a08916806b004c42d806510be00d400c86b716321afc2e1867f0d721a6414680490aca05bc3ff8433012e21842778bff191e30145e28bd504ba09940c683950436020c1f8870503f1020e07f884e80cb00d400d849502de2fec3ba89ad012e)) (q (ReplayFast.packedGroup 6 0x13ac00485050a0e12e42cf80030a7e1504013825904da00ac00e806f191a16842f382e50b8e045c04f864902fa18bc0268a9b016a05cc0bd8b650b960184145812d1992296a004c00109e613ac0048035107e221404b854110fe201400b801d03ae2a7425e8aaa8013002400084f309d600d431e88848013000427984b909d600d44408885004e14fa000c009000213cc27588510c7a002400084f310a213ec42f828d0972167c275802900061e3c29f8541004e09b4015801d191a16842f3809f022e0404097400980da0004014878f00120b2427984b917fa219c087803f007a01c44fa844d08a2192c17381a30902120c009801b14dd002600084f309d618f44304001800e003c02880090002122413a850509e6141c2b682c9005a2fdc025802f0c9217441fd806d0075003e00082750a0e001c1648b3510f6020c31c863b0c5e192c4cf82e502ea008a004ca7d00030a3427d84f30972167c27580010012232c46485410a7e00a4136802b003a1e5c00a84bd001e000c013806f15f616842f381170062016c5374027874a2dcc19682ff09c50056004800109d613cc465859f00521e5c2a0801d005609b400b853f0e661414283856d153a266c00a85a115761d5c3b7819f151204b452d4015851a053c55980f1022e00c4097400f8c7a232a004c00109e613ec04b88d109d6002431680150c6e12545f9873704ea0c0c0a880290f32003c45880990509003e14684b909d60fc45a1810f015a0bec2d084bd14de065c585400980aa267a000c4b90b3e000400482750c5a2cfc31b80331669002604b899f039e0d0410b4001800209d428284f30a0e15b4275800900a212ec0f3802717ee00cc59f868b133e2d140ea80411916010c1fd818b01ba003c1f086d8808718c43f34041800213ac2b6850709e614140048033167e267c0ea80510976079c0138bf704ea1a2c06e8b4504b2098402089cf03160fec0cd86310a821fea020c17f16ae024c10740338ada141c282800100a212ec0f3802717ee0b2432586d105ce0b942368261030609d40198b450c5a17741fd843503f100ce09481750429009e16482750c72072431d862f0ba21b5c325899f168a036423682e705ca07540c18261039a07c433683dd07c21162004c2c904ea2cd431d864b00920b92000c4f30002204404b8814800309d427985070ada0b24013804f0002002404484a10d3a18ec0ed864b0c122ca4172402789e601140218099059209d428285070ada00b459a8bf70976079c25e8109009611340c5802f0c92192c31785d10cb60a244cf83d901b200cc0ed84130c0e106421185e902f606bc08a804105de009a017c2e7005e0b92022c2750a0a13cc283856d008a011a025c9cf005e322a022c097059200a43c486ff0089011e16480290f161c0c022c02d1685010e41a8097106500ee53e8820805f05fc068402d839218ec36b864b0b4e0b9c02282e4804309d436786d10dae18bc31d864f051233f45fb401380260082015c20d004100761018020802f0824010401186c60042005c021005602ac0ac809500f211ec5288005016e027423b8101002e002c1ad8399005a126c26384cd09d6078c56b802f07160bd401d856104e600e4034801d04922ed201cca47007225ba016c02100f202ac0ac88c1000a00c423d8095016e00ac005807707320d6c528809d08ee005c02b8073008e2e9c0fa802d008607b2016cd130059011e01080950156056401580b708f6294404e8477002e00144608203019e132c26681b116ce156c24e808f129500b6010800500f22e9c2958101044600b400e822b148e01f41e4806b0073012c521403183260b8a016c1010a4a0a3c51f400b804202540558159016e11ec528809d08ee005c02b88c10022081c5bf80c9099a0d1c005849b0f2900ae2498b9b015602745f880bc8053021c0104023891200a40e981d90176008c0eb82c904ea15c401580510942092431c84f30ba209ac2de8435089500ae05d8029030609d40ab80911922181436786d1035618bc31d884c8047060c13a85710742254436786d10c5e174431d8b4517ee04a4011402989120b2413a8571188211b45a08c37139e074c0ec86cf02fe02ec3178b4516ae008e04986030355004602c8010804300a4010401f803e1fc2010c0a9011602a4050802b0172025c01080a9011a02640118047024100ae054809d015202840108123011a0254051802b0b6e2d1a015c02d015200840458023828e0cca010c0b9004200b405480a101160014011850d0662029c04289a2804702a4050807b000a2ed4010802d011600c401c8075032a2694568802b19822eec5478023198901d605480a102020014391850119822eea01cc03100f60084054802d0142022c0028a6114be06546608bbb0e4500c605480a100f601a40028bb5004200b40458039156200c40608a66806302a4050808b000a00c4530403980721abc100820500ea0a3a018c03915a227cc660803117762a3c09480b0818321f40ca803d097a04a465088b080f702a4050807a804302a40508101000a28e400ecbb500d20b2400340158042007400a84170442139202bc09503e5004602b8aec800b004400240bd9642001205ccc470009000e0018004816f0e6c00240b3993e0012057c6e9000902ae59780048153167400240a1885e) (q (ReplayFast.packedGroup 4 0xc01b8007001e01b417386ab0c961934323863b0b862c6400a800b002e113424183b71622001c07b87e318ee202200bc5a7169615bc4454015800e224463b88fc8027003c01b8003000e01b4059808b00ca004c13a80211922035447e4013800e049c389889100021aac07081a3025204dc2408a690ed229d2007c00705920202001c00f0026000c00288650ffe001c05b8015013602944214015816e022c059809b10e6213c42383c71771004e01a8005002616dc2e3812700da048c002800300da210c4328063054e215a009c0350006049c002800710861ffc4328063002615c405282631612217c42e84eb159228ac24d806d014e257419580ae8027210c65587fe801f2184001c003001300d40404003800e000c5a2862f0c9218b431b8005003e2fdc164813080072d143168637000a01b4001810f17ee1eb43f84003968a18bc324862d0c6e2c6448289010e8e2fdc43d857108da25441648b3b0be6000c0868453086a090c0dd815a80072d1431786490c5a18dc58c8bf710f611b44a882c9021a0e8412182e500ba0b9a000c4eb000618f4000803509e62252001c001006a13cc44a80350052002400084fb0972167c275800f10be1e3c001853f0a82009c00e8c8d0b42179c04f8a9b034e1efa007c035000213ec4498001006a) (ReplayFast.packedGroup 3 0x78003000a0f2c0008c9b00da2e9c05085c5005621f40808038800b002c0558365079601b45d389f7005600140088c2305ea0bca002c4070b71000601b8009000a1224001800d00520004077882e8003001c000807e800b00240028029006e1e84003801900030004239400f8006022c64d4005812e000e014807f006a000c0028127176a003c4f28002801f003c01b8003000e03cc07c80f7002601b400a8129026a069409b81a9010209d401089510ae22fdc5a5869d017e13e41d0863b0cc2192c172853300ce017c3f1805307f20bac0128552802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18345 : (runProg 6 (evenMask 217) (s18345,get4 s18345 0) p18345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h84 h93 h94 h102 h106 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s18345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5200 u86 86) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z999 84),Z7046,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2212,Z3470⟩,⟨⟨(R Z269 u38 38),(R Z5438 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1277 121),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u112 (R Z2503 u110 110) 112) u128 128),Z3757⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z5758 u42 42) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1703 65),(R (R Z7838 u52 52) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2839,(R Z4239 u86 86)⟩,⟨⟨(R u7 Z713 7),Z6782,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u102 Z1954 102),(R u121 Z3055 121),Z4691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5268 u42 42) u86 86) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1067 93),Z7103,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2262,Z3528⟩,⟨⟨(R u71 Z328 71),Z5486,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,Z7503,Z1388,Z1388⟩,(R u121 Z2550 121),Z3823⟩,⟨⟨Z543,(R (R Z5781 u42 42) u106 106),Z543,Z543⟩,Z1782,Z2868,(R Z4421 u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R Z6837 u52 52) u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1997 7),Z3231,(R (R Z4862 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5315 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R Z7150 u52 52) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2342 u110 110) u125 125),Z3610⟩,⟨⟨(R u71 Z361 71),(R Z5617 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7634,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2635 u52 52),Z3863⟩,⟨⟨Z575,Z5858,Z575,Z575⟩,Z1827,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4509⟩,⟨⟨(R u65 Z845 65),Z6894,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u112 (R u102 Z2058 102) 112),Z3333,(R (R (R Z4939 u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5379 u42 42) u90 90) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1196,(R Z7250 u28 28),Z1196,Z1196⟩,(R u112 Z2430 112),Z3660⟩,⟨⟨(R u65 Z418 65),(R (R Z5670 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1598,(R (R (R Z7764 u28 28) u52 52) u116 116),Z1598,Z1598⟩,Z2761,(R Z3974 u78 78)⟩,⟨⟨(R Z625 u29 29),(R (R Z6729 u52 52) u116 116),(R Z625 u29 29),(R Z625 u29 29)⟩,Z1866,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4576 u42 42) u106 106)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z6949 u28 28),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u57 Z2100 57),Z3388,(R Z4994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5212 u42 42) u86 86) u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1007 84),Z7061,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2222,Z3491⟩,⟨⟨(R u7 Z303 7),Z5446,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z7421 u52 52) u116 116),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨Z493,(R (R Z5763 u42 42) u106 106),Z493,Z493⟩,⟨Z1741,(R (R Z7849 u52 52) u116 116),Z1741,Z1741⟩,Z2852,(R (R (R Z4275 u42 42) u90 90) u106 106)⟩,⟨⟨(R u7 Z722 7),Z6788,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R u102 Z1972 102) u110 110),(R u121 Z3059 121),(R Z4778 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5273 u42 42) u86 86) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z7118 u28 28),Z1082,Z1082⟩,Z2276,Z3547⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5588 u42 42) u96 96) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1392,(R (R Z7520 u52 52) u116 116),Z1392,Z1392⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3829⟩,⟨⟨Z547,(R (R Z5785 u42 42) u106 106),Z547,Z547⟩,Z1808,Z2874,(R (R (R Z4430 u42 42) u96 96) u106 106)⟩,⟨⟨Z775,(R Z6844 u28 28),Z775,Z775⟩,(R u71 Z2013 71),Z3255,(R (R Z4866 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5340 u90 90) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R (R Z7168 u52 52) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u46 Z2358 46) 62),Z3615⟩,⟨⟨(R u71 Z365 71),(R Z5639 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1560,(R (R Z7703 u52 52) u116 116),Z1560,Z1560⟩,(R Z2661 u116 116),Z3875⟩,⟨⟨Z582,Z5869,Z582,Z582⟩,(R Z1839 u52 52),(R u57 Z2939 57),(R (R Z4554 u42 42) u106 106)⟩,⟨⟨(R u65 Z853 65),Z6905,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u102 Z2068 102),Z3341,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5389 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1203 u20 20),Z7261,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u112 Z2435 112),Z3691⟩,⟨⟨(R u65 Z428 65),Z5682,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7801 u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2770 u118 118) u125 125),Z4014⟩,⟨⟨(R Z647 u78 78),(R Z6738 u28 28),(R Z647 u78 78),(R Z647 u78 78)⟩,(R Z1870 u116 116),(R u57 Z3021 57),(R (R Z4582 u42 42) u106 106)⟩,⟨⟨Z935,Z6973,Z935,Z935⟩,(R u121 Z2125 121),Z3422,(R (R (R Z5016 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5241 u86 86) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7069,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2237,Z3501⟩,⟨⟨(R u7 Z317 7),(R (R Z5468 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z7451 u28 28) u52 52) u116 116),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u57 Z2522 57),Z3786⟩,⟨⟨Z512,(R (R Z5767 u42 42) u106 106),Z512,Z512⟩,(R u102 Z1757 102),Z2856,(R (R Z4331 u42 42) u106 106)⟩,⟨⟨(R u71 Z736 71),Z6795,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1981 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4803 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5277 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7130 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2292 u106 106),Z3566⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5608 u42 42) u96 96) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1430,(R (R (R Z7595 u28 28) u52 52) u116 116),Z1430,Z1430⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3837⟩,⟨⟨Z553,Z5805,Z553,Z553⟩,Z1816,Z2878,(R Z4440 u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z6861 u52 52) u116 116),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u71 Z2021 71),(R (R Z3261 u125 125) u128 128),(R (R (R Z4924 u78 78) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5349 u90 90) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z7200 u52 52) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2413,Z3620⟩,⟨⟨(R u71 Z369 71),(R Z5647 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1572,(R Z7734 u28 28),Z1572,Z1572⟩,Z2719,Z3883⟩,⟨⟨Z587,Z6715,Z587,Z587⟩,Z1845,(R u57 Z2947 57),(R (R Z4567 u42 42) u106 106)⟩,⟨⟨Z869,Z6927,Z869,Z869⟩,(R u112 Z2073 112),Z3357,(R (R (R Z4956 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5396 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z7285 u52 52) u116 116),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2443,Z3718⟩,⟨⟨Z440,Z5701,Z440,Z440⟩,⟨(R u1 Z1672 1),(R (R Z7815 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2828,(R (R (R Z4083 u42 42) u78 78) u106 106)⟩,⟨⟨(R u46 Z659 46),Z6747,(R u46 Z659 46),(R u46 Z659 46)⟩,(R u102 Z1899 102),(R u57 Z3031 57),(R (R Z4587 u42 42) u106 106)⟩,⟨⟨(R u84 Z945 84),(R (R Z6990 u52 52) u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2189,Z3428,(R (R (R Z5020 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5248 u42 42) u86 86) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z7078,Z1023,Z1023⟩,Z2242,Z3521⟩,⟨⟨(R u71 Z321 71),(R (R Z5472 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1366 u28 28),(R (R Z7481 u52 52) u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u121 Z2542 121),Z3803⟩,⟨⟨Z519,(R (R Z5777 u42 42) u106 106),Z519,Z519⟩,Z1768,Z2862,Z4340⟩,⟨⟨(R u71 Z745 71),Z6813,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1990 7),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4835 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5289 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u46 Z2300 46),Z3574⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5613 u42 42) u96 96) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R (R Z7628 u52 52) u116 116),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,Z2613,Z3859⟩,⟨⟨Z561,Z5826,Z561,Z561⟩,Z1820,(R (R Z2902 u54 54) u64 64),(R (R Z4474 u42 42) u106 106)⟩,⟨⟨(R u1 Z825 1),(R (R Z6879 u52 52) u116 116),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2036,Z3323,(R (R Z4933 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z7217 u28 28),Z1182,Z1182⟩,(R Z2423 u48 48),Z3651⟩,⟨⟨(R u1 Z396 1),(R (R Z5666 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1592 93),(R Z7750 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2744 u54 54) u61 61),Z3895⟩,⟨⟨Z591,Z6719,Z591,Z591⟩,Z1857,(R u121 Z2957 121),(R (R Z4571 u42 42) u106 106)⟩,⟨⟨Z884,Z6941,Z884,Z884⟩,Z2083,Z3382,(R (R Z4983 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5433 u42 42) u96 96) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1245 57),Z7300,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u112 Z2489 112),Z3746⟩,⟨⟨Z454,(R (R Z5753 u42 42) u106 106),Z454,Z454⟩,⟨(R u65 Z1695 65),(R (R Z7828 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2834,(R (R (R Z4213 u42 42) u86 86) u106 106)⟩,⟨⟨(R u46 Z670 46),Z6764,(R u46 Z670 46),(R u46 Z670 46)⟩,(R u102 Z1905 102),(R u121 Z3045 121),Z4625⟩,⟨⟨Z961,(R (R Z7020 u52 52) u116 116),Z961,Z961⟩,Z2200,Z3437,(R Z5033 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5207 u86 86) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1001 84),Z7048,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2213,Z3471⟩,⟨⟨(R Z270 u38 38),(R Z5439 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z7375 u52 52) u116 116),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3763⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5759 u42 42) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u65 Z1704 65),(R (R Z7844 u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2840,(R Z4241 u86 86)⟩,⟨⟨(R u7 Z714 7),(R Z6783 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u102 Z1957 102),(R u121 Z3056 121),Z4711⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5269 u42 42) u86 86) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R (R Z7105 u52 52) u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u112 Z2273 112),Z3530⟩,⟨⟨(R u71 Z330 71),Z5495,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,(R (R Z7510 u52 52) u116 116),Z1389,Z1389⟩,(R u121 Z2551 121),Z3826⟩,⟨⟨Z544,(R (R Z5782 u42 42) u106 106),Z544,Z544⟩,Z1787,Z2869,(R Z4422 u96 96)⟩,⟨⟨Z758,(R Z6839 u28 28),Z758,Z758⟩,(R u71 Z2007 71),(R (R Z3232 u61 61) u64 64),(R (R Z4863 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R (R Z7156 u52 52) u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2344 u110 110) u125 125),Z3611⟩,⟨⟨(R u71 Z362 71),(R Z5624 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,(R (R Z7641 u52 52) u116 116),Z1553,Z1553⟩,(R Z2637 u52 52),Z3864⟩,⟨⟨Z577,Z5864,Z577,Z577⟩,Z1831,(R (R Z2928 u118 118) u128 128),Z4510⟩,⟨⟨(R u65 Z847 65),Z6897,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u102 Z2059 102),Z3335,(R (R Z4940 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5380 u42 42) u90 90) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1197,(R Z7252 u28 28),Z1197,Z1197⟩,(R u112 Z2431 112),Z3661⟩,⟨⟨(R u65 Z422 65),(R (R Z5671 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1604 u96 96),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4010 u42 42) u106 106)⟩,⟨⟨Z638,Z6731,Z638,Z638⟩,(R Z1867 u116 116),Z3018,(R (R Z4577 u42 42) u106 106)⟩,⟨⟨Z917,Z6950,Z917,Z917⟩,(R Z2105 u42 42),Z3390,(R (R (R Z5012 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5221 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),Z7063,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2228,Z3495⟩,⟨⟨(R u7 Z306 7),(R (R Z5464 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z7432 u52 52) u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨Z497,(R (R Z5764 u42 42) u106 106),Z497,Z497⟩,⟨(R u102 Z1744 102),(R (R Z7852 u52 52) u116 116),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2853,(R (R (R Z4276 u42 42) u90 90) u106 106)⟩,⟨⟨(R u7 Z723 7),Z6790,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R u102 Z1974 102) u110 110) u118 118),(R u121 Z3060 121),(R Z4781 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5274 u42 42) u86 86) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R (R Z7126 u52 52) u116 116),Z1088,Z1088⟩,(R u112 Z2285 112),Z3550⟩,⟨⟨Z334,(R Z5590 u96 96),Z334,Z334⟩,⟨Z1393,(R (R Z7550 u52 52) u116 116),Z1393,Z1393⟩,(R (R Z2585 u54 54) u58 58),Z3830⟩,⟨⟨Z548,(R (R Z5786 u42 42) u106 106),Z548,Z548⟩,Z1813,Z2875,(R (R (R Z4431 u42 42) u96 96) u106 106)⟩,⟨⟨(R Z780 u48 48),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z780 u48 48),(R Z780 u48 48)⟩,(R u71 Z2016 71),(R (R Z3258 u125 125) u128 128),(R (R Z4867 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5342 u42 42) u90 90) u96 96) u106 106),Z88,Z88⟩,⟨(R u71 Z1163 71),(R (R Z7170 u52 52) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z3616⟩,⟨⟨(R u71 Z366 71),(R Z5640 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1562,(R (R Z7716 u52 52) u116 116),Z1562,Z1562⟩,(R Z2662 u116 116),Z3880⟩,⟨⟨Z583,Z5871,Z583,Z583⟩,(R Z1842 u52 52),(R u57 Z2941 57),(R (R Z4555 u42 42) u106 106)⟩,⟨⟨(R u65 Z856 65),Z6906,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u112 (R u102 Z2070 102) 112),Z3351,(R (R Z4949 u78 78) u90 90)⟩⟩,⟨⟨⟨Z189,(R Z5391 u90 90),Z189,Z189⟩,⟨(R Z1205 u20 20),(R (R Z7263 u52 52) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u112 Z2437 112),Z3696⟩,⟨⟨(R u65 Z430 65),Z5685,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R (R Z7806 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2825,(R (R Z4055 u78 78) u86 86)⟩,⟨⟨Z653,Z6739,Z653,Z653⟩,Z1871,(R u57 Z3022 57),(R (R Z4583 u42 42) u106 106)⟩,⟨⟨(R Z938 u20 20),(R (R Z6980 u52 52) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u121 Z2126 121),Z3424,(R (R (R Z5017 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5243 u86 86) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z7072 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2238,Z3503⟩,⟨⟨(R u71 Z318 71),(R (R Z5469 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R (R Z7459 u52 52) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2535 121),Z3787⟩,⟨⟨Z514,(R (R Z5774 u42 42) u106 106),Z514,Z514⟩,(R Z1762 u106 106),Z2858,(R (R Z4332 u42 42) u106 106)⟩,⟨⟨(R u71 Z739 71),(R (R Z6804 u52 52) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1984 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4828 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5279 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7132 u28 28),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2295,Z3568⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5609 u42 42) u96 96) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1440 84),(R (R Z7603 u52 52) u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2610 u116 116) u122 122),Z3841⟩,⟨⟨Z555,Z5806,Z555,Z555⟩,Z1817,Z2888,(R Z4448 u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z6867 u52 52) u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2022 71),Z3317,(R (R Z4925 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5351 u90 90) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z7203,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2415,Z3635⟩,⟨⟨(R u71 Z370 71),(R Z5648 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1574 u29 29),(R Z7736 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R Z2740 u54 54) u61 61),Z3884⟩,⟨⟨Z588,Z6716,Z588,Z588⟩,Z1846,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4568 u42 42) u106 106)⟩,⟨⟨Z873,Z6928,Z873,Z873⟩,(R u112 Z2074 112),Z3372,(R Z4958 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5411 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R (R Z7288 u52 52) u116 116),Z1235,Z1235⟩,Z2453,Z3719⟩,⟨⟨Z443,Z5702,Z443,Z443⟩,⟨(R u65 Z1689 65),(R (R Z7817 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2830,(R (R (R Z4084 u42 42) u78 78) u106 106)⟩,⟨⟨Z663,(R Z6754 u28 28),Z663,Z663⟩,(R u102 Z1900 102),(R u57 Z3032 57),Z4590⟩,⟨⟨(R u84 Z947 84),(R Z6994 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2190,Z3430,(R Z5021 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5250 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,(R (R Z7080 u52 52) u116 116),Z1027,Z1027⟩,Z2250,Z3522⟩,⟨⟨(R u71 Z322 71),Z5473,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R (R Z7488 u52 52) u116 116),Z1370,Z1370⟩,(R u121 Z2544 121),Z3805⟩,⟨⟨Z529,(R (R Z5778 u42 42) u106 106),Z529,Z529⟩,Z1770,Z2863,Z4347⟩,⟨⟨(R u71 Z746 71),(R (R Z6816 u52 52) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1992 7),(R (R Z3120 u122 122) u128 128),(R (R Z4839 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5290 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R Z7136 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2310,Z3575⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5614 u42 42) u96 96) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R (R Z7630 u52 52) u116 116),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,Z2626,Z3860⟩,⟨⟨(R Z569 u28 28),Z5833,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1822,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4476 u42 42) u106 106)⟩,⟨⟨(R u1 Z827 1),Z6880,(R u1 Z827 1),(R u1 Z827 1)⟩,Z2049,Z3325,(R (R Z4934 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1184,(R (R Z7225 u52 52) u116 116),Z1184,Z1184⟩,(R Z2426 u48 48),Z3654⟩,⟨⟨(R u1 Z398 1),(R (R Z5667 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1594 93),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2745 u61 61),(R (R Z3935 u42 42) u106 106)⟩,⟨⟨Z592,Z6720,Z592,Z592⟩,Z1859,(R u121 Z2961 121),(R (R Z4573 u42 42) u106 106)⟩,⟨⟨(R Z887 u20 20),Z6942,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u57 Z2095 57),Z3384,(R (R Z4986 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5434 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1250 57),Z7302,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u112 Z2498 112),Z3747⟩,⟨⟨(R Z462 u42 42),(R (R Z5755 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u65 Z1698 65),(R (R Z7830 u52 52) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2836,(R (R (R Z4215 u42 42) u86 86) u106 106)⟩,⟨⟨(R Z673 u30 30),(R (R Z6777 u52 52) u116 116),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1914,(R u121 Z3046 121),Z4635⟩,⟨⟨Z969,(R (R Z7029 u52 52) u116 116),Z969,Z969⟩,Z2202,Z3443,(R Z5044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5209 u86 86) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1002 84),Z7049,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2219,Z3472⟩,⟨⟨(R u102 Z286 102),(R Z5440 u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z7390 u52 52) u116 116),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R u112 (R Z2506 u110 110) 112) u128 128),Z3775⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5760 u42 42) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1712,(R (R Z7846 u52 52) u116 116),Z1712,Z1712⟩,Z2842,(R (R (R Z4273 u42 42) u90 90) u106 106)⟩,⟨⟨(R u7 Z716 7),Z6784,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u102 Z1963 102),(R u121 Z3057 121),(R (R (R Z4741 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5271 u42 42) u86 86) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z7107,Z1077,Z1077⟩,(R u112 Z2274 112),Z3531⟩,⟨⟨(R u71 Z331 71),Z5506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z7512 u28 28),Z1390,Z1390⟩,Z2560,Z3827⟩,⟨⟨Z545,(R (R Z5783 u42 42) u106 106),Z545,Z545⟩,Z1799,Z2872,(R Z4423 u96 96)⟩,⟨⟨Z764,(R Z6841 u28 28),Z764,Z764⟩,(R u71 Z2010 71),(R (R Z3233 u61 61) u64 64),(R (R Z4864 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5319 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R (R Z7161 u52 52) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2345 u110 110) u125 125),Z3613⟩,⟨⟨(R u71 Z363 71),(R Z5626 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1558,(R (R (R Z7650 u28 28) u52 52) u116 116),Z1558,Z1558⟩,Z2658,Z3866⟩,⟨⟨Z578,Z5866,Z578,Z578⟩,Z1833,(R (R Z2929 u116 116) u128 128),Z4511⟩,⟨⟨(R u65 Z849 65),(R (R Z6899 u52 52) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u112 Z2061 112),Z3337,(R (R (R (R Z4942 u42 42) u78 78) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z5381 u42 42) u90 90) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1198,(R Z7253 u28 28),Z1198,Z1198⟩,(R u112 Z2432 112),Z3665⟩,⟨⟨(R u65 Z424 65),Z5672,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7780 u52 52) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4011 u42 42) u106 106)⟩,⟨⟨(R u93 Z641 93),Z6732,(R u93 Z641 93),(R u93 Z641 93)⟩,(R Z1868 u116 116),(R u57 Z3019 57),(R (R Z4579 u42 42) u106 106)⟩,⟨⟨Z928,(R (R Z6957 u52 52) u116 116),Z928,Z928⟩,(R u121 Z2121 121),Z3415,(R (R (R Z5013 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5235 u86 86) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1013 84),Z7064,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2232,Z3498⟩,⟨⟨(R u7 Z314 7),(R (R Z5465 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,(R (R Z7442 u52 52) u116 116),Z1341,Z1341⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨Z499,(R (R Z5765 u42 42) u106 106),Z499,Z499⟩,(R u102 Z1750 102),Z2854,Z4322⟩,⟨⟨(R u7 Z725 7),(R (R Z6791 u52 52) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3071,(R Z4783 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5275 u42 42) u86 86) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7128 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u112 Z2286 112),Z3563⟩,⟨⟨(R u7 Z335 7),(R Z5596 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1428 84),(R (R Z7559 u52 52) u116 116),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2596,Z3833⟩,⟨⟨Z550,(R (R Z5787 u42 42) u106 106),Z550,Z550⟩,Z1814,Z2876,(R (R (R Z4432 u42 42) u96 96) u106 106)⟩,⟨⟨(R u112 Z791 112),(R (R Z6854 u52 52) u116 116),(R u112 Z791 112),(R u112 Z791 112)⟩,(R u71 Z2018 71),(R (R Z3259 u125 125) u128 128),Z4868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5343 u90 90) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z7172 u52 52) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,Z3617⟩,⟨⟨(R u71 Z367 71),(R Z5642 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1563,(R (R Z7732 u52 52) u116 116),Z1563,Z1563⟩,(R Z2663 u116 116),Z3881⟩,⟨⟨Z584,Z5872,Z584,Z584⟩,(R Z1843 u52 52),(R u57 Z2945 57),(R (R Z4557 u42 42) u106 106)⟩,⟨⟨Z859,(R (R Z6915 u52 52) u116 116),Z859,Z859⟩,(R u112 (R u102 Z2071 102) 112),Z3352,(R (R Z4951 u78 78) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5392 u90 90),Z194,Z194⟩,⟨(R u84 Z1215 84),(R (R Z7270 u52 52) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2439,Z3703⟩,⟨⟨(R u65 Z431 65),Z5698,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R (R Z7810 u52 52) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2826,(R Z4063 u78 78)⟩,⟨⟨Z654,Z6745,Z654,Z654⟩,(R Z1893 u38 38),(R u57 Z3029 57),(R (R Z4585 u42 42) u106 106)⟩,⟨⟨(R Z940 u20 20),(R Z6982 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2128 121),Z3425,(R (R (R Z5018 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5244 u86 86) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z7075,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2240,Z3505⟩,⟨⟨(R u71 Z319 71),(R (R Z5470 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R (R Z7466 u52 52) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2538 121),Z3789⟩,⟨⟨Z515,(R (R Z5775 u42 42) u106 106),Z515,Z515⟩,Z1765,Z2859,Z4338⟩,⟨⟨(R u71 Z740 71),Z6807,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1986 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4829 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5282 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z7133 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u46 Z2296 46),Z3570⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5611 u42 42) u96 96) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z7616 u52 52) u116 116),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R (R Z2611 u118 118) u122 122),Z3854⟩,⟨⟨Z557,Z5810,Z557,Z557⟩,Z1818,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4449 u96 96)⟩,⟨⟨(R u1 Z821 1),(R (R Z6872 u52 52) u116 116),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u71 Z2023 71),Z3319,(R (R (R (R Z4927 u42 42) u78 78) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),Z7204,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2418,Z3641⟩,⟨⟨Z387,(R (R Z5663 u42 42) u106 106),Z387,Z387⟩,⟨(R Z1579 u29 29),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R (R Z2741 u54 54) u61 61),Z3885⟩,⟨⟨Z589,Z6717,Z589,Z589⟩,Z1849,(R u121 Z2955 121),(R (R Z4569 u42 42) u106 106)⟩,⟨⟨Z881,Z6935,Z881,Z881⟩,Z2075,Z3373,(R (R (R (R Z4981 u42 42) u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5416 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),Z7289,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u112 Z2485 112),Z3722⟩,⟨⟨Z446,Z5704,Z446,Z446⟩,⟨(R u65 Z1692 65),(R (R Z7821 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2831,(R Z4086 u78 78)⟩,⟨⟨(R u46 Z665 46),Z6757,(R u46 Z665 46),(R u46 Z665 46)⟩,(R u102 Z1902 102),(R u57 Z3033 57),Z4592⟩,⟨⟨(R u84 Z950 84),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2194,Z3433,(R Z5030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5256 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),Z7083,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2251,Z3524⟩,⟨⟨(R u71 Z325 71),Z5479,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R (R Z7499 u52 52) u116 116),Z1373,Z1373⟩,(R u121 Z2547 121),Z3806⟩,⟨⟨Z540,(R (R Z5779 u42 42) u106 106),Z540,Z540⟩,Z1773,Z2865,Z4359⟩,⟨⟨(R u71 Z748 71),Z6818,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1993 7),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4859 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5308 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z7141,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2321 u61 61),Z3579⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5615 u42 42) u96 96) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1485 93),(R (R Z7632 u52 52) u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2632,Z3861⟩,⟨⟨(R Z571 u28 28),Z5835,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1823,Z2914,Z4478⟩,⟨⟨(R u65 Z840 65),(R (R Z6881 u52 52) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2052 u38 38) u48 48),Z3326,(R (R Z4936 u78 78) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5377 u42 42) u90 90) u106 106),Z141,Z141⟩,⟨Z1186,Z7227,Z1186,Z1186⟩,(R u112 Z2428 112),Z3656⟩,⟨⟨(R u1 Z402 1),(R (R Z5668 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1595 93),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2757,Z3939⟩,⟨⟨Z593,Z6725,Z593,Z593⟩,Z1862,(R u121 Z2962 121),(R (R Z4574 u42 42) u106 106)⟩,⟨⟨(R u84 Z894 84),Z6943,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u57 Z2097 57),Z3385,(R (R Z4990 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5435 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7303,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R u112 (R Z2501 u110 110) 112) u128 128),Z3754⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5756 u42 42) u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z7832 u52 52) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2837,(R (R (R Z4216 u42 42) u86 86) u106 106)⟩,⟨⟨Z705,Z6780,Z705,Z705⟩,Z1923,(R u121 Z3047 121),Z4641⟩,⟨⟨(R u84 Z997 84),(R (R Z7034 u52 52) u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2207,Z3454,(R (R Z5196 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5210 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),(R (R Z7051 u52 52) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2220,Z3488⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5444 u42 42) u106 106),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z7409 u52 52) u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2507,Z3776⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z5762 u42 42) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z7848 u52 52) u116 116),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2843,(R (R (R Z4274 u42 42) u90 90) u106 106)⟩,⟨⟨(R u7 Z719 7),Z6787,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R u102 Z1971 102) u110 110) u118 118),(R u121 Z3058 121),(R (R (R Z4774 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5272 u42 42) u86 86) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z7108 u28 28),Z1079,Z1079⟩,(R u112 Z2275 112),Z3545⟩,⟨⟨(R u71 Z332 71),Z5508,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,Z7513,Z1391,Z1391⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3828⟩,⟨⟨Z546,(R (R Z5784 u42 42) u106 106),Z546,Z546⟩,Z1805,Z2873,(R (R (R Z4429 u42 42) u96 96) u106 106)⟩,⟨⟨Z770,(R Z6843 u28 28),Z770,Z770⟩,(R u71 Z2012 71),(R (R Z3234 u61 61) u64 64),(R (R Z4865 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5322 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R (R Z7165 u52 52) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2346 u110 110) u125 125),Z3614⟩,⟨⟨(R u71 Z364 71),(R Z5630 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1559,(R (R (R Z7695 u28 28) u52 52) u116 116),Z1559,Z1559⟩,(R Z2660 u116 116),Z3868⟩,⟨⟨Z581,Z5868,Z581,Z581⟩,Z1836,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4553 u42 42) u106 106)⟩,⟨⟨(R u65 Z851 65),Z6903,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u112 (R u102 Z2067 102) 112),Z3339,(R (R Z4944 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5387 u90 90),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1202,(R (R (R Z7255 u28 28) u52 52) u116 116),Z1202,Z1202⟩,(R u112 Z2433 112),Z3689⟩,⟨⟨(R u65 Z427 65),Z5675,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7789 u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4012 u42 42) u106 106)⟩,⟨⟨(R u93 Z644 93),Z6733,(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1869 u116 116),(R u57 Z3020 57),(R (R Z4580 u42 42) u106 106)⟩,⟨⟨Z932,(R Z6972 u28 28),Z932,Z932⟩,(R u121 Z2123 121),Z3417,(R (R (R Z5015 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5237 u42 42) u86 86) u96 96) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R (R Z7066 u52 52) u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2236,Z3500⟩,⟨⟨(R u7 Z316 7),(R (R Z5467 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,(R Z7446 u28 28),Z1358,Z1358⟩,(R u57 Z2521 57),Z3784⟩,⟨⟨Z503,(R (R Z5766 u42 42) u106 106),Z503,Z503⟩,Z1754,Z2855,(R (R Z4330 u42 42) u106 106)⟩,⟨⟨(R u71 Z733 71),Z6794,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z4789 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5276 u42 42) u86 86) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7129 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u112 Z2287 112),Z3564⟩,⟨⟨(R u7 Z336 7),(R Z5597 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1429 84),(R (R Z7576 u52 52) u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3835⟩,⟨⟨Z551,(R (R Z5788 u42 42) u106 106),Z551,Z551⟩,Z1815,Z2877,(R Z4434 u96 96)⟩,⟨⟨(R u112 Z802 112),Z6860,(R u112 Z802 112),(R u112 Z802 112)⟩,(R u71 Z2019 71),(R (R Z3260 u125 125) u128 128),(R (R (R Z4921 u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5347 u90 90) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z7192 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2412,Z3619⟩,⟨⟨(R u71 Z368 71),(R Z5646 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1571,(R Z7733 u28 28),Z1571,Z1571⟩,(R Z2664 u116 116),Z3882⟩,⟨⟨Z585,Z6713,Z585,Z585⟩,(R Z1844 u52 52),(R u57 Z2946 57),(R (R Z4565 u42 42) u106 106)⟩,⟨⟨Z864,Z6925,Z864,Z864⟩,(R u102 Z2072 102),Z3353,(R Z4954 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5394 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1227 84),(R (R Z7276 u52 52) u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2440,Z3716⟩,⟨⟨Z436,Z5699,Z436,Z436⟩,⟨(R u1 Z1668 1),(R (R Z7813 u52 52) u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2827,(R (R (R Z4082 u42 42) u78 78) u106 106)⟩,⟨⟨Z657,(R (R Z6746 u52 52) u116 116),Z657,Z657⟩,(R Z1894 u38 38),(R u57 Z3030 57),(R (R Z4586 u42 42) u106 106)⟩,⟨⟨(R Z942 u20 20),Z6983,(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z2131 u106 106),Z3427,(R (R (R Z5019 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5246 u86 86) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z7077,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2241,Z3506⟩,⟨⟨(R u71 Z320 71),(R (R Z5471 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R (R Z7472 u52 52) u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2541 121),Z3801⟩,⟨⟨Z518,(R (R Z5776 u42 42) u106 106),Z518,Z518⟩,Z1767,Z2860,Z4339⟩,⟨⟨(R u71 Z742 71),Z6810,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1987 7),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5284 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z7134 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u46 Z2297 46),Z3572⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5612 u42 42) u96 96) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 (R u93 Z1475 93) 94),(R (R Z7625 u52 52) u116 116),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3858⟩,⟨⟨Z559,Z5825,Z559,Z559⟩,Z1819,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4460 u96 96)⟩,⟨⟨(R u1 Z823 1),(R (R Z6876 u52 52) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2030,Z3321,(R (R Z4929 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5373 u42 42) u90 90) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z7213 u52 52) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2420,Z3645⟩,⟨⟨(R u1 Z389 1),(R (R Z5664 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1591 93),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2743 u54 54) u61 61),Z3886⟩,⟨⟨Z590,Z6718,Z590,Z590⟩,Z1855,(R u121 Z2956 121),(R (R Z4570 u42 42) u106 106)⟩,⟨⟨Z882,Z6939,Z882,Z882⟩,(R u112 Z2076 112),Z3375,(R (R Z4982 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5431 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),(R (R Z7290 u52 52) u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u112 Z2487 112),Z3735⟩,⟨⟨Z452,Z5706,Z452,Z452⟩,⟨(R u65 Z1694 65),(R (R Z7825 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2833,(R Z4205 u86 86)⟩,⟨⟨(R u46 Z667 46),(R (R Z6762 u52 52) u116 116),(R u46 Z667 46),(R u46 Z667 46)⟩,(R u102 Z1903 102),(R u57 Z3034 57),Z4614⟩,⟨⟨(R u84 Z952 84),(R (R Z7014 u52 52) u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2198,Z3434,(R Z5031 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5257 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u29 29),Z7084,(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2252,Z3527⟩,⟨⟨(R u71 Z327 71),Z5482,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,(R Z7502 u28 28),Z1384,Z1384⟩,(R u121 Z2548 121),Z3809⟩,⟨⟨Z541,(R (R Z5780 u42 42) u106 106),Z541,Z541⟩,Z1779,Z2866,Z4367⟩,⟨⟨(R u71 Z749 71),Z6831,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1995 7),Z3211,(R (R Z4860 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5314 u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z7143 u52 52) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2334,Z3609⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5616 u42 42) u96 96) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1487 93),(R Z7633 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2634 u52 52),Z3862⟩,⟨⟨(R Z572 u28 28),Z5855,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1825,(R (R (R Z2925 u116 116) u118 118) u128 128),Z4482⟩,⟨⟨(R u65 Z843 65),(R (R Z6883 u52 52) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2054 u38 38) u48 48),Z3327,(R (R Z4937 u78 78) u90 90)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5378 u42 42) u90 90) u106 106),Z159,Z159⟩,⟨Z1191,(R Z7248 u28 28),Z1191,Z1191⟩,(R u112 Z2429 112),Z3658⟩,⟨⟨(R u65 Z415 65),(R (R Z5669 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1597,(R (R (R Z7761 u28 28) u52 52) u116 116),Z1597,Z1597⟩,Z2758,Z3955⟩,⟨⟨Z594,Z6728,Z594,Z594⟩,(R Z1865 u116 116),(R u121 Z2963 121),(R (R Z4575 u42 42) u106 106)⟩,⟨⟨(R u84 Z906 84),(R (R Z6944 u52 52) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u57 Z2099 57),Z3386,(R (R (R Z4992 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5437 u96 96),Z247,Z247⟩,⟨(R u121 Z1276 121),(R (R Z7305 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u112 (R Z2502 u110 110) 112),Z3756⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5757 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1701 65),(R (R Z7835 u52 52) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2838,(R Z4229 u86 86)⟩,⟨⟨(R u7 Z710 7),Z6781,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u102 Z1951 102),(R u121 Z3048 121),Z4679⟩,⟨⟨(R u84 Z998 84),(R Z7043 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2210,Z3469,(R (R (R (R Z5198 u42 42) u86 86) u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18345 ok18345)
