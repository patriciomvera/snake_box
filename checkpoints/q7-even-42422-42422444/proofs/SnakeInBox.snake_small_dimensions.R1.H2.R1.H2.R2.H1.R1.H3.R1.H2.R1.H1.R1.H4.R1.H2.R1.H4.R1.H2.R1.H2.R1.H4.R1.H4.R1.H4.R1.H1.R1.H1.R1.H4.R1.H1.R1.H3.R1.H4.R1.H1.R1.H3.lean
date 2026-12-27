import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s36841 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 7231844335302459260950) (lf 90117)) (node (lf 2080595991) (lf 954846689523990552) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1035927976699035702) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 1103512762401538096) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10268778629) (lf 1080949681804935196) (lf 7969885240535582031904) (lf 10268778629)) (node (lf 10773348923200854310916) (lf 7527136358968959959068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745161) (lf 981890277923422272) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177933) (lf 7305586267904576503816) (lf 16175177933) (lf 16175177933))) (node (node (lf 1450129) (lf 9060286522) (lf 7453376422963449479230) (lf 1450129)) (node (lf 26941055131661) (lf 8412580083304722071596) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1080990361923141704) (lf 1744981) (lf 1744981)) (node (lf 15973728446) (lf 8560172030501967134728) (lf 15973728446) (lf 15973728446))) (node (node (lf 48930482233367) (lf 1026943869671735392) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282405043) (lf 8855301945472603127860) (lf 12282405043) (lf 12282405043)) (node (lf 121510733373595) (lf 1103473178103300116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 7969885229540465754124) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3539321) (lf 7969786155846221561878) (lf 1204359)) (node (lf 1318945) (lf 9150566928849641881624) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8855473083357955145782) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 1103500669518282826) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000833945388945089052676) (lf 1080958477897957420) (lf 8191237164420267802660) (lf 81000833945388945089052676)) (node (lf 125906229436549) (lf 8412634117704157593628) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 954868681233039424) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235950) (lf 7453205256490795139080) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7748434236364146507923) (lf 105557948628999) (lf 7969903275824812474438) (lf 7748434236364146507923)) (node (lf 1062946280693858444) (lf 8855355984270085161004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 1035944469642133588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681))) (node (node (lf 88520954912905) (lf 6641530511643681980440) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503578646) (lf 9150503893848021368884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 1103500666028621846) (lf 14832803997) (lf 14832803997)) (node (lf 3408201) (lf 7231817312605183361044) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 774702708119928856) (lf 8781370839695903424538) (lf 2483134469)) (node (lf 88521223381137) (lf 810733698726395932) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 125351037042746) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071984270166999206) (lf 6272523563778688778248) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 647185) (lf 954862082686615563) (lf 7969885243834116915238) (lf 647185)) (node (lf 11208532105) (lf 6715425585324827770924) (lf 11208532105) (lf 11208532105)) (node (lf 15906480269) (lf 9150611986836148224064) (lf 15906480269) (lf 15906480269)) (node (lf 811091) (lf 6494001586253917896712) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 1116998269764829248) (lf 99516071190661) (lf 99516071190661)) (node (lf 11745452199) (lf 1116987273641803820) (lf 11745452199) (lf 11745452199)) (node (lf 118761350283414) (lf 1103464381204840456) (lf 118761350283414) (lf 118761350283414)) (node (lf 3227925) (lf 6493929530858903093260) (lf 3227925) (lf 3227925))) (node (node (lf 120407194837147) (lf 7822194189957278826520) (lf 120407194837147) (lf 120407194837147)) (node (lf 2039991) (lf 8486529193584326639668) (lf 2039991) (lf 2039991)) (node (lf 1826975) (lf 1103503965234642976) (lf 1826975) (lf 1826975)) (node (lf 3490133) (lf 7305658332095684329492) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 810733703893778460) (lf 6494001599448057430048) (lf 73735)) (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 1117012562409111610) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282160193960349040712) (lf 6493920521460625080328) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1187857) (lf 1116991672963498036) (lf 8560199070791429079082) (lf 1187857)) (node (lf 1044931881714614408) (lf 819749697295401004) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16107798672) (lf 1035944469373550664) (lf 16107798672) (lf 16107798672)) (node (lf 2039929) (lf 8781415865796572561416) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 954875280248963148) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 954862082686664756) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 1103464381473275916) (lf 16711885013) (lf 16711885013)) (node (lf 3178789) (lf 7969732107153134878732) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 7822239225953552613400) (lf 86322065875085) (lf 86322065875085)) (node (lf 532533) (lf 1026920777309962294) (lf 532533) (lf 532533)) (node (lf 1859683) (lf 1103490771497566246) (lf 1859683) (lf 1859683)) (node (lf 3375461) (lf 7969885233938512265236) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3506545) (lf 8781370837496880168982) (lf 155659)) (node (lf 6375596055) (lf 83569997840408) (lf 6375596055) (lf 6375596055)) (node (lf 12953575585) (lf 918834386655871030) (lf 12953575585) (lf 12953575585)) (node (lf 128108474179749) (lf 1103509464806129726) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 106507) (lf 810742494416699403) (lf 8560199065293870940192) (lf 106507)) (node (lf 99517413499043) (lf 8486367050803601473564) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 105560230395968) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 8559964864919107715080) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 119852807700491) (lf 7453376426261984362564) (lf 1812127763)) (node (lf 26941055082509) (lf 9150449846254446313516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 8265096220299510841420) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 8191246156226359771144) (lf 3227907) (lf 3227907))) (node (node (lf 48929945329673) (lf 1035953265466703883) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388627) (lf 981883680853655604) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 1103489670777962516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522871) (lf 8560199054298754662412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3383707) (lf 8191237156723686408214) (lf 1335435)) (node (lf 53330676293661) (lf 8855464059666025971736) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 954868679756480570) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1103503968992739416) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293082253) (lf 819754091852234763) (lf 8560181053094384680996) (lf 95118293082253)) (node (lf 56628540137507) (lf 8855392004271011168284) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495237412451287052) (lf 8412697187890150195264) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792662138928) (lf 8781370829800298774536) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46732801155093) (lf 954868683179196480) (lf 8781623065464292442182) (lf 46732801155093)) (node (lf 4228259887) (lf 8855392013067104190508) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 8855473103149164445786) (lf 14967054547) (lf 14967054547)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 14563877013) (lf 702645109585575960) (lf 14563877013) (lf 14563877013)) (node (lf 12819292327) (lf 954862084163272756) (lf 12819292327) (lf 12819292327)) (node (lf 12913153249393756454942) (lf 1103469879971020826) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195211) (lf 6125039689778361270292) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 83572212318232) (lf 7969876230037792391194) (lf 4630814725)) (node (lf 123705863938193) (lf 7822230220953321111580) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 136347495497786) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 7305541231908302716936) (lf 1908841) (lf 1908841))) (node (node (lf 647215) (lf 1026919677798285323) (lf 8560262118987189125158) (lf 647215)) (node (lf 15637815463) (lf 7527082324569524437036) (lf 15637815463) (lf 15637815463)) (node (lf 5302214727) (lf 1080969471202246720) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7453232278088559411208) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 116553870278663) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452263) (lf 819754093060210740) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 1103473177297993736) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 6272586616372495335436) (lf 3277079) (lf 3277079))) (node (node (lf 981871590655615114) (lf 810731499703140376) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2039989) (lf 1035926877456089140) (lf 2039989) (lf 2039989)) (node (lf 1585320401457315872) (lf 1103475378200330276) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440987) (lf 7231889370199221420052) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 85765799510027) (lf 7969759139746015428640) (lf 1122439)) (node (lf 11208532131) (lf 864776894657544220) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 1035953265466703930) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 7453151213295266594824) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731785) (lf 864791193073483830) (lf 7969876242132420296752) (lf 2214731785)) (node (lf 58827831861283) (lf 918828887084318764) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107603027) (lf 1008926169741606984) (lf 6107603027) (lf 6107603027)) (node (lf 206716307046488) (lf 7453277314084833198088) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10256632915856606773254) (lf 1080976069815566412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174686381) (lf 1035926877187293236) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 1103473177566429196) (lf 16711884953) (lf 16711884953)) (node (lf 3211559) (lf 7453250294686092181516) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682637) (lf 954846689523875864) (lf 121506840682637) (lf 121506840682637)) (node (lf 434205) (lf 864791188845625398) (lf 434205) (lf 434205)) (node (lf 15504023779) (lf 1103512761730449446) (lf 15504023779) (lf 15504023779)) (node (lf 3506533) (lf 7969903248337021779988) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 7305649325995941199894) (lf 548883)) (node (lf 12819112095) (lf 918817893981454360) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 1103503967650562116) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155211) (lf 94567328596012) (lf 7305658340891777351716) (lf 1155211)) (node (lf 11611185285) (lf 954848888547246108) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 8043699256020504772672) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 7305604282303086018568) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 126450682773515) (lf 8781541999571487998020) (lf 10403094675)) (node (lf 130303739125925) (lf 1008900880974020652) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530437) (lf 8412724216084984234060) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326211) (lf 8191264170624869285896) (lf 3326211) (lf 3326211))) (node (node (lf 10268893333) (lf 1117018061242564708) (lf 10268893333) (lf 10268893333)) (node (lf 12148170917) (lf 98963160629300) (lf 12148170917) (lf 12148170917)) (node (lf 15101305051) (lf 1103512760522489876) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 125353386082315) (lf 8191246163922941165590) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 9150666008041444212760) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 42336097181763) (lf 1035933474257109050) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407277777095) (lf 1103512765488545886) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835717) (lf 864790093561856052) (lf 8781415882289246978086) (lf 112711552835717)) (node (lf 10847144912193109417990) (lf 8412724189696705167388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906480331) (lf 9150566950839874437184) (lf 15906480331) (lf 15906480331)) (node (lf 132507192074417) (lf 7010501413119470108680) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83418980732527781374738436) (lf 1026926277485690944) (lf 8560289168072744091736) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 14967054487) (lf 9150666047623862812768) (lf 14967054487) (lf 14967054487)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 14563877001) (lf 8486204919017992585240) (lf 14563877001) (lf 14563877001)) (node (lf 105015642742935) (lf 8486484157588052852788) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321435) (lf 1103500666297057306) (lf 15101321435) (lf 15101321435)) (node (lf 3375437) (lf 7969714097152671875092) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 954846692946640920) (lf 7969903251635556663322) (lf 13221568645)) (node (lf 7084274890716363292816) (lf 8486313007608072929308) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 954875284410613892) (lf 1080976068271767610) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642343) (lf 8559919828922833928200) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302673) (lf 1035926879670681652) (lf 7305793452179133595690) (lf 1302673)) (node (lf 15637815461) (lf 8412526040109193527340) (lf 15637815461) (lf 15637815461)) (node (lf 7449731143) (lf 1026932871938015304) (lf 7449731143) (lf 7449731143)) (node (lf 134155586912434) (lf 8781397851398063046664) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 7822122132367603810436) (lf 125353386082376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672337) (lf 8264961099116549947444) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972287513) (lf 1103489669972656136) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162395) (lf 6493974566855176880140) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 8264952076524132401176) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039961) (lf 1116991671688314932) (lf 2039961) (lf 2039961)) (node (lf 15101321433) (lf 1103490771363348516) (lf 15101321433) (lf 15101321433)) (node (lf 3244383) (lf 7969786154746709934100) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122313) (lf 85771235688476) (lf 8560081971703559094304) (lf 1122313)) (node (lf 11476983971) (lf 981870486714007580) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 126450951569466) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712081641) (lf 8781316786604770230280) (lf 16712081641) (lf 16712081641))) (node (node (lf 10805715085) (lf 1026920779927552054) (lf 7969885249331675054128) (lf 10805715085)) (node (lf 783720904639398026) (lf 1026915279751823404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 1026943867054456904) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 8781442887394336833544) (lf 2007261) (lf 2007261))) (node (node (lf 12282159251) (lf 1035944471588290644) (lf 12282159251) (lf 12282159251)) (node (lf 12953460881) (lf 864790089333997620) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454554264) (lf 1103490769752735756) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326247) (lf 7305703363693911605260) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489084556) (lf 1080947480969297944) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732417495893935505438) (lf 8412580088802280210486) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 1103509463463952426) (lf 15504007331) (lf 15504007331)) (node (lf 3391851) (lf 8560262109091584475156) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 7969741119849947774998) (lf 1138821)) (node (lf 14966579355) (lf 8486457120597125791768) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 65428391796839) (lf 1103500669249847366) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1155085) (lf 1026915282369413164) (lf 7305703376888051138596) (lf 1155085)) (node (lf 15369281669) (lf 1035913683047874588) (lf 15369281669) (lf 15369281669)) (node (lf 112163810721930) (lf 9150503900445091135552) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175194343) (lf 6493974564656153624584) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 131950455947322) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 792728653582860428) (lf 1080958476085690412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237781) (lf 8855446078252865290324) (lf 121510599237781) (lf 121510599237781)) (node (lf 3547567) (lf 8781623031379431981064) (lf 3547567) (lf 3547567))) (node (node (lf 119307817394327) (lf 1117019160754192486) (lf 119307817394327) (lf 119307817394327)) (node (lf 1098977826827436180) (lf 8265060178308352278580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 1103478675795738646) (lf 15101305045) (lf 15101305045)) (node (lf 3227975) (lf 7969669061156398088212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 136348502523915) (lf 6051252716781923729434) (lf 1409359877)) (node (lf 106113677910173) (lf 7084324429206577840156) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 112155286896698) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 5682227753418909384712) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 98965375221812) (lf 7969876236634862157862) (lf 7527046280383705464964)) (node (lf 15503646887) (lf 9150611967044938924060) (lf 15503646887) (lf 15503646887)) (node (lf 14832738501) (lf 9150593972437638709312) (lf 14832738501) (lf 14832738501)) (node (lf 16175145137) (lf 7969732104954111623176) (lf 16175145137) (lf 16175145137))) (node (node (lf 117108525670547) (lf 105560230330379) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 1035922479409578028) (lf 11879702699) (lf 11879702699)) (node (lf 14161600663) (lf 1080990361923174502) (lf 14161600663) (lf 14161600663)) (node (lf 3293455) (lf 8559955859918876213260) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 6641602569237720039448) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581239) (lf 8412724202890844700724) (lf 1581239) (lf 1581239)) (node (lf 15101321375) (lf 1103489671583268896) (lf 15101321375) (lf 15101321375)) (node (lf 3375445) (lf 6493992585651732906004) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 1035911486239457304) (lf 7010501426313609642016) (lf 11074183301)) (node (lf 8265006124671624741008) (lf 819740897981153308) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1026937276964839556) (lf 116555346772026) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454227529) (lf 5903624711100845686792) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302663) (lf 1080962874132037643) (lf 7969885246033140170794) (lf 1302663)) (node (lf 1450121) (lf 9150395803058917769260) (lf 1450121) (lf 1450121)) (node (lf 16174915729) (lf 1117004865827602504) (lf 16174915729) (lf 16174915729)) (node (lf 2007221) (lf 7305676339897124077576) (lf 2007221) (lf 2007221))) (node (node (lf 7822230220957885309060) (lf 126453166161992) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 9150404814656219037748) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 1103503963624030216) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178785) (lf 8191075021639542636556) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 8855247886883911794712) (lf 18143888187405) (lf 18143888187405)) (node (lf 532539) (lf 918834384642457654) (lf 532539) (lf 532539)) (node (lf 123709890961569) (lf 1103509463061299236) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408225) (lf 8191237155624174780436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760533807327459983364) (lf 1026906486007955484) (lf 7969876233336327274528) (lf 79791760533807327459983364)) (node (lf 15235113123) (lf 85769020981276) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 136347495776314) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098538) (lf 6124994647185017716744) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456905) (lf 1116992772206690358) (lf 8191327243009885143088) (lf 11879456905)) (node (lf 95668988559498) (lf 1116987273641410604) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728707) (lf 1035953265466703944) (lf 1728707) (lf 1728707)) (node (lf 1949918) (lf 7305793433487435923464) (lf 1949918) (lf 1949918))) (node (node (lf 18143619768341) (lf 1026940571136852058) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 8265006135112823734324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224275482) (lf 1103509461450686476) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 7969876222341210996748) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 8265006119719660945432) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 9150449851752004452406) (lf 12953575583) (lf 12953575583)) (node (lf 1603338648727339076) (lf 1103492971191943216) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162479) (lf 7231817313704694988822) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 7305631311597431685142) (lf 155653)) (node (lf 4228112411) (lf 1008889885857742872) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 100062672257078) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681061) (lf 1103489673596534846) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10268844169) (lf 1116978478555529244) (lf 8191246169420499304480) (lf 10268844169)) (node (lf 11611185315) (lf 7822284264148849655836) (lf 11611185315) (lf 11611185315)) (node (lf 12101532535098123534404) (lf 1008911876090298432) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175177901) (lf 7453160220494521352200) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 9328721978) (lf 7969885257028256448574) (lf 1204243)) (node (lf 3020251173) (lf 8486367059599694495788) (lf 3020251173) (lf 3020251173)) (node (lf 48933972369477) (lf 1117019159478976584) (lf 48933972369477) (lf 48933972369477)) (node (lf 3162371) (lf 8781532959386884407304) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346057) (lf 1035951068658057312) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170915) (lf 9150449850652492824628) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 1103475377126588436) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 8191246158425383026700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3187075) (lf 7305793441184017317910) (lf 1335431)) (node (lf 53328528793625) (lf 8412724187497681911832) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624729795) (lf 1080963973644107830) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1103503968053215306) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 1116987274648551468) (lf 7453376408669798318116) (lf 81000834017446539126980612)) (node (lf 8412526040113556504708) (lf 9150503880653881835548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 182524098199620) (lf 8855392024062220468288) (lf 182524098199620) (lf 182524098199620)) (node (lf 1974385) (lf 7969714090555602108424) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 105562176553024) (lf 8560199086184591867974) (lf 1220629)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 8855473099850629562452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 5903624713299868942348) (lf 3293449) (lf 3293449))) (node (node (lf 10805780629) (lf 6715317487938654404632) (lf 10805780629) (lf 10805780629)) (node (lf 11437512780695877238806) (lf 8265096207105371308084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 1103503964563554326) (lf 14832738461) (lf 14832738461)) (node (lf 3457353) (lf 7305604288900155785236) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 810731504870522904) (lf 7969759136447480545306) (lf 4630618117)) (node (lf 106113677893785) (lf 7084360458003596869660) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907840311491) (lf 126450682888250) (lf 125907840311491) (lf 125907840311491)) (node (lf 1044962122311188646) (lf 6493884492663606050824) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 253963) (lf 954862086377865268) (lf 8560181054193896308774) (lf 253963)) (node (lf 15637733541) (lf 810742494819418156) (lf 15637733541) (lf 15637733541)) (node (lf 121509793800333) (lf 1035933474525855808) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 7010510420318724866056) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108257235077) (lf 1116998270033264704) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226795) (lf 9150666019036560490540) (lf 12819226795) (lf 12819226795)) (node (lf 122060287819926) (lf 1103466580228128776) (lf 122060287819926) (lf 122060287819926)) (node (lf 3162391) (lf 7231799293808627335180) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 8264916047727113371672) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581237) (lf 1026919678201331764) (lf 1581237) (lf 1581237)) (node (lf 1843297) (lf 1103509462792863776) (lf 1843297) (lf 1843297)) (node (lf 3277145) (lf 8191102047635353419796) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 810733698323546123) (lf 7231871362397781671968) (lf 188423)) (node (lf 2886000675) (lf 8486322014807327686684) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1026943867054456890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 7010429355525432049672) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1140957193) (lf 100059450884103) (lf 8560262121186212380714) (lf 1140957193)) (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 131956429389968) (lf 116555346772040) (lf 131956429389968) (lf 131956429389968)) (node (lf 1693419988264484952) (lf 7010555456314998652936) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256524826167014998022) (lf 1026932874287022156) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132504104607919) (lf 981883680853540916) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564368537) (lf 1103466580496564236) (lf 14564368537) (lf 14564368537)) (node (lf 3195173) (lf 7231871351402665394188) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230797) (lf 8412535036313332006936) (lf 121506572230797) (lf 121506572230797)) (node (lf 532525) (lf 1035927976698921014) (lf 532525) (lf 532525)) (node (lf 6913040483) (lf 1103500667102363686) (lf 6913040483) (lf 6913040483)) (node (lf 3391845) (lf 8191246162823429537812) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 6272631657866327261206) (lf 286731)) (node (lf 6375858207) (lf 1080947480969412632) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 8855355989767643299894) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 1103490773510832196) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 221195) (lf 810742500255236140) (lf 8560262115688654241824) (lf 221195)) (node (lf 125905692565667) (lf 864776897476165660) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1080969471201968192) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080994217999302828) (lf 5903651732698609958920) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3422740499) (lf 123154631229498) (lf 7969885260326791331908) (lf 3422740499)) (node (lf 97318390292645) (lf 918828887084433452) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 954875278302806092) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 8560181037701221892104) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233353) (lf 1035953267949748324) (lf 48930482233353) (lf 48930482233353)) (node (lf 819754100241744018) (lf 1008905279020531764) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 999920078253801626) (lf 1103490770289606676) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391803) (lf 8191327223218675843084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 83571943604235) (lf 8560172038198548529174) (lf 1597579)) (node (lf 53328528744465) (lf 9150611964845915668504) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235375299) (lf 981890277923356730) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 1103509466550960216) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479126669) (lf 819754097556504628) (lf 7969903257133114802212) (lf 112710479126669)) (node (lf 10846928735012479320070) (lf 9150539909450900865052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 182524098150412) (lf 8486484164185122619456) (lf 182524098150412) (lf 182524098150412)) (node (lf 202317723664432) (lf 6125057697579801018376) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 46732801187861) (lf 954868683447631936) (lf 8560289158177139441734) (lf 46732801187861)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 14564352199) (lf 1026943867457142880) (lf 14564352199) (lf 14564352199)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301))) (node (node (lf 10805780617) (lf 7822122132363240767512) (lf 10805780617) (lf 10805780617)) (node (lf 12819292311) (lf 8855392017465150701620) (lf 12819292311) (lf 12819292311)) (node (lf 1576312652513886238) (lf 1103489671180615706) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3244363) (lf 7231844334202947633172) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 864774700399067160) (lf 8560172040397571784730) (lf 9463472261)) (node (lf 123708011454621) (lf 8043591149838238384156) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 954875276826345530) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 7453115184498247565320) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370723245044590002182) (lf 1026919680415924276) (lf 7305703380186586021930) (lf 81605370723245044590002182)) (node (lf 1368201) (lf 7822230229749414133804) (lf 1368201) (lf 1368201)) (node (lf 6375989323) (lf 9150666030031676768320) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7969741112153366380552) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 116553870278667) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 7527091336166825705524) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 1103475376321282056) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 7305604284502109274124) (lf 3293463) (lf 3293463))) (node (node (lf 981870491076804746) (lf 7084360455804573614104) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581209) (lf 8855473082258443518004) (lf 1581209) (lf 1581209)) (node (lf 1585320401457315872) (lf 1103478676735262756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473755) (lf 7969759133148945661972) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 85771235573788) (lf 8560054950105794822176) (lf 1237127)) (node (lf 11476967587) (lf 85766739279900) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 125351439925306) (lf 15503777987) (lf 15503777987)) (node (lf 16712016103) (lf 7969660047360073564168) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 954863185621057590) (lf 8191237171017337569328) (lf 3288473609)) (node (lf 90067113590792198824411146) (lf 954857684640153644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 1035947767908483144) (lf 5704933395) (lf 5704933395)) (node (lf 16712016089) (lf 7969786148149640167432) (lf 16712016089) (lf 16712016089))) (node (node (lf 10671562903) (lf 1117004867103031372) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766673) (lf 98963160514612) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 1103475376589717516) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 7969759128750899150860) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 1008889885857628184) (lf 121506572181645) (lf 121506572181645)) (node (lf 368669) (lf 7527136373262611120182) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 1103478677137915946) (lf 15369789635) (lf 15369789635)) (node (lf 3424615) (lf 8191264177221939052564) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 7969732112650693017622) (lf 548899)) (node (lf 14966595743) (lf 9150503878454858579992) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8855419040162426601526) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 1103509465208782916) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1269899) (lf 864785695783780396) (lf 7305676355290286866468) (lf 1269899)) (node (lf 15369347237) (lf 981870486714122268) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 8412634137495366893632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 8559982879317617229832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 126453166161978) (lf 7969903274725300846660) (lf 12013707411)) (node (lf 130304007577765) (lf 1026915279751938092) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 9150611993433217990732) (lf 119311307530389) (lf 119311307530389)) (node (lf 3449251) (lf 8560199052099731406856) (lf 3449251) (lf 3449251))) (node (node (lf 119307280507029) (lf 126450951569419) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170901) (lf 1080962874132201524) (lf 12148170901) (lf 12148170901)) (node (lf 14832853205) (lf 1103469879702585366) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 5903633724897170210836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726475) (lf 8560181045397803286550) (lf 7158066364012550996100)) (node (lf 87046201075363972919820304) (lf 6641602571436743295004) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734143692867) (lf 105560230330426) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777063) (lf 1103512766159634536) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 864790088797028363) (lf 7231916401692590342182) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 8855446047466539712540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 8412724209487914467392) (lf 13758980237) (lf 13758980237)) (node (lf 16175194289) (lf 7231862342004387381256) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190675) (lf 1035933476472012864) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 8486529189186280128556) (lf 4228243495) (lf 4228243495)) (node (lf 14564253847) (lf 8855473108646722584676) (lf 14564253847) (lf 14564253847)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 7969714099905612644488) (lf 702645111867277336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855784546461073558) (lf 981883681927544884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101321435) (lf 1103472079396962336) (lf 15101321435) (lf 15101321435)) (node (lf 3391821) (lf 8191075026037589147668) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 954846693215076376) (lf 8560262112390119358490) (lf 10000375941)) (node (lf 8264866511433774596240) (lf 810733701947621404) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1026932878448541828) (lf 1117004865827602490) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243913) (lf 8781280757807751200776) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433745) (lf 98965107064884) (lf 7453367404769078444074) (lf 1433745)) (node (lf 1351817) (lf 8486313016404165951532) (lf 1351817) (lf 1351817)) (node (lf 7449862223) (lf 1035940071326974024) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 6494019600652427411464) (lf 2040053) (lf 2040053))) (node (node (lf 7822230220957885309074) (lf 125351037042699) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681342992) (lf 8486322028001467220020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865689) (lf 1103490769484300296) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 7231844329804901122060) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 8412526029114077249560) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116998272919437464) (lf 9150666023434607001652) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123710025179297) (lf 1103492970386636836) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277151) (lf 7305793440084505690132) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852209157) (lf 954848891969896476) (lf 8560145022098342395936) (lf 40133852209157)) (node (lf 12013854883) (lf 1008892084880883740) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 1080990361923141690) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 5682272789415183171592) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 8560181059691454447664) (lf 11879456909)) (node (lf 783720904639398026) (lf 1035922479140782124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 123152416637000) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 7305766411889671651336) (lf 1941725) (lf 1941725))) (node (node (lf 12282224791) (lf 1035944469373550603) (lf 12282224791) (lf 12282224791)) (node (lf 16174817457) (lf 7527136372163099492404) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 1103492968776024076) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 7969786150348663422988) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 1116976278525132824) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732412989545260630046) (lf 8486367065097252634678) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1035953273856082082) (lf 1103486374122078256) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3441003) (lf 8560289130689348747284) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 6494019608349008805910) (lf 1204357)) (node (lf 12819095703) (lf 954846691000483864) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1026920777712959542) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1103503967784779846) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42333143932933) (lf 1035922479140667403) (lf 7453277329477995986980) (lf 42333143932933)) (node (lf 99517413499013) (lf 85769021095964) (lf 99517413499013) (lf 99517413499013)) (node (lf 119860459298954) (lf 8265096213702441074752) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507192058031) (lf 7010483398720960593928) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 131950724382778) (lf 8781623064364780814404) (lf 14161207443)) (node (lf 1062946280693907620) (lf 1116987273641525292) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 9150593983432754987092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 8560289124092278980616) (lf 3178761) (lf 3178761))) (node (node (lf 10268893321) (lf 136348770959466) (lf 10268893321) (lf 10268893321)) (node (lf 1499191) (lf 8412634130898297126964) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 1103489670912180246) (lf 15101305037) (lf 15101305037)) (node (lf 3260743) (lf 8191029990041315360788) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 702645113813434392) (lf 6125039693076896153626) (lf 2483101701)) (node (lf 123705863954589) (lf 774704902646890524) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 116553870278714) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 5903588682303826657288) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 918833285130780683) (lf 8191237165519779430438) (lf 7527046286980976582794)) (node (lf 8486322024707295297670) (lf 8855473069064303984668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480325) (lf 8486529200181396406336) (lf 15906480325) (lf 15906480325)) (node (lf 1085498367919587504) (lf 8560027915313891016712) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283283) (lf 105562445267008) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 8855473077860397006892) (lf 11879702695) (lf 11879702695)) (node (lf 14966907031) (lf 9150666050922397696102) (lf 14966907031) (lf 14966907031)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 774702702684110872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953510041) (lf 1008905279691817012) (lf 12953510041) (lf 12953510041)) (node (lf 15101321375) (lf 1103490771094913056) (lf 15101321375) (lf 15101321375)) (node (lf 3391829) (lf 7305649324896429572116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 1080947482513244184) (lf 7231862355198526914592) (lf 13221666949)) (node (lf 8265006124671490523280) (lf 7084369465202851627036) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 1080980466318344250) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 6051198663690790535176) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433735) (lf 1080962875944468532) (lf 8560181056392919564330) (lf 1433735)) (node (lf 1908913) (lf 819749694074175532) (lf 1908913) (lf 1908913)) (node (lf 16175079569) (lf 981901273039798344) (lf 16175079569) (lf 16175079569)) (node (lf 8121147495) (lf 7453250292487068925960) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 9329000520) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 864790088797077556) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426767385) (lf 1103509461182251016) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211553) (lf 8560009903114404757516) (lf 3211553) (lf 3211553))) (node (node (lf 2214830101) (lf 9150395792063801491480) (lf 2214830101) (lf 2214830101)) (node (lf 483381) (lf 954863182198292534) (lf 483381) (lf 483381)) (node (lf 15101304993) (lf 1103478676869480486) (lf 15101304993) (lf 15101304993)) (node (lf 3440993) (lf 8560172037099036901396) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205138888510980100) (lf 1026906486276390940) (lf 8191237162221244547104) (lf 9740205138888510980100)) (node (lf 1351717) (lf 1080949679992553500) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1117024657037197370) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630363545428901930) (lf 6493929528659879837704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187977) (lf 1116992772475125814) (lf 8781623053369664536624) (lf 1187977)) (node (lf 1417261) (lf 864785691287486508) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1080989262411497544) (lf 1728659) (lf 1728659)) (node (lf 1949886) (lf 7453367386077380771848) (lf 1949886) (lf 1949886))) (node (node (lf 13745439023113) (lf 1035947767908483083) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 8412580087702768582708) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 1103464382010146836) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 8191237151226128269324) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 8412580072309605793816) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 918834384642572342) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727339044) (lf 1103500667773452336) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3285391) (lf 7305604289999667413014) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 7969714098252183502870) (lf 286725)) (node (lf 6375596059) (lf 1026904284635660312) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 1080963973643829302) (lf 4362477601) (lf 4362477601)) (node (lf 125909316706469) (lf 1103490773108179006) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 684626317392527492) (lf 1116978478823964700) (lf 8560181050895361425440) (lf 684626317392527492)) (node (lf 12148056227) (lf 8265006121918684200988) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098123534344) (lf 1026926274868215872) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906676941) (lf 7969669054559328321544) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 112155286781963) (lf 8560181067388035842110) (lf 1543675923)) (node (lf 24741897609229) (lf 864785693569187884) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 136347495776328) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 7453376393276635529224) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 1117015861950873696) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 918833285130944564) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 1103478675661520916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 8560181039900245147660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3219847) (lf 7453367393773962166294) (lf 1597575)) (node (lf 35736342732825) (lf 8855446045267516456984) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 105557948629050) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 1103509465611436106) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000834017453136398098442) (lf 1116987274916986924) (lf 7969885242734605287460) (lf 81000834017453136398098442)) (node (lf 1368103) (lf 8412670146501176623132) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 9150539929242110165056) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856913457) (lf 8191075019440519381000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 105557948629003) (lf 8191327255104513048646) (lf 29139004497941)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 9150666041026793046100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 119307817394325) (lf 702645108646051864) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282388647) (lf 8412670159695316156468) (lf 12282388647) (lf 12282388647)) (node (lf 8265136760400524181660) (lf 1103509462121775126) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490121) (lf 7969687075554907602964) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 810731505138958360) (lf 7305703371390492999706) (lf 2483200005)) (node (lf 123705863938201) (lf 810733699665920028) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182403) (lf 7114129466) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071984270166769830) (lf 7010393326728413020168) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 385055) (lf 981883680853491723) (lf 8560199068592405823526) (lf 385055)) (node (lf 1450151) (lf 7084360466799689891884) (lf 1450151) (lf 1450151)) (node (lf 130305886822541) (lf 8855473088855513284672) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 7231871349203642138632) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 112159246352456) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 819754092120686644) (lf 16040452267) (lf 16040452267)) (node (lf 122059885166742) (lf 1103469878763061256) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211543) (lf 7305586270103599759372) (lf 3211543) (lf 3211543))) (node (node (lf 711654513434574986) (lf 9150359763266782461976) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953493657) (lf 8855464075059188760628) (lf 12953493657) (lf 12953493657)) (node (lf 53332690018337) (lf 1103512761327796256) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359067) (lf 8781397857995132813332) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 7305658338692754096160) (lf 319495)) (node (lf 3422871587) (lf 819740901202378780) (lf 3422871587) (lf 3422871587)) (node (lf 12027736542807803314182) (lf 123152416636986) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257893) (lf 7231790284410349322248) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731789) (lf 100059450884107) (lf 7305766433879904206896) (lf 2214731789)) (node (lf 58827831877675) (lf 864785690750566444) (lf 58827831877675) (lf 58827831877675)) (node (lf 16107962512) (lf 1080980466318344264) (lf 16107962512) (lf 16107962512)) (node (lf 206716307161192) (lf 7231916385199915925512) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256632912558071889926) (lf 1026932874555457612) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953460909) (lf 1008905279020417076) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 1103469879031496716) (lf 16711950553) (lf 16711950553)) (node (lf 3227941) (lf 7305658327697637818380) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 864774695634288664) (lf 88521223348365) (lf 88521223348365)) (node (lf 532509) (lf 100062672142390) (lf 532509) (lf 532509)) (node (lf 7181475939) (lf 1103503965637296166) (lf 7181475939) (lf 7181475939)) (node (lf 3424613) (lf 8560181044298291658772) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 6493992586751244533782) (lf 548875)) (node (lf 10805829787) (lf 1116976278525247512) (lf 10805829787) (lf 10805829787)) (node (lf 12953460897) (lf 954863183674900534) (lf 12953460897) (lf 12953460897)) (node (lf 9003074085041039229124) (lf 1103492972534120516) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 352267) (lf 819749699509993516) (lf 8560289137286418513952) (lf 352267)) (node (lf 125906229436579) (lf 8855301932278463594524) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 1116998268757803072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 6125012661583527231496) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 125351036928011) (lf 8191246189211708604484) (lf 5570224147)) (node (lf 97318390292621) (lf 954857684640268332) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544182333624451366932) (lf 9150539935839179931724) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293443) (lf 8781541966586139164680) (lf 3293443) (lf 3293443))) (node (node (lf 10330573015638421438472) (lf 1080989264223535204) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1482805) (lf 1026919677798449204) (lf 1482805) (lf 1482805)) (node (lf 990912328639266970) (lf 1103500665894404116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162431) (lf 8560262104693537964044) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 112159246352395) (lf 8781532967083465801750) (lf 1335443)) (node (lf 53330676293657) (lf 8855473066865280729112) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 1008911876090232890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 1103512765085892696) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552868493) (lf 98959939239947) (lf 8191327236412815376420) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 8855419025868775440412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980293) (lf 981890278997311552) (lf 13758980293) (lf 13758980293)) (node (lf 16175194349) (lf 6272631650169745866760) (lf 16175194349) (lf 16175194349))) (node (node (lf 46732801122309) (lf 1026926274868150279) (lf 8191327257303536304202) (lf 46732801122309)) (node (lf 3154468903) (lf 8855419034664868462636) (lf 3154468903) (lf 3154468903)) (node (lf 14564352151) (lf 8855464099248444571744) (lf 14564352151) (lf 14564352151)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 119307817394313) (lf 8264843990133075312664) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282290327) (lf 9150539922645040398388) (lf 12282290327) (lf 12282290327)) (node (lf 1576312652513787934) (lf 1103490770692259866) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293515) (lf 7305631310497920057364) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 83572212432920) (lf 7453376403172240179226) (lf 10000343173)) (node (lf 123708011454617) (lf 8264952078723155656732) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182341) (lf 1008918473160097850) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 7969624018563054534664) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 1035926879402246196) (lf 7969786166841337839658) (lf 1187979)) (node (lf 1908903) (lf 8043591158634331406380) (lf 1908903) (lf 1908903)) (node (lf 7449731147) (lf 954875276826345544) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 8191102041038283653128) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283269) (lf 116557561364552) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 7822239241346715402292) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1103478674856214536) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 6051252709085342334988) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 810731500642664472) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 2040001) (lf 9150620987438333214772) (lf 2040001) (lf 2040001)) (node (lf 193520556769312) (lf 1103486373316771876) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162463) (lf 7231916391796985692180) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1368199) (lf 864776894657298439) (lf 7231916398394055458848) (lf 1368199)) (node (lf 12013838499) (lf 918820090991296540) (lf 12013838499) (lf 12013838499)) (node (lf 126457193447558) (lf 1080989262411497530) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175145189) (lf 8191020976244990836744) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 8560172052492199690288) (lf 3288604689)) (node (lf 90068884478223274941366282) (lf 981879282807029804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586579) (lf 119853881704520) (lf 6107586579) (lf 6107586579)) (node (lf 136905574121688) (lf 8191147077034557440008) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12282175639) (lf 1008922873824018516) (lf 12282175639) (lf 12282175639)) (node (lf 132504104607917) (lf 1080962874132086836) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622493337) (lf 1103478675124649996) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260711) (lf 8560054939110678544396) (lf 3260711) (lf 3260711))) (node (node (lf 720662262378037388) (lf 1026904284635545624) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1103490771766001706) (lf 15369789603) (lf 15369789603)) (node (lf 3342697) (lf 8560199058696801173524) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 7231871356900223533078) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 8265096191712208519192) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 8412724203990356328502) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 1103512763743715396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1400971) (lf 94562832187403) (lf 7453250307880231714852) (lf 1400971)) (node (lf 12148056197) (lf 1008892084880998428) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 918839884214009920) (lf 120410282221763) (lf 120410282221763)) (node (lf 110620845065368920025317422) (lf 6051252706886319079432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 7114014731) (lf 8560199085085080240196) (lf 14161191059)) (node (lf 130304007577741) (lf 1035922479140896812) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 8855473095452583051340) (lf 117112149942421) (lf 117112149942421)) (node (lf 3482023) (lf 8191327221019652587528) (lf 3482023) (lf 3482023))) (node (node (lf 88520954929289) (lf 126453166194790) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517816152213) (lf 1116991671688036404) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 1103472078725873686) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 7231799298206673846292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 9060565003) (lf 8560262110191096102934) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 6715389547731715719196) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505150531) (lf 1080969471201902650) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 5460866824533992112136) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 98965106786356) (lf 7305703377987562766374) (lf 6346382602072256233604)) (node (lf 15503515811) (lf 9150593952646429409308) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871749) (lf 1008911876761583680) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177961) (lf 7305649318299359805448) (lf 16175177961) (lf 16175177961))) (node (node (lf 117108257235091) (lf 1035933476740448320) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 8855464070661142249516) (lf 7449468967) (lf 7449468967)) (node (lf 14967005383) (lf 9150621013826612281444) (lf 14967005383) (lf 14967005383)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 8855139800492854706200) (lf 1269787) (lf 1269787)) (node (lf 12953510069) (lf 8855419039062914973748) (lf 12953510069) (lf 12953510069)) (node (lf 123710025195679) (lf 1103473178908606496) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457357) (lf 8560009907512451268628) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 1008889888475185176) (lf 6125057710773940551712) (lf 11074117765)) (node (lf 8265006124671624773784) (lf 8855247889082935050268) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1026937276495052932) (lf 1008922871206674490) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 5534689829625983565832) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 98963160465419) (lf 7969876238833885413418) (lf 1302667)) (node (lf 1908901) (lf 810742498040643628) (lf 1908901) (lf 1908901)) (node (lf 16175079629) (lf 112157300195400) (lf 16175079629) (lf 16175079629)) (node (lf 2007269) (lf 7010528434717234380808) (lf 2007269) (lf 2007269))) (node (node (lf 7822230218758660702340) (lf 125353654517832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126800) (lf 819754095341912116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769417) (lf 1103492968507588616) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 7305631306099873546252) (lf 3244315) (lf 3244315))) (node (node (lf 2214830107) (lf 8486313005409049673752) (lf 2214830107) (lf 2214830107)) (node (lf 34638576050203) (lf 864791188308705334) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 1103500666968145956) (lf 15101321377) (lf 15101321377)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 954848892238331932) (lf 7305793446681575456800) (lf 40133852274697)) (node (lf 15235080355) (lf 1026906483658801180) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 1117019159478976570) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 5903633718300100444168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187981) (lf 1035927979182309430) (lf 7969903263730184568880) (lf 1187981)) (node (lf 95669055742090) (lf 94565114003500) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916691) (lf 1080987063388209224) (lf 14295916691) (lf 14295916691)) (node (lf 16376496348) (lf 7453340364479616499720) (lf 16376496348) (lf 16376496348))) (node (node (lf 6715326495144419672198) (lf 1117009264881107028) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686353) (lf 7822284277342989189172) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 1103500665357533196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 8191147079233580695564) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489035404) (lf 864774696171208728) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953575607) (lf 864791191127326774) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1103489672657010736) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 5903651740395191353366) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 7231916392896497319958) (lf 1335429)) (node (lf 14966579351) (lf 8855392002071987912728) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1103509465343000646) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 1035922481624170540) (lf 7969786163542802956324) (lf 42334217805837)) (node (lf 125906229502117) (lf 1080949679992668188) (lf 125906229502117) (lf 125906229502117)) (node (lf 119860392116362) (lf 8412670166292385923136) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175194287) (lf 7231844327605877866504) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 136347495383051) (lf 8560289157077627813956) (lf 12013756563)) (node (lf 1062946280693907596) (lf 7822338316140471222316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 8855464092651374805076) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 8781695088973470040072) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507017) (lf 1117024658312331376) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638307581975) (lf 918833287144243252) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 1103490770423824406) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 8559964871516177481748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 702645114081869848) (lf 7305631313796454940698) (lf 4630585349)) (node (lf 123705863954585) (lf 9150359765465805717532) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042086981) (lf 119852807815226) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 6051162634893771505672) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 954862082686615559) (lf 8560172046994641551398) (lf 253969)) (node (lf 11879637157) (lf 1116978477548781596) (lf 11879637157) (lf 11879637157)) (node (lf 13758931085) (lf 1026926275271098432) (lf 13758931085) (lf 13758931085)) (node (lf 974947) (lf 8781388844198808289288) (lf 974947) (lf 974947))) (node (node (lf 99516339658901) (lf 1080969472745799744) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 9150620983040286703660) (lf 12819243183) (lf 12819243183)) (node (lf 122060287918278) (lf 1103458883646619656) (lf 122060287918278) (lf 122060287918278)) (node (lf 3178773) (lf 6051207673089068548108) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 7084324427007554584600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688375) (lf 8855446060660679245876) (lf 16711688375) (lf 16711688375)) (node (lf 1827035) (lf 1103492970118201376) (lf 1827035) (lf 1827035)) (node (lf 3424597) (lf 8191093040436098662420) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 1116976279532273688) (lf 7305649331493499338784) (lf 13221798021)) (node (lf 1335331) (lf 819740898920677404) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 1117009263874179130) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642313) (lf 6124985639985762959368) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433759) (lf 1116991672695062580) (lf 8781541985277836836906) (lf 1433759)) (node (lf 15637815433) (lf 7084369473998944649260) (lf 15637815433) (lf 15637815433)) (node (lf 16107962572) (lf 1008922871206674504) (lf 16107962572) (lf 16107962572)) (node (lf 8121147447) (lf 8191120055436793167880) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 131950724382792) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849709) (lf 98960878813236) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691792317210304249880) (lf 1103512759717183496) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244321) (lf 7305649320498383061004) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 7084369463003828371480) (lf 1946329101) (lf 1946329101)) (node (lf 483373) (lf 981884780365168694) (lf 483373) (lf 483373)) (node (lf 15101272225) (lf 1103486373450989606) (lf 15101272225) (lf 15101272225)) (node (lf 3490145) (lf 8781532965983954173972) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205143286557491204) (lf 1035913685262712860) (lf 8560172043696106668064) (lf 9740205143286557491204)) (node (lf 55528894341157) (lf 1116978477548388380) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 918839882200711232) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 7010438362724686807048) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879587985) (lf 105557411708939) (lf 7305793463174249873470) (lf 11879587985)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1117018059967332424) (lf 14698569923) (lf 14698569923)) (node (lf 1818814) (lf 7969876220142187741192) (lf 1818814) (lf 1818814))) (node (node (lf 48929945346069) (lf 1117012563684425818) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959857203) (lf 8486367063997741006900) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 1103469879568367636) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 8560172032700990390284) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 864774698452910104) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 954863182198407222) (lf 12819292319) (lf 12819292319)) (node (lf 1603338648727093284) (lf 1103503966308384816) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309935) (lf 8781343815899115896854) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 8560009908611962896406) (lf 548869)) (node (lf 4228112407) (lf 1035911484024619032) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 1116992771199664182) (lf 12953575601) (lf 12953575601)) (node (lf 130307766132933) (lf 1103500668712976446) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1138699) (lf 810742499986800684) (lf 7969903254934091546656) (lf 1138699)) (node (lf 15369281699) (lf 8412580074508629049372) (lf 15369281699) (lf 15369281699)) (node (lf 12101532535098123517960) (lf 1035933474257174592) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676909) (lf 8191029983444245594120) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 116553870163979) (lf 7969903271426765963326) (lf 1812111379)) (node (lf 3288703013) (lf 8855301941074556616748) (lf 3288703013) (lf 3288703013)) (node (lf 48933972254741) (lf 1117024657037197384) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7969885227341442498568) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233365) (lf 1035953267681312868) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282388643) (lf 954862082686779444) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 1103486372243030036) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3359031) (lf 7969903243938975268876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7969876227838769135638) (lf 1204363)) (node (lf 53328528777241) (lf 9150593950447406153752) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235342531) (lf 918839882200645690) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 1103512764146368586) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017453136196747268) (lf 819754097288069172) (lf 8191246171619522560036) (lf 81000834017453136196747268)) (node (lf 30239724199971) (lf 8486457122796149047324) (lf 30239724199971) (lf 30239724199971)) (node (lf 182524098199564) (lf 8265123235300205346880) (lf 182524098199564) (lf 182524098199564)) (node (lf 202317723713640) (lf 8560009900915381501960) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 46731190542357) (lf 105562444988480) (lf 8560262136579375169606) (lf 46731190542357)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 8412724223781565628506) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 10268876937) (lf 7084252369413516525592) (lf 10268876937) (lf 10268876937)) (node (lf 12282388631) (lf 8486457135990288580660) (lf 12282388631) (lf 12282388631)) (node (lf 1826911) (lf 1103512760656707606) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 8191048004439824875540) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 819738704125280280) (lf 7305793443383040573466) (lf 4630683653)) (node (lf 106113677893777) (lf 7527082315773431414812) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 131948912115770) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 7231754255613330292744) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 1008905281637974068) (lf 8191327237512327004198) (lf 647199)) (node (lf 11879637129) (lf 810742495758942252) (lf 11879637129) (lf 11879637129)) (node (lf 8707854107422429315212) (lf 9150620994035402981440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 7305658325498614562824) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 112159514787912) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226791) (lf 7084369478396991160372) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 1103472077786349576) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 7969669056758351577100) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 6715425574329711493144) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1482905) (lf 9150611980239078457396) (lf 1482905) (lf 1482905)) (node (lf 193520556818520) (lf 1103473179177041956) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391835) (lf 6494019607249497178132) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 819740903148535836) (lf 8560036935707285307424) (lf 581639)) (node (lf 6644097059) (lf 8855256896282189807644) (lf 6644097059) (lf 6644097059)) (node (lf 12027736546106405347334) (lf 1117015860944044090) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136905372803303) (lf 7305577260705321746440) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473613) (lf 100064886734902) (lf 7305793455477668479024) (lf 3288473613)) (node (lf 58827831894059) (lf 94562832302124) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 1117009263874179144) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 7305703361494888349704) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256632915856673923078) (lf 1035940071326973963) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11879686289) (lf 1026919677798334516) (lf 11879686289) (lf 11879686289)) (node (lf 15101272217) (lf 1103472078054785036) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 8560036924712169029644) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 83567716024344) (lf 121506840682645) (lf 121506840682645)) (node (lf 434221) (lf 1080963973643714614) (lf 434221) (lf 434221)) (node (lf 7181492323) (lf 1103509463195516966) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 8781541973183208931348) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 7231862349700968775702) (lf 286739)) (node (lf 10805829783) (lf 7822338305145354944536) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 8855392018564662329398) (lf 106115624206496) (lf 106115624206496)) (node (lf 9003074085041039229092) (lf 1103500669115629636) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 614411) (lf 94561892663307) (lf 8781695102167609573408) (lf 614411)) (node (lf 12148121765) (lf 9150449837458353291292) (lf 12148121765) (lf 12148121765)) (node (lf 99740291179273090748661770) (lf 7822338327135587500096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 7010456377123196321800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 125353654517818) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 95119232770189) (lf 981879282807144492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 8412697194487219961932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163))) (node (node (lf 88520954929301) (lf 1117018060974129252) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387137825643986964) (lf 1035926877187407924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999919527894007962) (lf 1103509461987557396) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244351) (lf 8560289126291302236172) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 116557292929035) (lf 7969885235038023893014) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 1116976278525526040) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 1026926274868150330) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 1103509466953613406) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95118293049477) (lf 98965375107124) (lf 8560262117887677497380) (lf 95118293049477)) (node (lf 10847144912192639614982) (lf 9150566931048665137180) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832738507) (lf 8855419045659984740416) (lf 14832738507) (lf 14832738507)) (node (lf 16175194345) (lf 6493992579054663139336) (lf 16175194345) (lf 16175194345))) (node (node (lf 83417800140907063963435012) (lf 1026926274868150283) (lf 8560262138778398425162) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 9150566939844758159404) (lf 4228243499) (lf 4228243499)) (node (lf 14967054535) (lf 9150612004428334268512) (lf 14967054535) (lf 14967054535)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 14563942553) (lf 8412417942723020161048) (lf 14563942553) (lf 14563942553)) (node (lf 105015642841239) (lf 8412697181293080428596) (lf 105015642841239) (lf 105015642841239)) (node (lf 1576312102422429726) (lf 1103492969715548186) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3342667) (lf 7453205263087864905748) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 918817895927611416) (lf 7969885237237047148570) (lf 11074084997)) (node (lf 123708011454609) (lf 8412526031313100505116) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276964839618) (lf 112157300195386) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273498697) (lf 8190984947447971807240) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 1035926877187244043) (lf 8191147095726255112234) (lf 1187975)) (node (lf 1450149) (lf 8264952087519248678956) (lf 1450149) (lf 1450149)) (node (lf 6375989319) (lf 981896874993221704) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 8560036922513145774088) (lf 1728691) (lf 1728691))) (node (node (lf 6641530511650192507012) (lf 119856096297032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 8043600170231632674868) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865737) (lf 1103486371437723656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424537) (lf 6125039685380314759180) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 7822230218754297856024) (lf 1286173) (lf 1286173)) (node (lf 16711688345) (lf 1080962874132480052) (lf 16711688345) (lf 16711688345)) (node (lf 15101321437) (lf 1103489671851704356) (lf 15101321437) (lf 15101321437)) (node (lf 3211615) (lf 7305703368091958116372) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1630343) (lf 864776899690758172) (lf 7305703374689027883040) (lf 1630343)) (node (lf 15235063971) (lf 954848888547131420) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1117018059967332410) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016101) (lf 8559955857719852957704) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731940489) (lf 1026920777309929483) (lf 7453376415266868084784) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 1008900880973905964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1745107) (lf 1117012562409111624) (lf 1745107) (lf 1745107)) (node (lf 2007277) (lf 8560081958509419560968) (lf 2007277) (lf 2007277))) (node (node (lf 10671546515) (lf 1026937272333533268) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833297) (lf 1116991671687921716) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930329) (lf 1103489670241091596) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309863) (lf 7231916387398939181068) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489084564) (lf 83569997725720) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356244535) (lf 8265006136212335362102) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1103500667370799146) (lf 15504007363) (lf 15504007363)) (node (lf 3359083) (lf 8191327227616722354196) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 7305658333195195957270) (lf 1106053)) (node (lf 12819095707) (lf 8412670144302153367576) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 1008906379203444790) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 1103492972668338246) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 94567328710700) (lf 7969759141945038684196) (lf 1663115)) (node (lf 15369412773) (lf 1026906483658915868) (lf 15369412773) (lf 15369412773)) (node (lf 981896882577490058) (lf 8855355995265201438784) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503521126143398363182) (lf 6125039683181291503624) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 9329000506) (lf 8191327254005001420868) (lf 10403111059)) (node (lf 130303739076749) (lf 94565114118188) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 8412724220483030745172) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 8560262102494514708488) (lf 3514795) (lf 3514795))) (node (node (lf 10805780631) (lf 1117019160485757030) (lf 10805780631) (lf 10805780631)) (node (lf 12148056213) (lf 7822338320538517733428) (lf 12148056213) (lf 12148056213)) (node (lf 14832853149) (lf 1103473178237517846) (lf 14832853149) (lf 14832853149)) (node (lf 3211591) (lf 7305586274501646270484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 136348770959367) (lf 8781623039076013375510) (lf 872488965)) (node (lf 88521357631641) (lf 774704901707366428) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412161093) (lf 1116998268757737530) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 5534653800828964536328) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 98960878764043) (lf 7305793449980110340134) (lf 7526974222789667537028)) (node (lf 15503581351) (lf 8486529180390187106332) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177905) (lf 7453223270889304653832) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516339626131) (lf 105560230330375) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 14967005335) (lf 9150666049822886068324) (lf 14967005335) (lf 14967005335)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 9150287705672744402968) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499317) (lf 9150566944242804670516) (lf 1499317) (lf 1499317)) (node (lf 1843423) (lf 1103478676466827296) (lf 1843423) (lf 1843423)) (node (lf 3490125) (lf 6272631656766815633428) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 1026904286984699928) (lf 6493992592248802672672) (lf 13221601413)) (node (lf 8265006124671624773776) (lf 9150395794262824747036) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172895966150788) (lf 1026937269984591930) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 5682263782215928414216) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433739) (lf 98965375500340) (lf 7453376411968333201450) (lf 1433739)) (node (lf 15637717129) (lf 8855247897879028072492) (lf 15637717129) (lf 15637717129)) (node (lf 15101173905) (lf 1080976068271767624) (lf 15101173905) (lf 15101173905)) (node (lf 2007253) (lf 7231889363602151653384) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957683957892) (lf 126452897726536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124835161333678096) (lf 8855256909476329340980) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287234073) (lf 1103500665089097736) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277083) (lf 7453205258689818394636) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 810731502924365848) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 100060390441014) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305049) (lf 1103503965503078436) (lf 15101305049) (lf 15101305049)) (node (lf 3342687) (lf 7969876226739257507860) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9739988966106397196292) (lf 1008892087498440732) (lf 7453367399271520305184) (lf 9739988966106397196292)) (node (lf 12013887651) (lf 1035913683047759900) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 131948912394298) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 6051207670890045292552) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715081) (lf 1080963975187660854) (lf 8191264192615101841456) (lf 10805715081)) (node (lf 94569476931722) (lf 1080958476085575724) (lf 94569476931722) (lf 94569476931722)) (node (lf 1794259) (lf 1117015860944044104) (lf 1794259) (lf 1794259)) (node (lf 16040845503) (lf 7969849198544423469064) (lf 16040845503) (lf 16040845503))) (node (node (lf 1253401) (lf 1117009265149542484) (lf 1253401) (lf 1253401)) (node (lf 132504104607889) (lf 8043645206227906461748) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 1103503963892465676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 7305793435686459179020) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 8855301946572114755638) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 1103490772168654896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506539) (lf 6125012669280108625942) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 7305703369191469744150) (lf 1597573)) (node (lf 14966841503) (lf 9150539907251877609496) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1035927976967716918) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1103512763877933126) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 1080958476085461003) (lf 7305766427282834440228) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 1116978477548503068) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 8486457142587358347328) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 7305631303900850290696) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 136348770959418) (lf 8781695121958818873412) (lf 14161240211)) (node (lf 1062944631225090188) (lf 918828889097732140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 9150611997831264501844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913))) (node (node (lf 14563877015) (lf 6346382606463792283672) (lf 14563877015) (lf 14563877015)) (node (lf 11437512784544503578662) (lf 8855355988668131672116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 1103492969447112726) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 5903651739295679725588) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 774702707851493400) (lf 8560009910810986151962) (lf 1409392645)) (node (lf 123708011454623) (lf 6715425576528734748700) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505150469) (lf 123151745351738) (lf 55530505150469) (lf 55530505150469)) (node (lf 1071984270166999238) (lf 6124949611188743929864) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 385041) (lf 954862086109429812) (lf 8781532975879558823974) (lf 385041)) (node (lf 1368229) (lf 9150666010240467468316) (lf 1368229) (lf 1368229)) (node (lf 14832738445) (lf 8855464081656258527296) (lf 14832738445) (lf 14832738445)) (node (lf 974931) (lf 6272640657369000624136) (lf 974931) (lf 974931))) (node (node (lf 117108525703317) (lf 1080969473014235200) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 1080958476085968940) (lf 16040468655) (lf 16040468655)) (node (lf 122060287918230) (lf 1103463281693196296) (lf 122060287918230) (lf 122060287918230)) (node (lf 3195157) (lf 6272568601973985820684) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 774702703623634968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499289) (lf 9150593965840568942644) (lf 1499289) (lf 1499289)) (node (lf 14967070879) (lf 1103500666699710496) (lf 14967070879) (lf 14967070879)) (node (lf 3473749) (lf 7231871355800711905300) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 774704906874748956) (lf 8560027928508030550048) (lf 1105927)) (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1026940568519524410) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860044900) (lf 6272559592575707807752) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 783713206245867654) (lf 1116991671687872523) (lf 7969903260431649685546) (lf 783713206245867654)) (node (lf 1908873) (lf 819749695013699628) (lf 1908873) (lf 1908873)) (node (lf 15034056848) (lf 1026937269984591944) (lf 15034056848) (lf 15034056848)) (node (lf 7986798647) (lf 8560054936911655288840) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 136348770959432) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460911) (lf 918833285130829876) (lf 12953460911) (lf 12953460911)) (node (lf 15101272277) (lf 1103463281961631756) (lf 15101272277) (lf 15101272277)) (node (lf 3277089) (lf 7453223273088327909388) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 819738699897421848) (lf 88521223397517) (lf 88521223397517)) (node (lf 483357) (lf 1008906378532044854) (lf 483357) (lf 483357)) (node (lf 1013431976714764448) (lf 1103489671985922086) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3514795) (lf 7453376399873705295892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 1035913683047514123) (lf 7453376406470775062560) (lf 9740205143287027277830)) (node (lf 10773132750418740527108) (lf 864776895194464284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 954868679756546112) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 7231799291609604079624) (lf 16175177957) (lf 16175177957))) (node (node (lf 1319057) (lf 105562444922938) (lf 7969876249829001691198) (lf 1319057)) (node (lf 3288703019) (lf 8043645201829859950636) (lf 3288703019) (lf 3288703019)) (node (lf 14698569875) (lf 126450951569480) (lf 14698569875) (lf 14698569875)) (node (lf 15973728446) (lf 8191237149027105013768) (lf 15973728446) (lf 15973728446))) (node (node (lf 18143619768329) (lf 1026943869403299936) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 864790091615698996) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 1103472078591655956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260721) (lf 7453376395475658784780) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 9150449835259330035736) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 981884780365283382) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108474425541) (lf 1103509463866605616) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342703) (lf 6125039690877872898070) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p36841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7440dd5279897a13828fec0eb23f949de260915e9f5f3ebc0e981d11e653ebe7ab81d71f5d477e19480ed08060d4a3bad1df0ee948761018065073a48728d0c04b00d24682236c021005e11b293ac6af2353177427251778426174c129478f81fe13923b5c0ff09c10fce199820307aa46a41f9876b10261e3a3d7c7910f5d1d4641187508edf46a417291768e1b0054386876ea4e704140bc8160a4e3024c10c924ca4df00bc00d8454a4db083c06f526b8cd21aea8a5c095229549a60289154a4cf170c35184e4a4cb043c1db814e855b0194156526387ba29a239bc0f7010b01a404240cb8e6e032a8fad1f5014549861b080dea4bf0234385525d8f2a1c6a92dc49f09c148de20c9236a3b347640655259865a46a292bc10124a549563cb87a9904a1ea2929c0950672037a24dc09709351cc603080cb0e62208c38d807b000a46b23ccc36f01bd1cd606587310e6a208c409871b0f3201e40038460a48b01b49225251867e4932924c20301164922927c27f07c20d4a926c10101bd492e1ce91b8a4930424923c39d0e15491619d80dea48700dc05152418b8616b291fc0eb099248d291ec0eb099e187c91a473b8e76032a91dc0cb0e62208c38d807aa47301840bf8162a46f19d4249523588f247c603091f0a4670e6c385521382fe484a918c731019548be1b9840ea35b46b4156480d904e2034361472f8e5e1dba915c061245548b638f877c80ff018403f522b807601da914c17f01d20c9c8dc522780c2468a912c061007a11fc03c51e588060d5a8dcc06123ca1f543b782ab001e00148dc51e580c21c8c3a591e4a3b3476415851c5802a032c8e287068eef1f543bb51cb812a472a185c26b0615488e087920a8f3f1e443cf51f5a3ea032a399c7330195471e1ea80cb238e06ea908c09524210c2e04a830b05ed4886901822ea43f1c7c395521d82120582175c3d505d5486e04682eaa4330f8490bc3d916d548561ed83e118651e2e413878aa427018407481fb045e05848ed875c8e5f1f54397521184e20d0417c470d8faa1c3238bc7170f8145d68c085c88f8f209c3e348199036206239cc73901951eee41387ba8ee71dcc8ba8352a41f038406f520d8496103a402c0f110091d9e0778766a41701ac10d83ab02e948264118772a40f032c8ec91a8a40b204c3b552038eba1c7e409871ea3fb01948fe520182fe08ba385c0630e151d1e07f85dd04b11c2e06587350e161d1c0b451ff8eea477c1aa51fd807201da394c8250e5146968d28354a3671b0c8d987e0a3d70234032826323d60bb43b491fb904a1dd28ecd1d90ed547e603291eaa3ef07e40e980cb014247d639888230e4d4756073830906a91d9e048804b01691c3e025804d03e51c163b3876f0e0a1c3c38d879d23a947ce39a80caa3e3032c39887350e0a1c2c38d879923ab475403d51ef90261e628f6c76f0faa1e728f5c263055947a620c8468834301340d051e781fe037a8f2c077000605828f1c09f06a6478639491df904a1dea8eec09701bd475e8eb80caa3b7204c3a351d990261cd28ebc73722e605823c0c70f0f0147560038462900b02440f288048e87208c3a151bf80c646fa8e9c063007603a40bf91a380ee032c8d1871a8eaf1fec3ab5177a2ee0d4a8dad1b50ecd47461008160a39f208c3b34753904a1d4a8e6c0950686472e13582f88f2b208c3ca51c98196471e3a991c5904a1cca8e1c75904614706076822f0196468c3ac41c9812607228dfc109237b032c39a870b0e8e058a8ddc10f02e91d263a487fb0ed946e60b08077236f1d0c8dac8230e351cfe412873ea36720a440551b181da469a8d5c0952355127604b849ca35f1c3c3b747f1904e1fc28d6c76f01961c3c39c51ab86860bd20e6c093039946a613182aa839b045c0e651a786a6469606587792347208c398480580a602d2401c51b02a91c5638a88048e27206438988030d4d46860778084a30b024c0e647898d321bea38cc5550cba461213ac7190f1109ce13982750da146262d19188a33f1f0437387178e2e207a8cec6db0caa1b8a3c1c8270f05466e58083d915e146661378032a32f1ef4285478790521e1a8cac6d709de158c2d0813f0a41464e2ca86f4901f203c36147bd90361ef28c8c7b90f8b20a43e2518fa31a1b421b1c37706c6037a8c6c02d005e17ca8c5c279068a0bca8c4c247015607c2178c34305e1461e1a082f2a30b1b8c8c1c5c72303206440d87daa2ff006c01784508a6b14ec29a8120872b0e54089814ea2fb108c24b517b812e108c24e517986aa45de3b3917590461de23c6c8230f19068603480f7034202128b9c7fb0e9145c6037846d0c5b18b4368426f84da09bc368516f80de11b28b6c6eb22d706bc2b851698d9614fa8b3c0f700d206b404247cd834a15c212dc8230f99095612d80d104a9459634486f4a2c71754272516181ba095a24bc097092d457e2ed86f4a2bb173c37a515b8db20a5c30a5153812e10748a9515980de106c236515780d211b28aac06901f602128a9c4ad092d454636e85590dcd453e363914d8b461bd28a5c34505e9452613882f0a28f1b942fd9145902e1f8e41387e2a2871b1c8a0c689227f166c37a513d891615f289dc63d226544e636e86e6a26f44dc1ec83e514f544de54683df186944d627984f5006544ce13883410575) (ReplayFast.packedGroup 6 0x1bd243fc87f11361bd436c88cf07b6244243fc9110116023c04483df10fe16842cb85a312e625ec4b393610f961ed42535369868a264e13582f291374da444d4989811e0224253489b93262624343889a9327264c9b2c08f011a4d929b4c08f01121fdc3db93690d12226e44d83dd12214dae40c87f2a6d3129c4b3536789b6037a9b2c5e50cf94d8e0a58520a6c313a42be535f80ca1e748f791af23e6002c156535d811e13343ef535b812203c406f51898b46462406f809103e11d6e117875b013d4d6602b80b6a5ff03fc97f5357883211e49aac46326a7497403d53518426479a9a7c1d9013d4d3601e80eb08fe01ea9a5c59d03e94d2601e847308c64d1e92e8078a1cf4d14878847d21cd4d16239847721d14d0e02580b6a6830cfc35986a0a67f024c2d980df0042071a99ec215022e071299dc689098d4ce604f875b04614cde08e81c4a66b06440ba5333880607f48dd5331840e0e740b0532f89ee16442d88586a65b07140e4811f0b0d47fe17e826123fd4cae2eb86f4a6531acc27253278c6e1b42992c5f30da14c8e2cf93218dae1bd298fc5a10de94c7621384250da1471e046832f238d4c6e8da82aca43b0e7490e8749055507a625f81e9016d4c663e985aca62f4a6c228531583d21bd2989c4ef0a3d4c4612f922b236a0aaa987c5d504b14c362db86fca61708740ba5309832e0942983c40707fd1d863b0827ea4db01ac9365305893e0282981c6b70de94c06071803700ed4bfe2ea8256a5fb087c1ff52fb897e1bd297cc6810de94bde0d785dd0dd615c20ddc3d5040606ea97ac33d043e4932979c68122994bc610f9280a5df017422852ed843601ac94052eb8c2e45ba974c23101421d6e394875aa5cf4a6c22a52e5806e074c8dd52e3864e18743528694a5c31d0439552df8e920ac296ed2d909c9480e9018230a5b7167c2905237a5b203c491b52d98d6a1bd2955d2ab0e354b5e20d8450a5ab00c422952d3890201fa968c6d30de945e6193861d0d4a45e415651c38fbe470a967c02d05454b1628381308e7b4b1439e52cd84c6473c155839b07fd4b2e2cf86f4a59309bc15152c78e364b163a18162a5871b6436983d2809f013c04252c187fe0d2c37c52bf821e05d28ffc32523fe0bb295ed17302c54aee1008162a573182422a52b78f8a15da95ac74323a11cb608481f90e561cb48ed875f02c208bc1cd92b388020ffa958c71f00ed4abe0fc81d1007246ea956c41b08a54aae3a18806a55303d425e80b8a54f1824952c41b08a94a8e07a80b4a543476c0b14773811a0bf41308772a53f46dc03b529d8b36095a94dc421083e1b4294cc055062e131405c529780ee46dc8e8529584220964949c3ff06964a462db86f8a51f0554946c5a103e149de193927381ce010418491e2a49303fc26f5243886e142291fc76d22e605a291ec17f23a104be1ed812ea46f139493b84e0a4631a8c8d45229a40a0aaa8fbc2b123da118a8fac10902d11dbe032876e8ee70c943b951e38112478a8f5c08923e946b603291aca3b301948ec51e981ca47da8f2c04d0109474e047923e90530c9c91e470580ce1c12413c1fb23a50fce03283f285d70234175482586524792411c08f246d206e26985ae90270ccc9244811899647a2407c1fb24e5202e037924c900f07ec91c47ff83f648a23fec08924851fee19691ea80f7018403d407780c201da03ec06100f901e603080788377022c0dd42ab80ca0aaa051c0890145029e04480a685db023417641bd811606f20dfc08b037d1196033846488c7019c231409f8112027a247c08f091d1186033846088d3019c234446780ce119a157c065055d0ace03282b285630194158416980c605a20b1c06302c50596031816482cf018c0b3416180c60582246c08f0919124604784908143022405040a581120292177c08d05dd124e04784928ff3206c40747eb90361faa3a7c81b0e9d1f9640d87e48f67209c3d9470990261c223b2c8130ec91d0640987408fbf208c918470390461c0a3d3c8230ff11e4e41187a68f0b1e4c3c247dd8fbe1f723e0c7df0f811ede3ef87b68f4b1f7c3d247f5900e1fd23dac8070f691e8e40387a28fcf201c3f3471190521c423f7c8290fdd1e463c887fe8fdb1e443f647d78f221f5a3eac7d50ff91f4e3fd87d28f871fec3e1475f8ff61d7a383c8250e0d1d8e41287628d872044361471190161b0a00ac71100291c2638480148e0f1c1c00a47038e0600528ddc0e900c246ea945c06103f203ac0c2803903a246ea944c34305f149660329258a3a3042403191d0a4f707e493d518b812a462a8c3c095230d0bc604a82f0872b01641ca528781f613928b1c0ff22c502e604880b88c1f1b5430743998db20e6289dc06d2275126604b8498857701b415d42f9812a0be2179c09505e50bd604a82f4a29302548a442f7812a0bda376c6d30dd9148636b852082eb01ac0ba40b7812202da05ac091016902ee04880ba8c1b1b5430646158daa1852308c6d50c21184e36a86128a4f1b5c29345238dae148a28fc6d70a3d149636b8524838f024c0e341c5812607120e5c0930395488e0c89222a50b01448b3513380da44ca941c4c10de94a061a580de8ee71dcc176527f8d0a1bd293ec18b04614886035820f032e05d28ddd22100ed063e107806b031e46ea93dc08b020e)) (q (ReplayFast.packedGroup 6 0xd2c44088f7127a2f9c1fe891b1232037c61a83e3226e0f8457b823b16da02a436c838128b2135c27b932f1817451c368493d8b3a44da47bd44317cd220698686dd07be22042ce8a6707ea44da440c3df07b222041ed83dd0b6e4a4498686dd127a23dc5c08b07127f1b648b248f78696510c1fc88f728b524f61ec930d0dba24f460583f5192d24f636e930d07b2063c60786bf0d7a24f43f987bd1826153c9214881927e507c4404c13980a0fd46454c0f981e0fd4651493da5221a342db8c13127a510ca0c8c22a8b7135c06f545983e24d2ca2bc1112309451e2158498831f16dc948930d0abe509ca009147031e0ebc27786d70a7a147c9939158a8ab1fd43e5493d98264c34948834b0d1a24f449f8bf707fa037c66486770916135c64b4c13a5221a349868c1307ea32bc99794551991304e948868d18264cbc6119455891219da552d45528ae26bc0948aa4a8af04940958a16a8ab274c52781271749514e012801728a3135422948bf90762144095884290c322fc430812910e522fe0938125117d513e40b87e30bf1513634c86f8a8971b6c371544989de1b42a23c43b288b17942fc544387ea1bf2a20c4f70b0e4e6c2a2543f8872196c2fc543d84224f12a1dc5490cb250e621d938ea86f2004355543583e207bc02980b8a6f317949bc8676a8670e1409d8398a86317943f087ef0ced50be34785e70ced50b634480b3063950a604880950d0e0a7418f5421812202541b2828f06314c6e98d807aa82f23840958884a817033427253fd812e024c2cb858aa5cb07e497253fb8d5e13928a3c4ef0b6e14fa361c6c312171f0428448e78cfe1bd2435c59128411e161e693fd28521e1443583c307b6222a435c3651092024404a831d06321a1c43583c307b6236a435c27b10d522ae32b86dd228d21ae1e188ab10d6205c3f183db11ae502c46548ab8dba22aa435c6e50cae19744aa482185260c623c2d42911220f349fe88e70f0a20844354849812202541b6941290430f0c9fd4785a83e505c485827b285a048c1cb88af06f60e3c3c2882122a20f2c424542d8122025404981ed03e61034a15c6f3063950a61ee9428a83f0244049941ea8530f0c1f388aea84f16642af937ea84b133434b87d50e71508e2f285faa843025c04985b30b15507e2ce824b03e150662458676918713a42854875812e024c2c9941890a721d446188450256214a461c127024a230a43ac83d10ca04a443a53fda7fa247aa0ec3dd1149506e2f282e5091619f2947c091004e0064049928f03d94ff61e193fca83313c42c65417812202540498319063e1034a0ac6f303e1495606a802702ea0f2c92a462b8c561b42a09c68306394d5e2649356a81b1bcc1d0c0950122503213ac3a104ea1b92a08c0970126503e27b85bd0b1d50361b2831ca817179432b85faa8130a3c18f54058dba5012a03c24d280150161d086e704eb09d441054018b6e177a92ad40124aa0f7c1ec886ea803009c06a940102e922ae1ed88aaa8070244049859d048a07c2a00c0910126065c0c881eca7ff0f644a153fd87b6238292ac02701aa05d40c8802724aa21ac0488093244207b292ad25527f70fa44575255804e03541e3817484ef09dc13c86d08927132420c846924aa124a381c06504be1c0a9fcc4cd0832188c23453f78c46119a9fac499093a16549cf53f3811e132c3ef53f18666082c8f953ef81ce03b471d53ed842e07129f5c0fd27d3084406f53e781fa084c06f53e584220cf49f1c40b07fd340632d86571a014f861f18cbe99f7194432a864d19f54f4e8a286e4a6c701ac9e949638b3a157c4a8c4ef26c525164a889450876258a4a8c43d086e25429efd36b0cf14f7635493db8e2a20729eccb5507c22fd24e3c3e1138d4d1e9a38460a7af3cd40c18f1ea7ab05ec0c49020a7a701bc2a14fc5864e0cac7e253d18a5e109c37c863722dd4f3e02c8154a79b18f415d53cb8cea123a9e4d2b10e554f1e90f809ea60b038c01b92ff0baa137c0e79304a58b011c96253c5812a0d0c06f53c381d601da9e0c10502123c829dfc11d23094ef620483fea777034c1ff51bd80c646f29dcc05d00654ede2f786d0a76b0dac34480ad06391dd619283530eea486a176c32504c20bf417653b39f323e6c2978f96a763085c1a183fea75f171c3ec87db0f762064287850b08e21afc37153ad8abe11429d5c31501e602e29d4c5a3016607d29d3ca6f07ca30a29d2c5e30bf54e8e2cc86f4a743166428f539f89ee16220acc1110389054e0ac801b02a54dde3e39376a73b13c428f539b884645ba9ccc68309b9129621c84a4a6f317e422cc7e50fe5113e227801f08b11296252937926c912de25b8458a72f03d405c539580ae12dc20e8450a7271b34309476b8ed6177a9c8c59309e214829c7c7bb0fc617e43608508a71b13c4292538b8daa1bd29c4c29d07314e1e2238524a70b05b42a2538386e61aea9c0c4ef0a45107e365860f0c1a017420f8450a6ff13bc290537d888e184a9bdc6d90de94de63f787b0a6ef1f642e3537582da158c29f53738bda00ca8cbd1970f9149fe36a927ea6e308b42e6536f829214929b6c5ed0bd600ca4bdc54b0a16048c0fa82210b9925ce27885868f330d743cc49678d3a4d9a124c69d01bd08ee124823b01bd24460a58398919f0d2c350489b8962) (q (ReplayFast.packedGroup 6 0x261e32a865b130d52d603494b50dea356c23a8d56a96b008400b859f0b4652d44a054b98d9615020aec0cf09ca210c0ae81a90ae21b5c8c1c51925b13c6618491ea82bb033c27288cd09be05744a086d70b3e4b624a0c021002e05540a888ed8db245320aec0cf114613949fd884302ba1e963d285550a9225d23d2c64900da01a478c8ecb0c4619a48c1415d8c92033c26f8843027e167c1e59313085e05742aa86258dd2121c310c7a5103d057644182291281042e193805f0e661ce4a308707235e1894310810b021a0aac388815d102a1b8c42e48a3914652e442181a90ae2146447686d7019e4b72a5cc8ed0c9252e423b8fc9297552f6199924aa977033c27294b908ee11cc4768843004a005c33489972976446c336923f08a9446e9fd911aa97711dc23980cf00da188c6f194a5217152e64518843297223762aa85490aae25d442e8145027e23741f48882a973228c476884301b2033c0378e1909ca4fec35c912921e252e4a5d90810346094c0f392d8a97701bc03690c101d60cd4035902f01b603640bf81fb0ffe2174925839b07960ffc88154b98c923f22a5bc66909c952c642181a90ae214644218571295b1b5c47948ed9146033c03794ad2962120423f88ed1c32529488548ed908601bca4581a91c1623b42b854b5878e055aa58c843296252ce2a385550a9248fc4ba54b180de233470e8843224e06a44748570a95b228c42180cf08e611e423b94ad2232384c0d484df119a52be9658570a95b11dc42188a3291611e406784df0972233471586f4a3073f244cb48a3819e228c8c1847308f23e847ed94a589be2334a3751839146033c0378d8b1fca137c466847f28de3f4a451c843019e460c27284df119a228c2a385550a9225d4a44c59f26fd228e03786b91f9e1924a44827b1f92529425f8f3106420c2445154a580de362c96c54a189663cc2a44c06f2941460e2398fdd9f4224a27eac0d9019e52227e4d1830dd13e8601280170dae1b5422a8d889253033c26f84e50d724feca528fdd1f9a03ac49494ab1fa924a60368fbf0c460cd4268806b1f2a033c26f849f09ca1a8c46680db01b2017c0108023011e10643d686751f920bcc17d91a50dea24a410085a3038e3e82a55c4af25b152a679181fb1e3d40ee0fd903aa94f00dc8d154a589724b6295cc025002e4ae2a51c00d08d1528616a8fbaa5c300dc9e480a0a07b07649704f4b9e9640f40eb8f549e9707640e88f4aa93f19b422949698daa1bd4342867f12d15276037806b200605ec7d6549b807252660829497a53e201aa4ac5950af14e1e277859f270d524e3319468a923102412c548f84be5182a46c025002e1a0433f8452a91706a428d8570a91306bc12c5487a2ea1ba2a3fc02528fd49ee10091be8af30364010914d038d04be27485090f721f142bc81d1025e49eaa42c025002e19b422a498f9146237413e898ea907520472c8e3503a6395aa40d4811c76075c745548183b2074471c52e181424b84098547f8d0212629aac013000a4d52a3ec67f0c1951ee2ca937a916b22d41ed890082bb057c0ae91c4a8f31c6c3ca8460a8eb009400b860708a951c634386f4a8cb04a4287534988264d229d9c06f00d23c643118f069087210ca3286eca47f01bc03584ef0a81464e91f82b2a11f453443e4929819e137c466919291e7233437a48ed919a23a628c86f4919b033c27288bf8d02137a458c17b02fe3eca423c3c902a9210e2b483c9079a211c421484b802e008c34286890545211e425884707821bac1e683c90ad201bc03680690042005c45f88b1045a231c476856102aa24a447988e90252233473686f70c8923b6036806b00d2008400b8e7902f239742b0815491631bac1e6884b108e0f242b4806d00d2008400b88b111da24cc2b08155125251c4479c06f00d2008400b8155125204a4733861f1cdd23b61e486eb079a22c41e0884b117e211c2b4806f00da01a401080170c8a15840aa8929025239b472e86f711d301ac0348021002e055449481291caa0e7473148bf91da08b4474484b908e03642b480cf0dd60f3412c83c100de01b40348e971d4e3a7c30f884b28ea23ca425c5690dd6036406783cd04b2211c0348ea500de3a7c753806d1d2e187c0358e7507920e7474d86f70c8a2332423c3c9079a211c49183e11169211e0108569002e0f242b0815501b2033c37583cd04b20f042a3806b28ee233442388bf1087212c1f08842917f05fc0c28f9d08f24eca423c021002e0554067806f00da01ac26f88bf200e421484690671f6a188c0bd908f108e1bdc1ce9072917f008400b815500de01ac23c847f20063eb483a817b117e12f425c81f4a8ef033ca3ad47309c9233649983e1119951ce037806d0d321912a38c1291cb951be25c86f4a8db51a442b486190c222faa35c5970de924a6428896d045a24a2a32c0cf28c951a6037806d28cf17a432154658ce213929fdc0cf27f5160601284af0b02125aa31d1b702cd518619391ac8e0b1c14156545f84be517619a82aca833041c0eb81bc8b07160c8c252438b7a46123d6c48f0d2a1f543d651f58aea06fa609c20123e9303e03182090e7124f627c842b0da1246619682b291ef016c229415983c205623fdc20702d10d46047867504c646b415687fb0ee20d443c8869491031b7498692910b6e) (ReplayFast.packedGroup 6 0x1bc0348d571aa611bc6a84fdd9e2a47aa425c06f00d20b544258d5b1aae11d46a9484b872e212c8ae4fbd8f4a228c4bf8edd1ef712ec788915c9e3706040fd8234910f01b40348327064a3afa42fc88707d2217a78ac30106123ab2788c025002e1b5c36a84549dbb01bc0348f151e1211bc77f8edd1ddb009400b84b90a3a114276ec06900de3c2478a846f1dfe11d478d8d59019e397696c86f5097613824bfc7a5114601bc0348025002e25fc2e885dd0bae3c2475281a91cba3c6c2388f7a9cbb01a472e82db1dd9397603580691d0e07ec07680691ab2033c72e81a900d235647de8eff0dea127c034806d1d9a0c9c0378f0901b6017c0118fc30d12130478882f31c9e132476e80431fb30c048f54fbd8a363ef27bdcf7b1dfd3ef64a0851b1f49258601080170db225824b7d37b0042005c990815492c31b5c0aa4945928a258421c896e92ff1e94451897f0abe3ef27e2c6f51f87033c35a84b109c13ef6239847f019e01bc03585d10bba175c89590312106386c0d4817f10a21bd496c843b09c21a1442b497f8f4a228c0ae85d112fd3e96012801708aa1a14228497f804a005c4bf8fa503523dee28d84551ef611427d2c5dd20f53dee342894092ff25fc037806b0042005c0748f7b221a40c428d81a903f605540a88397039e3e948534f7b92fe11e42eb855f1ef53ece16d90ea9ef7036c0678021002e008c7d3911d1c2206a40aa92d90dea0e5c27084c10d1242847bd883f05e60b6c1848305219d3e9e012801708aa49fc2284fa5a40648aa4bfc0250042005c0bb897f0a36115422881511cd31b54342914c92ff01ac2e885dd205205fc83d47a58f4a52c445148dd819e52da3d2d23f0f4a05744218985019e01b4034896d0a9e23747658e691dfa11c421d8f1712fe3e942724e6982ba210c4c2896d0a9e23743d28025002e115403680691d96033c2728e691f4b4fec33193b3130539a603680691d963c5ca39861f130523760ae8843130a25b42a787a508e611e44b688dd0dd121de23c8473019e01b488c90b9223639a427247a582ba210c4c288a3019e01bc03488770f4a25b42a78fa51e0e442c23f843b224e3e9c4bf4fa5908606a42b847a591461e947d24fa78cda13927d2c877019e137c463c59f262521de0ae8843130a228c012801710ee25b422a854f2916033c42184e5130a01bc336912728ee19544c1487782ba228c42189851f3612e406784e500de1b5c28d844712fe196c43b92d9224d21de0ae8843130a228c2ad8855027e051443b83e9118d3e6e06784de91bb205c458c7bb0a1d228e034806f1146399c7f1815d11623e6c2e88fe108fa23747e94e5da5b2138246ec06900de399c0358f970ba23f840c185d503663eb42e78d8b004a005ca1385b108a2397425e8fa303da23747984f9b82ba228c458864900d201bc73380cf1086261427284df0cda19a44bf89831f36151c23e854f1fa625b425c937e9f37210c4c286db0dc620743d18483085e10ec4b68e718b3e39b62778524916301a40378e671fc6033c7f284811fc21744421898509ca195432d8e709147033c451847308f211dc7d088b11fe23f6c7f985d1294922c6451847311623f72734c6230cd2260a458c8a308e611dc4584e5d81b2033c01081c726964b6493c49978cca1152458cfa100da01ac02f8025002e509c4cb8fef1f863e6c7ec85670bba4eb495c94751f6622c42568fbd01d248ac415932f1fd600ec12f871d0af210647d381090e0d265ea1385b1132d396e955922a932f3e84034806b004a005c2e885d51fae3e647d881b328ea11440bf84bd0af23cd40f68fa511bb074c41d48a380d239b446e88430aca39ac376846f1146265c73248dd80d201b472e8e6d02ba033c46e8e69130a396c737861f0cb61394738c983292625fa72dc15d00d239b446e8e5b1cd301ac03485d50ace06ca72dc17700d201b472e806f00d64fec78e8e711cb2188c0d789832972191a46ec06911ba11d42378e6f1cca228c4cb88550ab626124cbc0691a7e017c01280170b62509c2ea9153257251d42288e591cd2396c24f84bd0af2023c2648e352976395a46ec0691cd6174403489971cd5228e034806d1cba0c9c16d8e6084cb099c13287108b971c4440a415d80d2170c451884311ba05747358997035e39640bb80691cd601b472e806f1cce170c4218025002e158c78e8e6f08e2187c732845528d2172a78ec06b00d239540fd80cf09ca01b472e806f1cce017c35c93fb1cc239c47e280ed09a2188c78e8469001a00448de4f1d8f3647bc8b991f30012058a4cbc0cf09be23340348d3f295d24ce4c3899682bb23742e18843114601bc034815d119a52fc78348dd8b86210ca5947db8d1a01bc03686490c36191442c822d270624ca3d2c51929591d3e78e84711e05172e4cb93af12e1063642e919d0dd2216432492ca82bb228c421806902ba23742e587db0e9e06343d2864908e25304a62861f10ba2164965c65b28d91e96451884302ba23742e587db0e9e063440c94b50f4a1ba40d4885c8f4b228c42188dd019e01a46ab84e509be23349fd92cb0f4953160d481a31d4552d642180691d4e356c78b88cd11d21f320aec8a302ba52d2a61c5e90c1d530603680691d96522c76254b5919a033c26f8843296a52fe0d485710dae23a2a5dc04123d1)))) (q (q (ReplayFast.packedGroup 6 0x5424a0d0a70dd6120c01e847f00ea151c0ae80db019e01bc035802305aa0b6c4a086b51f86138424f86890d0a130417986731062185c7ca901f20de432c877820901d20cb426591ac9f2b01bc03580eb064e0ab43b491cf235e1ca438d80771f2a404441c8f449f2b303c0bf84cb20fd250641a90a690730c2405148358bba2332418c83910621ba440b87f126ca20d242dc4092529120e03790f900ea429c7e980cf0906137c466806f0352382c423c8e91281120e03790f900ea429c7e981a900d6408c01080170bba41d40bf84830a1a21742b588468a1b192432a865d0cb6216442d88570cfe17a43064483a1f201d4037806b2046429c2ee907502fe3f4c0d48547221e120c37587a310ba13ae40e86e880eb1434275847321f2429c03585dd00ea3e540bf8faa80eb429c28685dd1f7e166c275807500e605dc23c847321f205744b08fa10dea429c23990f908f214342ee84eb02fe41f4375806d20c6057410484cf0a8e3f0c83b808f08320b6c889906c9f43127c036806b00be4054815900103fe25bc2608f4305aa0b6c807845f20393ae619391e88a1b13ac0bb847908e643e4853806b0a1a3ae40bf88dd20553ae64b088cd11ba41f4494d0cf0de92376067892909c913ae85390f908e611e427581a90ace1432275c15d214e43e423984791f7e237410484cf09d61354286882b00de01b402f8929217a3fcc87686b30c8a3ae488f492992c21bac8c185708a1b3e844948fda89d7057485390f908e611e47df88dd099e033c27282090a8e170c2b2855f10ba214437488170f76143427584e902c616a43eb874c91bb151c2d380cf00d6366c7ca902b0dd606a442e88dd09ca1ba440b87bb0abe06a42a38021002e05544288393221a143427386d091bb06a4035806d202a1354357902d0c46237442c4fbfa21611cc87c90a702ba033c7df91f90ace137a7dfc4cf019e01b4035805f1f423e547df892909c208242ee85d70d72217c7d58fcd1e5e05fc0448ff2a3f3442c853912992c2033c26f84e10bae4b62885c47908e6057426790f9214e033c036806b00be3f6c709902b217a06a426f84e1041217742eb907d02fe20ac7f9930321d943e6853910b004a005c228851721f1449e035806903fe082473a5113864e03ac23c805f1fe647cc0bb807323de042c154c469001e0aa43854fbb904e3eea888c25f05553f3e036806f1f820c9c16d8fcea21b01bc03586cb0a89442e25c90f99fde43ae78886f4a1a31b3c2a247178e2e1422867c0d9019e079c0d18252a14f0574850c5a726c53fce07583271f7b1f7c8de871b000601da72ecd570de925fe23a847b1df1228e451910b0902443a451c47d08fe449a41fce1908fa382a3d2c47308f211dc88c415d91461e944bf883f02ba11cc23b8fbd1cba11cc23b8fbd1ef611e47f982db22313ef67de85cf222d397641f815d0f4a25fc72e4fd984c646b272ec47308ee39747bdcf111c1d397623b847908e6036c067806d00d6017c01186f51fde445c813911921724d142ea92d91f8603ac193907909c2444c0fd849f0d12130426482f31ef23f6486a415d91461e944bf883f1cba01bc2e78f7b1c320574893847f1fe6442a848c61d28bd413e19691f882bb20fc4bf806b00de3dec81787a5114639742ea908102fe03a40ae9091221600f403b806b00de40bc2ea908103f605fc074806d2182036c06c80cf00be009438d87210ebe08c411a81cf05b643c4193840322061bdc2d9933f2252413c9ae81d322423e042598496a12325fc0378f7b0f4a228c41f8e5d1c32173c7f95083a93e13827bdc83f090211f43d288a312fe39742e7806f1ef6443c70e8ff38dea3fbe06784bb291a13827bdc83f08fa1e94451897f1cba3dec7f785cf00de382c96c4fef8cda514a7bdc83f08fa1e94451897f1cba17542e7806f1ef641d47f782db21cd3fbe037806b204607ec074806d216e1ffc1ce90fd00de01b485b83271c16033c270849f01b6017c01186f722221bd47e18689098244241798f77099a43447ecc0371fb13dee06784e10f4a228c4bf883f1ef639727f1c0eb00de01b48488f6500763bb618493c90ff93976067806f224a386c23e8481221a44ac7768e5c9fc344c416d90f89fbb081c9254fbd804a005c28e8edd8b36114275cc62310b120fe3d288a312fe3b74067806f00d220fc2708eb91f7a11d423d8d531fba3be27deceb9019e13847f08fbc8ef71d8c3bd4fe19e22033c2708fdda91a45727dec5cf1fc24b6403780691e2b3c2c2378f009d73033c27085cf00d2355c0378f0725b21bd478b948d08e23bf242fc017272e212e34186f4907f1e94451897f1dba1754037806b00d23ef44258fe1107e3c1c7428ea31d723bf40fd804908e23c5c16d8eeb01da217c8ae445f864e097c18491eb0146117c39592050559217e03680691d960c9c0378f07093e036c02f80231f861a242608f0f05e639342648fdc907f057445187a512fe3b747de8fe1109617542e780db00de01ac03480231fc63a0474f8eb51df206040fd804908f63c2c16d8ee701da1bd434484c105e6392478a883f26720f1c0e7885e9fd70ffc7794fe38baa01ac034846f08ea39fc74e8f0103f60b6c77280ed22ba01a40368ec5064e3acc24f80db00be008c7e1868909823bec1798e4709923c5402091ea9fc3) (ReplayFast.packedGroup 6 0x3a7c06784df09ca1a8c4ba830d007e011c72484bd1df10c3624f872900d201bc0358e81020a01b4763805f0e7a392425e8ef909660c347828ed9082a25b2186c0cf002e02d417d806d00de01a4763830d1dce0c9c07683548e7b076439e4975893e1ca4034806f00d63a0474f810500da3b1c09180db00be008c0e793a910be392425e84b31df23c14023841512da0bcc76c496d811a098c383485f807e1cf607280a080eb01bc03480451e0e354c06780750e7a137c466914c8e7b01bc03480450bba3c1a03ac1af01b2033c2ee8252808b01a403780d9019e009400b80450a021524283854f1df2114439e885f00ea166c12b8253079e261242fc06900de01ac740817d0a8e048c06c80210366217c42a8e910a8616c40e340759f4a01d239ec0450a02009400b806f00d2141c77c84511f4a168c03ac06900de01d2022c06900de01ac740817d0a8e048c06c802112da1cf472480451d22071c0f181df03664dfc428404580d201bc0358e8102fa048c4b6873d1c92354c0678017008a02dc05a868925f5217e034806f00d63a040be854702463a7c0d981d110750116034806f00d63a040be81050402058c3a2873f0e7a39242a38123039e04c402380451df23ad442f81b310a216849bf485f819e4a64034806f1aa64c5239ec06900de01ac740810512ea3a44100873d10bd25d606c8021230925b62a3806f00d64e442a185a70b62210c494c96d0aaa25d242fc03f03ae04c2423c025002e166476e48118b364be23edc1d925d10aa6306815d8d96149203acd530de9010e067806f00d2057485390f900ea010c26f88cd05521f6c4238e668fb70aa446680cf09ca01bc036806b00d2133c408885f1cca3b1473f8f01035224a4104861f1d3a39dc77286b30c8a1d3c3ed89829cef187c19380ed26be11a4006801328c1217e40882a9019e137c466806908e239bc423c1a9108d204646680cf09be01a43758f971f7e396478e8177090739c42b8404380ea43e4853815d00de01a424180431022177474f481180d220442ee8e9c902301a423885dd1d4e204416d8e98902301a42ee84711d4e1bac2eb82a906a31bd4085c32700d2449c267805f0ad623747e193ef0c2e3a849af88108087120c03a90f9214e057403780690552175c0858ef906a23c2c03780691df21ab4724804301ca07fc96c885f0de90d46037806906a224ce72486ad8ad61bd21a8c1ff01ca010c37a80db00de01a4011885f0d6e1a0c356947f1dce0bcc7868f05064e3b64269861d06a1217e06d80cf00de01a402f802309c2127c34484b105e63c1476c84cb065a47ac18083051dce0b3c75a410ba14e157c085456b819e130442f84e08217429c87c80750bae15ac03489331cca11c44a084c1021638d2499c48321f2429c0ae85a70042005c0d48155072e39dc324861f0792443430889331cf701bc03686429cef429c0d490f900ea175c2b580691cee3c0489484c10216391a73bd0a70352008400b81510442175c2b580d91282130425881f1265e4612730c22100d2017c4b7873b27de0394721496f864e39da4b0c4cf03fe170c4b04941819e138433f89448ad7429c03a86f5055301a401080170db21b5c69f81a902a9042e03a90a700d2008400b810b0dd615bc2b583c902aa39ba085c0e50112429c87c8075090605740ff8887099e151c03482a91cca3c040d482d505b63acc772825f0082518422e810a85530394044815d214e43e403a848303fe221c267854700d2017c209804312820b3c16a8eef1cde0c9c0d4873b02161e7c15449418086039426781ff01b6033c036806900be008c4b78d5b1cde0b8475d81a912824c0c37a84e1093e1a241798edf065a0c148f5496f81ca02240ff84cf01b6033c034802305b625bc7308d4d1d5e06a44a0825f25b21bd427088dd0d12185c17991ad1cef0cb4769496f81ca022426781ff0b86017c193873b12c31f5c2d648dd819e1bbc37992d909c21a143394887819e01ac034805f1a8239fc71b84710086039474485d725b2138416a82db093e39dc22f8e7a890701d487c90a702ba01bc036806b00d23b1c73c8ec5099e08242388ecf0bae177474b831180d201b46a480db019e017c01186f525b2138416a82db093e1a242608eab1d820bcc71f804901da221c78c4075a14e033c037806d00d601d4241847f06223f0480b8de1218606a437588dd12821774832817f0dea4b6427082d505b6127c2608fe321690c4603a90a7062225842eb806f12de362c37a496f835225ba4b0c311090611fc03a90f9214e01bc4b08fcd1c3a3f9449490849f9b01bc7cb8fad1f7f06a446e4f97819e137c06c81af04a645b446e914f0b4614924b0c311090600f423f8075214e05740ff80e9019e137c037806b00be25847cb8fe502fe3f3c9fd8fe709a601dc38d93f30fbe3f7c04494a092c3033c26f81a912c2211a7ddc39d0ffd3e860bf920300ed250601080170a3205442ce85708623120c23f8075214e05747d0894104c6097c7dd80db00de008c86d90a906220bca7ddc0db019e01bc01186b509c20b5434482f321253e86037806b1f2e3f947e188351f9e3f7c7d6808f09960b547dd4f958e3601da4a0c483007a11fc03a90a702ba01bc0358021002e06a44a090330412233441a85c3210a03a40bf80770e421d7c11881cf0abe)) (q (ReplayFast.packedGroup 6 0x137a433c1fb00da01a4765810505b63bac384c327078b03b48de42a780d2355c0368ecb0086033c43084df119a0a9c2048ef70e121bd41ce83bb078a090c2cf88eb10ce04ac45342a780d2033c43084df12ea233472e424d80d2355c02180d9019e05dc0bc8ea3054e09344308258849b048c38485db0a4e0932384c0d9019e137c466914d04a50a9e034804302f23a8c0348d571fde457c7f780cf28de137a0b0c03f011204140fd873d01ca1cac39391db0e121f7c15381609e8b07ec39e8f1da5421caa76fcfef019e12f426f88dd908e1bd2418c025002e130c46e45d983f610ce0828162886308240b14075820a4aaa022c075008a010c067806f00d6009400b85d908623d7421993d521e21204879908300de3d947b880e30072127c418871d00ed20c6071806f00d6407c03690b50072008439480a105aa073c0eb9099208a20c498893ed073a4392219cf5d08623c4403a8043008a3c747b2806f019e10cc76f915f09bd3c767a2810502f603ac09180d9019e01bc036805f1e3a3e0c7c28f550902430c891832723fa1c6c38e87430e524cc48828409260a3ddc8954f5582f603ac06c80cf00de01b402f90c11eaa448419391fd08121c6c38e8729260a3ddc8924f85804a005c2569153272211427c1cf8509023e0278ecf45019e009400b9083097212b424f817b01d63c4401c80770e361c743a1872905aa3f8c1938f1d1f064b648b14f1d80de008c051883905f60c0478e82f121253e0e037805f1f063dfc7bbc20927e53d16075803900de01ac8178189090201dc819871d0e461ca43c08f651e8a3ddc24f80a306120b548084f7780d601bc0369017064e033c012801709c2114c351860906aa0c248084f659e22033c00b81e9246d3d762188f11106a01d278ec06f00d6404484f8105266120fe19380eb1fb910c603a804500de20fc2188835114520fe03a8045107e010a76ec3d305aa0e6241fc06f107e20d476e88618baa4d8a126c24d04960f0c4304edd80de20fc2ec88cd1dba102478e483581b2033c0d788350bba094c8a684de907f1b5c97b883e9e3b01bc06c80cf00da01ac37a915f09be168c2cf825322da05dc87380eb1eaa11f481190b71e3a43f27aac0eb00de01b4035902f2182440c78ec3271fb93b760378f1d107e033c8af8edd09bd3c762ee8fd48bb33c742ec82db08613c7616d88351dbf01bc7f788a28bb301bc09180cf004a005c76f82db0bb2228c26f845108a6176c29086cb1e330b3c30745d9881a3f542ec86f49dbf103476ec6f512eb036406785a3253910ce25e88a2886301bc7888e1d026311fc7054075808a010c0378075086641bc0988975086201bc6dd80cf0902420435684de92eb01bc76e843185b64212098c06f00d6400c082806d20ca048ca4e803900be009400b8f550112038c76f89750e56028424f82cf20ba48ac12f871d0e0e1cfc218813120ea1404228497580de3d540718123293a25d276fc06f039e3b7c7a54f0b840e52f276fc02101b20712219c04300de01d402280d9004210cc0e78edf038a3d2a76fc043008a01d40378433039e048ca4e806d20ca47f43918781064e03ac0678017016a0bec1f283529dbb11fc25e9074886701bc0359003020a048ca4e806d20ca47f438d871d0e7e1ca407580390262140476e907508fe10dc219908501423d5416a905d0e06023c41684b320fd3b760378025002e114424f84bd01423d52499c105126539960fd91ba9b5b03a401c9496930703a403b4933a55647f246ec51708a120c60378021064e0ccc9f690e48b9f07ec186c0e91f4101d618681fb00d601bc0ff903103f23fec6ce8045008606140348123106245742e885cf00ea06cc2b581f5107520c6035806f1b3a06140748039019e137c46684e5093e1cb4819847f204601dc25e871d1e8a1ca439e472da92a4b62186c04500860614074803901b2033c0378021061a137c46684e5093e20c446e89330dea167c2d185950972071c7a588730e5a11fc21d887913061cac39e866d1f09260e0c280e912eb00e4958472d81b60364037806b1eee408c823873d020a1cb439590fd23b64cc2499c12300de01ac36a86f11e2236747058d7103ea04140ec903d087621e246ec0cf09ca233426f818500de01ac02f84bd096612fc37a8d9d1c16385c23f808f1c3a1ae43578df71c3e13347f94831819e139426f804500de010c0368de110623d9425e84bf216e4b6423f90c2906301ac037806d202e041406784df093e00e439e872b23b6201a186c04500860614074803910620c32356c5d70d5920c6958875c861b170c0228043030a03a4118807581b2073c010806f0086011403a8f4b038e16440ec806b1e8a04140368f65030a03a401c830d1fde3ddc23e847f1f023e1437588dd1f860b543328f7f00ee3d7441884150e061c6a186c06f1ae21bd203ac1d1039e01bc06c80cf0042005c05b859b097a01d40e3830d1c161ab2186c0cf002e02dc259859b00de11f418686c71c3217442c3430d819e005c05b859b0d5901d60378dad0d5901160378069008601ac6a98e81020a011478380751d3e05e40fd816323b61d7418685d712ea039449949758bae170c034806f00d63a040fd81791aa608c40ec8932861b01a4037806b1d02010c03a8e9f03f604140bc81630e961e043a2806900de) (q (ReplayFast.packedGroup 6 0x160435b81af02ee010c06780690e5a042c26f88cd09ca127c263882f0de2168c2ca859f008e11c42bc948110e6141421d8879062215a40fd809f02ee09342a38043020a01b4034805f1106524c374816310fa20543a286db0e521c1c39e82651c7d0c46034806d1d2e3a6474593ef064e08043ad410b8b0206bc0bb80690bae17442b6856f021607ec1048ea482171e4c37a84190992036c0368069004620b424f933b05e620bc23883111d2e3a64753810b1d490c46264806d00d223e41888ece91f31064264806900be058473089611c9d20be036806900be3b1474e81611c8d20b6067806d00d213844a092d91d8a3a747728e771e011e4e03486ef0daa354426389448e5b1324082806d00d220b439685d10d5a35646a28d491a9a1c2610487088e5b033c03484df119a139425f879311f207ec494882f01da35343968eee925301b4034892925b235241938d4c925301b40348eef064e3b3a47cc0691a8a1cb4753482f899246f23c9c0690c921e4c37a482d905e01b403485d10d5a35646a28d491a9a350c104882c905f033c036806909be233425f86f51a8a35246a68d4303f620b60768327237d16062c0808f00d220b425f84b30982355437a482d819e01a426f882d0ada1ab441784371aa11606045808f011201a469e8e471c72392c23885811f8a394243bc74502c520ce1cd93b08eb704148de474f8a521b4235bc09f049a011435b80428e1b03943ad46b780d20b6c3c9845d0d661d3c036806f0c8a1adc1e88069020a01b402f8369059e0f1c30a88771d9e3c0475d86230826011c12f88330e1a517a43bc06908e2261c4c78eb288bb033c27084e508ba175c8b247939ab611c46a8445d81b6033c1e58378814701a474e847105b63a9a04fc24d035e05dc022804308e611e404f80a30e8241f422e82db20d91176036874120c636e408280cf23fa1c6c3a1843120f6174426f84e5018b12fc96c40a3813e011423c8473008600e412681af02ee01b4051906720c63d3c16a872701c6415424f82db1dda4182051c09f008a010c01c824d020a028c23c81af02ee0b6c7ad80c5059e417a051c09f049a06bc022804308ba028c07180eb1ea1028e39384ad093e06bc0bb8105019e21dc8fe871b0e8610c405187931eb21a8c475c5d109c91c9e0678025002e137c2b68450814747f438e872900721c9c051487788f200e40828f5120e2031416a90568f2711e401c810523fa0c9c38d87230f020d543938f5b1eae0b5404784190e063d32393c2fb020a47f438d874326621c7439484790072008401180c501420c040e781d70e4e0b5483982f120d51c9e82c93ed2071117604f804508f211cc0218039049a06bc0bb810520fa3d4c06282d520b5027e022847908e6010c01c8177049a033c07481fb013e175c26f84e5093e12e425f8877126623e44758f6e813f011423c8473008605dc12680cf08ba24cc39388cd09ca027c3a087930d72384c37a4793819e1d0427290ed1bea4b6204fc0cf09be127c272893308f211cc3c988f9013e3dba47cc0e90d723df4475c1d925c11e4e78888f28e4f07ec074803902ee041401280170b8617442b688a70462114424f87db0e4e10c47c782db1ee908c60fd81050f26476c3ae823103b23df416d8f6e914f03a43a0929f0f2710c47d9911c8e833c4476f445d808a11e4239804302ee09342b3845c8e4f03a494f445d83f603a401c8547020a033c03684df093e117443b84ad114e3d9c862812f8e7a40f426484190e561c9c3a091db0ea21e4c218812f0919229e0678f1125b921de06784df093e1394036805f217a3d8c9fd86b901121cf485f90b30e4e134419587de88bb033c27284df00da12f485e8ddf25b1027e074803900ee07640fd80e900721c7439087290ebe027c1f1822e818b097c04480e324561c6c3a191cf0e06058c22e80c505591c5e02181051b590eee37484e90e2d09361dd8043049a05ec08290a10b6e011423b84731ef6010c09191171f0a3b7c0228479008600e423b806d2262431c7c5912d1fc2022420c91fd0e361c0c16a90ac877742840228877049a010c0bd812300d601a4421885d0366210c23b84731ef6033c26f88cd0dea01b44ba84b908120eec85c90ff073a23e243bc045114e093406784df08ee21dc25c84e50d46127c0128017247e25a422a48a7819e137c24f8045049a11dc2398f7b008605ec23c812300da017c374881f0fba229c3d290c91f0a3b7c8978f8d099210640b085cc914f033c27286a3008609340bd804508e611dc03686b9114e4d1485c911b23fa0c9c26886230e361e9e3d38696914f033c26f84e50086048c25c937f290921863ee85cc854f009400b88a7247e1142126c043049a048c1538861019e137c453c06f00d6150ca4485a7108624a42a4854f13090a9e0be812300de01ac03481b30a86169c45394270b620a9c01280171e223b7c7f788670af21142453c8551086155442e4867824601a4a4081ed10750a9e035806f0a86048c9c088510a9216dc42a424d80860414022812300d601a412682a71d4606cc0fd88670992058c787923f0e8a3e1442887291dfa10dc023884f0e7a12cc7264867849a01a4021812300d60a9c0d9882b1d46355c0368ecb008a033c02f88671e2e11c477e8f851dbe3c3c726841902c2076424f883b2696) (ReplayFast.packedGroup 6 0x457a012c06b00d2048c6a08e8508de39fc7f788dd054d008e0358069002e0114012802300be350441a8e7480bf033c26f8473013e11e403580cf00be027c03588350972400202fc4e5106a4b648034023804a005c0228043004600e42398479013e3e6c05188f3093e027c035806d00be1bcc2ca8579097212bc80a902b1e863fe481282db0112132475c901c81473e6c25f8473013e11e403580cf09ca1d0496c902a8047009406784df0086005c0358069014638dc01f808900da39e46a08025008a036c02f8023093e233411884b90b2a12bc73f85791d0611c473984c91d1247a416d82f912dd08c6034806b1a821bd20c6c5a303e9028e00b8025008a01a40358d41019e139426f8741097e39fc96c84711d11009600b8045008600942398479013e00e42eb85d10bba170c03580cf0dea1ab47f79001205240ac7a180e9030a07fc35a925b0fb5027e0358f111b3500960358069002e01146a0932b0bba174403580691d0e449c73a806d1cf235042eb8fef0ad6221a00bc09f049a005c41a85dd0dae1b4c2b84017813e010c00b817b1056011423c8473004a09340828123019e01b405184e509be39c42b886eb108641f485e8209099e03a449991bd21da0cd4359911e82c3167c29240a3813e010c00b817b1056011423c847300720094126810500da170c2e880a303f603a40b090bb1266229c11841618b86010c00b817b008a11e4239809f049a151c0828123099e10c4a13874d0aca21443eb885d077616a2051c06d00be41ec831907d0412133c16d8ff320d9005e012809f049a010c022806d00d2005c0bc818d02c217742e885d71d4a351474e80a31d2e11c474c8351061d063603486d30dd620d418784711d39058609180cf02c215c427785250b3e137a0b0c0cf0da61bac2b088430b4e233426f910d1cf6117200bc025013e09340218161002e15c4421818d0b4e443200bc12301b2033c0348021002e13bc29285a10b3e164c129883b038e02dca40418d80d21bac2b08e7b10a2233442c860d10ae10ec3278f0082c3027c12681610aca21720b0c24d0a8e027c012850d0dd220743d18487013e010c091942710a210dc427843b10ae042e34286d5227d009604f824d0a8e010c21781610c921bac012817910ba189401280e9008600e40bc9498804b058401280170c0e265c0218123284e010c022824d013e05842c0810b0dd6151c1889181031916062c0824c8c0f09340b086eb1e22027c35b85710a2e1bd4a4686070ce51ade0218123284e211c7d3445f89d21422188c5470b9a2152085cf11019e01b4034805f02f63a5c7f7874105b638ec74c803f27de4cac26f849f02150586126804500860c4422f81608b033c4441a445f9fde05ec22f851721d5117e7888025002e11542288fa528d211760368069061e117430f88351d2d11764b88127211d0c3e03488351d4d058612681610ac209340b08311085e027c2a3806f00d621442b288551086169c2a284e70a121eec3ec85cc82c3027c217824d0a8e009400b885d02c211542b8885108ba0c3a0b0c09f062209342a3816110aa0634430881e862310bc04f824d0a8e010c082812302f207ec18885c308be15c442e818d103a058c3d191730e4216049c388570cb6121c01c89828b030c442e18f9a88bf0c442e1804302f20884788809f049a01bc0358025002e210c2d385610a8a11447d284f70af21bd4418871710cd0c460218179013e093442a8565008605e404f8855004a005c42e816108aa0c4422ec6db28d22162188c09f049a010c0bc885d02c221442178547061f1b9c40b87bb00de01ac2db854509ce14220b0c0430246509a097c03f0fb5042e187825f064e20e422f872b02be48a204fc0450086093404f810b02c20c44788842f035e05dc393849f0972117401f8547020a01b403485811d2e3b24072812e8b0300fc04c80690b023a6475093ef064e132420c86b7041208041038ea51d163a6c2e887090f2e11a49fc861f1d524fec753470980421ca405081cf27d91ade02f8581007e0264044810500d200848eb8877073a1ca474d80a1039e4fb4a404581807e04147a24311835e05dc082806d00d21d047258e3b1c7e023c26485810622390a2c0c72709723c4422ed30308b914160828310878b0b6c78c4161849a05840854311864e09920b0c4ad0e4d042e04f824d035e05dc0218105008a033c03486b70b02042c1e281fb0a0a137c24f84b302c2391c0ec8f1d10bd058606784df0966127c0fd810500d2104c023847102c2134443b87290e7a39449fd8e5282c3033c26f84b300d2058469e83111ca1058606784df093e07ec036806900be03940b0875b1d9e3b0419593fb1da115be36385448a0b05dc0d78581078a04142e185d10ada141420980470ade251436a8941265515be0fd8069093e12cc2b780c1099e1f6c727456f80da01a402f856f1d820584721456f83f60414036806901da1f6c71f87091c9d14160fd806d00d23b147728eff064e03b426791bc878b01a46a28e9d08e23a9c188cfc3019e4cac26f94ab09c90c3e16a8e9482170114126809f0b021adc0d781770086041406d806d00d2017c011810b1d423b2477d8ee903f6104c02380ed10ee1ca4383896d04be3b6c75b82f305f60c3c9a78e4a84cb07ec1e2410b808a1064264824d013e))))) (q (q (q (ReplayFast.packedGroup 6 0x158428f457d836a15f280cc4e91e85405e215860ca02b05d42a250138d024b427e9cfd3170540462f886d09f8b3f14569500f87ce2bea801c54726253fee8a286e29ff317b4143860e9fdf19fc2f486630c193f9e076948e9fcb4f4ca224fa18d1a4a427cdd4451217242c3f44a4394860f841f48fa094873e6c5214fe38faa1e727f0c24303e93f6e1f08fda9fbf0f9c59b4fdd887a4e3a7edc3e716113f4e1f18ad89f9f0f8465c4fcd8d8a18fa7bdcf7b0fd13f161f58a5088971854307844b26e53f0e2b486ec9f1717a47c54fc187c2293a580c3e716013efe1f18ac69f670f8c5684fa786ea49827d2c65b288d3e861f38a38948728cc1f18a428ecb1d9413f4f9b87ca0fac5624f9788a2184a7c7c055016d3e2e15c86429f0b0da44344a4d87c229325bcc3e916f13e0e07a80b69efb196c5b84f7b8f82143a7bbc42b0be53dd622e83209ee319b43064a8987c22a227b7c5e90cc6183a7b3ca4707ca2dca7b2c423093121a6149831a90c7218c1f483db10d1218e43183df11593d8e90a8e729ebb08a41128a229eb70f7c5224eb78cae196c5c94eb39d6e3aca7acc6570cb62a72524ca49150d3d5e7ab8cf10ab6288a7abc5550ab228122e4c5c91ea3460437148f39ea223ca7aac59f08924dba7a9c7f30fca51127a8c3e107b63092491c01712453d3e12588dc9d070f6c7414f4d805e007c0aa4f4787b22d8a7a2c4e901663d0e2a5897b0dd13c761ec8b689e332d94728c3d916f1393e72783db1ca13c461f083db18593c3e1f08c2b87b630aa780c3e119813bfe2a586e3102e25ec3f186c10bf609ec71c4ef789f200ca777c3e119393bb61b48320846f08dc06f497b8b46205c40f87bb0fba25ea775c0ff03e13ba61ef8a4a804b179c36d802484f309e4135860e905f1b6c417942e9dcb29441f28b7c9dbf1944a254ecf8d9614f2760c65d0dc53aee10a8eb9822e071a75bc3e907c22a3a759ca5707ca2e0a754c8170dc93a9640b86e89d4313ec08785449d371fc440086a694d30d945344e9989f61b4274bc4fb02e2151274ac05d08a93a2e1f48a5a9d0f467c2874e8387c230da73fc54b0a1d39ce90b8b7e9cc30dac1904e5d80b20c82728c3e11851393e5b083d916e9393606e82589c8f17348c086e89c77251448c4e3986ca0c8271bc6650c1d36b652a83e517010a7e225829f0c2534d63fc87f29a03083406f4cfb8cda183a22cc4590bf533e62a4854b19f92a0e1f08c8c94df205c3714a6985260c8247cc94111f1292611389fa93570f7c521499796f60f94527498f931e0fa41f08a82931f29241f28b74930f19b430a4985868a1aea4c1cb6d07be29524bac0d301a20be401681c492e30f6c4d2496f86ce0c824b6c96d07d20f6c539496d96ca0f7c526496987b60fa4537496194920f7c5b0494587d20f6c53c494187c20fa41ed8a6891f323e4499c3e507b22902494c5490a962e5248ccb6b07be294a47cca4307be2d6a479cb7107b22d723d6c4cd0f5923762ce945891ab080c8e3412f81ce478a021c64d00850396072812e919b01949f848bb81d249f2453c3332439228e07d91e49073010441c47a58f4a228a44fc20523e9225636b9448910f13449fb48838c9a340243ec33d27d521e62b39406865f061495742eb865e0baa412c0ed1049208e26488229037082c40d473d807e1cf243bc64b274921ce1a493cc90cf084c97f41e981e207a2407c063101d1ff607187fc8af308642bc48618cd245ba42fc49b093213c420e852490b3188c382485187c20f6c47e484f87b60f9c44747ef87ce22523d8c365241919ee1f3889e894b213c42888d9116e1294444867b11761a1446488d50cb2216233dc08f0112129c3d887ef0f8a022c04688d50cfa1b0489e867b1189129645b808f01121a1c34488c911aa129445d4859a6ca17943f983070fca17ea33dc08f011a19ec42bc68d10ab16f437c4851811e0224428484f811e022442788d910a31a0433f88d5117623249b287f70f6e2144254484f90aa213c45d868910ad215642a88c90d0e215e44483dd1159215632c88b690a310e445b484f93121edc40486aa908f0fd437d47358e6a000400693469087115441dd48908a520c698e916e905f4dac373482d82fe52f2415c6ab27b61ba23edc0eb0e091e4e0c2803926651d6e20984648e830bf48ef472f868a1a82382d3550e091cb613189188e4f13dc2de853c8e2f16f49cf470987b60f644e546b7a74e0f641ef8a828d5b26ac4d4854f136d18962cc85208c0f1964329865d1a69172e5068651140d16a65c68cdf02562a5a2c1c64b0cb2195c681458199fa33ec67c42a7806e0a9a2bcc11f0b0515ae3a481668a1b097c19982aa88bb03bc9a143bb8da24a6c1a8c5f100650c46318916e861f09c48c342a781c64f1c03b424d842e08c408b819f230a13dc921853c8463045c90540db8b3a212a051c0392785027e08783a72669017e13482ba808b022c08482012389010e36d85e3289e1b92012c5cb0dc9008e311945c802f033c036806b0086011400b8023004a11dc01c847308f2406481390350e820b6c7a3902101c6017c26f93fb093e40dc31182d5202620e4397945e80bf008c00b8045008601ac012847708e6409c03487411e8e048c02f81b3200a07640c2934b1075017e012847700d611cc8138fef1b42) (ReplayFast.packedGroup 6 0x22ea9e6c20902d14f2607d85d109bd4f1e075807aa2eb15548ba919ca78713dc2de8544a7674f6c37253af82f605e475353a78cf209ec171831aa73b1a0c1b686baa70b02dc19053838d0e0574309537d84ee0be22ecc1790bb145b6059916ca0d719fc835429f8d120a7a9bbc68526f924ce1f089329073039c41c50978b22425a0e1c59703850a2e343828aa6e7164c9ce536f811e50928ebc06323ad4b3619692cc8edf0b9c3b751ed8c464fe48f682b0a6c71db43908077000a0ab293dc08b24f54d5626a8498a69f064c945435b86d60d6c06f534780b645fc0a853458aca1bb29a1c66b0dd94cfe34f86faa6734d0437f4703a89a1a643c486630e054cd63b08788a6571a343534a6587ca299267dc67f19f54c4e16a8320a6170cfc9f3530587f20fdc06f52ff87ee1bec19f920c831f16640c74e618152398297dc05700b607b297bc091012e131a974c093012e163293cc7a51dfa49e478b527d82e249f28a2c2bf07653a668c08e9881df024c04880cd01aa451205cc0ef01714b862f584450c194b7630a860f0bd61142967c3e112854b2e33f844d20d54ae616283b2a56f24d432a8926a5631d4c38e52af84964d2a955c92925530f848df50b7889a42da950c4f109ea461281bc5a1206604fc81b428b8bda0a2c307427984f20be2726c0d31c994a7e1069184a53b07d40f88111279d48a602d8154a25708440f650cd85f2427606984de9f2f17b47cb442d89f210b21aec31f06420d7417c509b87b22b0a84bc5b1273d425622284f30a493d7e7af909b060242527cbc67f1f2d3dce04b92289ed704f412081f49ec33d848668f73060a42727b0cf6105fa0c247b54f619ec20c0484b41c3838644aa60ccc190a794a6606884dea52b0174306528b842a045c0ba527f842e4612914c41d00653ec67d88c3f0a9e31527d8c54b24513e661f383db15dd3e5e00e80311f2d39ae7428fb11cd605fc7cc500586da0c824f4c54b13d13a167518e85030a4012751c17902f63a8a824d0791dfa43a47eb928b209149f68b78540885310a424b527988e23c1a930c59709fe070c24c858ca4b707042c45243a3021b4291fc33b0c8148de20d91fca453155461d521d8a5209ba90bc60f0d9a17ac2f68399026e00ca901cb110a962c328fec383070a00ca85bc445216d46061c39180a3f3015c95451f5874e1b428f4cb1b16621524595514f89ee453a8c0c3890065280e5018a010ab23372501c5530a96280a7f9c0651fe5142635f8508a16f052c8f2505da30240c267bccf720ba42dc68d51e5a8660e641c18032a3c713ec1c486d098334e142b84c11983230428e3c54b17b546fe82f8c8d194a152465c505fa0be153c2a58c82a3630e2c368473580ce1cd28c3c1730a89460e08981150da108de1208236a303084c0f741a583e206940f9516d8b464cea8a7c5970b0d451612c81eca27b04440f85131815207c2896c23b01be02a446e512b89fe1622894c293063d449e054831ca24b167437a511f81520dac18e511b89fa126250dc3e7172526fe50d854f0aa626fa50dcb0d0ab62702504ca1b0a9e154c5044a1b99c6156c50d50ff804e43fa88bc541261614f2889c5e5287d443e3268657179519f617184890cf9443633982e0a1db43b45e9510b8bca19da69dc64f1a75441636e8fe4a1f310f487c51038b6e513287fc01902aa40ca87ec6710dd943e621d8cd892cf259c37c50f38d2646c22bdc67728aa15ea876c659172943ae36883518bde0d42275c4410a490a5627585fa850b0a1414a80328953026425450e789ee1b423b0c699289a1c0e97a86ba89d71f9c27543078e06097c3b04303860e20043f187f128460c0c33c4f539ea619e286dd0db0dd1439637190dba28a508a570c3e315c1433e34e83632046037a865d2b70fc1431e0da81eea18b016496750138b46404a22cc3e716750c1e2f286a905fe0c1c22c86798bca19e27cdc43b0cb213a47cd50c3a8aa19da807c06f01bd3efe1f38b129f673efc8074b0196020f847d94b0196022dea807d00f16e13efe1f08fbea183048c28750bf887a3e6a85ec1ef03e242ee0298154a16f155c67350b58aa22e2a859c68d0b4e1be240cc7c90f9620643fa86e50d7a19e2856c3450df5138e07f84e2a1534ddc2bb50a7852e1842850c4f90da1427e1f18b10a133051c150839890131f744045093a0fe423e02b81f2a10717a43084f6f8cfe3dba840c67f0c291ed6274848b0a9210dc28484a30f6a1efa83fc1ef03e603c405c507b82da0eca83bc4e9227941ce00e803108a141b602882e0a0d719b414c8614a0cf110c3094cf799ee4172832c54b0a9e154c5014fdba7be1b927e9cfdb1fa5418e65283e1175941861f38b1a99ef15342a88cf6983330642a48c06a0bf417c64d492992522e545df8549175924a683089290aaa2e1a830cb8b0a9e2e8a82fc55518fd4176513905b941a152450f50598bda0a1c30950578aaa273282ac5e70d1e19e280ec5a12039411e167840ea08b08440f7503d8cba2e3a81ccbcf0cba2e4281bc0cd01aa09649475033812602440f9503183de07cc0788258a05f1274263502d898e03d4272502b86720bca814c42d0065239e36a88e69ee319fc7b85027883a1262812c3e71685408e123840e9fc304fc7f05021857217a43328640a03f17a48b7501d89de)) (q (ReplayFast.packedGroup 6 0x8da120c6d90da61b5c49486d523d209f468f8cf91a5d08de36c86d30dae24a41e592a8832b08dc0ca86d90da61b5c49483db1f6108de11b82410c92151c2d4847508f62a0a2d4c237032a09042a394d50c921bc436a86d70dde16a42838cdf129a19346708a0d0bbe16e467a9366941b136c377823d141916a632485a9150530460db890295071b5436b86c709aa113c7058a830baa065c29f4a838d46048c37886ef0bbe36e429d81b31b360b642ec86bb1bea1d2c37b8781104a380a2d4c6c708b616dc29e4237832a09042a394d50c921b5c37786d90d8e536c11b8a030b52136c22d85410a7a16e49b385d506c21aec976922f11e516a60ca823729b60904324854702461b5436b86d90b52141c5008cdf170e061c0c4864d024a33845488a83269646846a24a83a9aa1bbca6f94cf150608ea2d4c195046e536c12086490a8e1b5436b84d5089e382c2d48553030e337c6dc864d182233822d4c1950dae1b5412084d5089e08dca6d854729aa192409186f10da61b644e68a0514021934095812d140e1ab42d48d5100fa1c6c3a18c110bbe36e429d85d91b353046a6a86ef29be533c7d386ba8b531bc436291a1059607cc0fa8641041a533a11bc6d50dae153ca7341958482151ca6a86490daa1b4c36b86ef282e16a423a848108f6065467b84db09aa113c7058d51010a468400f916f046e537c506d4cf1506037a11bcd6f02464d2c50641958a8e065411b8c109a3b01449524c11a82e151ca6a81230da61b5c37786c71a3a02046928d31033614fc6cd83bf05960b646088ddf0d760e749788e029a631b5436b92a49a4b151c363819b0a813476a6a86ef02d635446a9915901be33d634d8a8386c21aea11bc6d50dae020c6a884d9089d065626d941702461b5436b86c709aa113c7058d51046e11746b78a0d032a175429f4a0d89aa1bc436985df1b7216c40ec917d1546358c7064237a9aa1bc437782450bbe4d2c11b804b06c21aec16994d28b531b4c36b86d919ce2e540948a0d07962a0a120c54729aa048c36986d929c616a4a0b8cf10a0e33d46838b9502562a7c68e84e50de21b5436986d701a6034412094d1079607d48df80a9015647a4227834f1be908de11b80df0432525a68ec6d30db22e54122934b01ea138425984bd22da418267ac5a919e2538c09186d50da61b642a48cf5178e34bc0958ab9048a4d2c07a84e1096612f48b68fde99eb33c409186d30db219645e98d3102562afc122934b01ea138425984bd22da4092678c6d50da61b5c69245a98daa1b5c2d494e50cb6197468e45a9a9c6151c09186d50dae1b642a7854b19ea33c42d48b8d048a4d2c07a84e1096612f48b68fbe99eb1bc436c8eb70cae04ac54e8cf529d30914a0054e38daa538ca74854f0aa6282c32b8a04a9d31b5436b94e529cf156c32d8a16a9cb1b5436b8cdf0cae3392a71c6d50da61b5ca7194e51a4b347c692865919cd539609494e0a9c71b543698a2b1462196450654e18da61b644ed85511729537e3638213041e14faa6ecaab0252295aa6dc1230de21b5c36c903310a528962a585531449536634e86baa9af14ec2ef416b8d8e05ac29f82130365505e09186f10da61b5c36c9033282e25daa6ac6c700d601bc2a054d3868a0c6aa68c6f1046e037c07981f4a99f1a6c8f3457b891615eaa66d16f0a893f6e2f3868f0ca23f6aa63c68f0d4d52fea6394bf13f1532e0548320a97f0f0ca5f47e7869a1f9aa64c6d7263d531e1ec89eaa98b4e3c53752d5803a4b52a60c0eb245552fe4e894bb87b627aaa5bc687064152d614986870c1d52ce2cf84470a3d3a6674c80328e0719fc38154b18b821bf2a57c4f7085149ce201832924e551d6a3a922a817313bc0b685408097012c05c54ad80aa4e5a9bac4ef26e9432e27485e5087a17e424590caa9573e942a78ffaa94b509c2cc855f2943016c28f524f8ed248143b1877d249d527e3428614a93b16842925499812a0d148f354978de207baa4ac333056147de30f833323ed21662688858a9270d1417c548da60a1bf27d6c4390bf136a607f85de9ac72af42458aae83af075c6d481d91ac5075e0eb81d11ac93e8e7988fad03a63e8a9d9d3b30d5552264c888a504fa2382a42c75f0efd520636b93a2a8ff00ac229547784ee0bca784cf090aea3c12a3ad22d06a551be06884e0a8db02744e2545d80365172a34c3db15ed3e467c8817f1cad1dd613082fd0ee91dce7958f250ee63ca2a2ec02f08a55166018802f07164a6aa2ac32506ad40c6818820f03dd01360268154a8a703dc12c46618c3a517c3b887ed0cc1513e9af846328970034a24c01323593f8e30d84691fc61a52a23c4d30b8d4fbe33f93ee9c6f17a471b43a380c601941d1543f8d060c6aa12c5910b661622a03c34d0d552ba61ed8ae8a7f70adc06f53f78bde11ac32153f18df216f424b49c38d9e14fa4e0d3f11386152c4e04b3196562cc42a689c4a7e315642a98b24a7df0dcc33686baa74f13ec2a047e78bca1f9c3fa93a70bf53a6e1b6840e8cef3a6c33b53eb8b7a453a7afc2e3060a3d7a3edc3e112511cce19387da814b10642648067011e080439d87330f5e47ec394848d243606dc052523b80c248ea9efc63522b14f6e07d8069043e037a9eac0950682037a9e9c4c908321182083c10703f206f245dc5c503fe) (q (ReplayFast.packedGroup 6 0xc6445284a10ca619d4401ce411d5a0c2476946539ca63bc41848ebc8943025c04880951c963d7c76d41d3812e02540498f051db23a440e984a11322200c420899b0cea3c3437b8f0912fa21d42ca865312ed200e43888030dee210243dc3d51de521c60498e91012e416a420c0931d22025476c8ef307aa247a401c0951db2025c7828f0d0cea266a329c96b236a46ca250c0951db202441e683d107920f0432982c5057e128477383191d6a0bf442046538c2e024c74880951db2035c06a801900523b1c131904f0ed247ec4018eb505460bec3294803812a3b6413180931d22024472480d701aa0c14329c2eb1fd5128606a802707820f440ba8e810792025476c80cd0122192416282bf1dce0c6475a82fd113217dc77c93451006096474f41d381aa0334015802700323fec90f81d30942194c32783cd07a20f241e081751d0221344018e9f28a20962401c027003205e40c08e6710063c1a329c0931d22035c06a8097004e00a41e883c102ea0aec4788e811d8e0e7430e8ef31e1a504437b8f0912f1128632989550c9625720e9c0911c92025c7828019012a00a477c84a1128e074c2fb8eb507920b3c151942b2675074e0e989550ca7193c329898c83a7025c0488e491e0a3be4250894701263a4406a86490d024bdc2ca85a310e211ec327927910f60f341e881d30e8e3a7a438c0931d22253c6088870928f25943278946a43f2644327895ea36b00ac00c896b08ae122c43a897ca36710f477c510f89ee163a82dc58b1e1225f27fdc99901ae0354013802907820aec47a8ec7079a0f440ba8e81073a3faa225c68508953c6e018802f07153ae6342860c9c0346841904d2f8d064b420aec59f088e05749bb4d1b9ff65112593c65b29552806343938a81e70c7c07980b691770a3c18d48ab8daa1b5c6fa92a51bed217621e94448ffb487c3fe47c381ee013a39fc6d50da60ae4339473d8c8e19ca2aec3f50f09141e8878bc10ca22f12282c575176d0d3e9228640846f1ae46e540b58de2092c0f74047816a011ca6d823702520d3c2a794db0a8e535436b80a314050d3e36986d720b61b4c2a3885d0146289a133c4b301ea138211bd4e10db206562a78553139902d605a80470da61b5c0ca8a1f0aaa28020cac6d3016a1b5c2ab855919cd02d62a394d5016a1b5c02386d31a3628542ad8a02816b011ca6d854701471bc4986929128020d2ca6f91e68143092c2ef4083a36617e2040d30d28020fdc1fc91e6808f0f2c0ca80470102020c69886d70daa115420e817705be0b640d582cb033638747128dff1b86379c6d2808f09921412041c0470102020c11b8177032a151c16f82d903560b4c0cd8e131bfe370c6ec8da501da04142ec874523b64a1c27087290e7e1d742e1849f10724b1478d8d79039e02d404180690dde1b1c16f82d90356066c6ff831b1b8614fc2018e09043e4f12023cb27014208dc0bb81950daa1b4c45d804708fa384c33986350c620b5416d86171bbe38546e78df528be46d40514047964e02840ca86d70db21cf40bb8b27046e011c03e87210f861c6c8e788bb01421b5436986d70dde19cc31a863105aa0b6c30b82671bbe376c2838ce518fe15741a7941684cf1b5436986d71a5e0ab4158826704be373c2838ce519ce22ac66f4d2f866a0c9c70048bb964e028411b804702ee1b54369816b00fa1c6c3ca91cf117619cc16682d505b6185c6978de11ba237dc6dec25f1ae70c9c1564d2f8eb6119c2328ddf019233d600982ac9177065436b86d90e7b384c283922e82d7151c67a87a4814308dc02385470d8e02840cb91630a7d028636b86d5089e12f424f842f02ee34bc23b80a1255236ec6b8871d0e521cf2050c6d70daa113c25e81230de207d42a381b3095a127c0bb86c70a7605ac2ef858709ca3ae407081d700ee1c7439087290ebe02846b288bb1aed34be36b86d5089e12f409186f103ea151c0d984ad093e05dc36986d90d8e01f4697871b0e3a1e543948d730a7605ac2ef858712523ae49ac81d70a962a426b9cd730e7a36f26b9cd7127a635ca9acccdd02562a52954c6d50dae01f403b847701c6382c8308d70a45f2e1c1f08c7e964f4aa49178d510a0e351c11b86d50da606546ad86730c2e011c0bb85470dae1bbc16682db1a923534032832704be0ab43b4876d0ee21ca43e1879f26b2533ca688d3d06420c2441c8439164d534637880f509ca13842598d55011e105438381051a82065ca6b54cf8dae1bbc36c8b870aba0f9ca0bc5c3161a139426e80ad06414d666a88d5319ea1d6a917d2a91a8e08dc36a86d3032a356c33986170dae113c24f82cd05b635246a6832704be0ab43b487710e521e7c41c8d3d00ae48bc9528d52a553065416a8d5aa45f1b5436b922f08de41846a8522f8daa1b5c3ad84651aa2104422a40478daa1b5c01c803f008e354469e9061897a113a7e7cfcf177d409625e93589b7b36ec9e98dbc95731b5436986d9178e04ac55c4fbf840e10ca6b1c3e1193508de1e58236847b1bc411e85a98b72177a11bc2370b524c32697c6d30dae1b646738b9502562a7a2d4c3bf0a8e08dc6928d2f29aa16a2697c0d707fd3496378823d043e177a67cc6c70a7d16a611b85a9150533d667a8e0b08ee0b7c6a84cf588de11f416f8d52950709249484a0da9be535406f45a989b6) (ReplayFast.packedGroup 6 0x1cc244cc821063d225e44b861d0c3e387a44bcde90c363782449c5dd0ae1224602b8d30911b3c6c368488b8bb6492243dc9b1154e04a4528486f81ea12fc26f465389d2465c2bb43bd87ca0f64535425187c60f9451d41d3990e0f6462140a580621152043c0a503a6194c1288087111a225a043c0a5077a440c0438655014a074c329825110dd0ef60438655014a074c32982510c920ef4437c86f07c622721dec699077921be95b808685d33dbc15d82e084a31e140528849076a20da0e9c08705d2196c0e9889707ce21bc04382e90cb6249c12888b890df074c1ec83e3112121960a5887a83a7074c05242e985d2232c43283e11261219617488cb014a21241f3889885d3243c052886507ba2262052c86f11160ba405288a091170ba4043865d11160f74481488d87c6249a445c0870cba225a43dc5a12065042600c802905462084084486f90de021c32d865d131921be043895d0cae2552329c3690ca5210634288408a1713a4093850a90cb024404a868328112136172884c90a7024404a9408909b025c0488095012602747b48f49091606dc48b48458122024c94648418b3e111c97b483d8d0e29a241bc83711160f74457483787b60f9c4484821803200a44104251876a1e12052c3dd1235021e043891f014a021c128482186d20a8a401c48b218615da1dec6d5019a3fbc33f86bb09be12e49814087810e00ac1de916e8e9f158437643bd819a021c1de86490dda14bca2684e48a230c141808fb8877b19249a283bc89430da435d43ef8d1245321dec48d283e0b1e44283df123d021e04383c9058d0b9e366863e858f021c48f80a5814a50849ff40a5a83a247a043c087014a094642088e083a70da4084c091012a504a052c3cd014a0f041e881d301aa009c0ba80cd01220064049814f04a2042403882c702f606147fa42c79f223e7a052c6491f8602940e9d28f0c920f3406a80cd268a0962052c3cd01aa03341288019004e053c06a80a510a6074c1e0817483a7158403881d303123a120e9c0910126042641e81bd08f22132052c019004e053c04b8091012602940de8faf02120fa44224109879a11e449380d7012200a41128f2301c600dc1e093570c2e187c15d8fa8814b21941e683e110dd021e04383c103a60b1c3298109010e0254324899b13322294052891f05ca1444173867f077e0b4c9348614814b074c1638653114a0b2c15f80a485cf04244cc899b01ae0254350899d0d1e0fbc86e42c78212021c06b809505ce0ef41b983651336266448f86a1133a2294172868f1dc2437416383ef8c3e42c2173c109010e074c1e0899b13320b9c1b488a5123e0b9416c80951db2186c9a08ee085cf035c0668091012a0b9c1bc4109810e074c3248f8a810f074c324808702121e142f494b501ae03341bc82cf1edd042604380d70122025401482bb05b212843c28871059e0fbc084851110060c1444688910e9e224a401ceb50c3e3aaa288ced90c3e3afa1f7c871012a244c47a8935132a227417283ef1da912860e982e98d0e024404a912885cf1a1c894408790e2021a0decf4b1f450426724861f1c7d029604880950137200c04d8e3d05fa390a04dc301060a3aba043c0970122021c04a80930f0a1284288883711f6266c4a19255123e21ec1f78e8f1daa391477a8ee31cfa0b9c17282e901ce132420c82010212029406591c509161d5c04d81bc8e9f21ec1f7861f1d8514460e984a10c9214443c2874f11fd14460e984a1004e00a432488210dda1bec46885e90c860afc1e4838b0a21234637d80d70d4219fc048809507c60c74448482183a61284410487b812a024c76c887b1d212086324874f8df61bf437680d7019a009c01483c907a20e2c28882bf28ce1a8433f85d10e9e181426f80270032025404992f70b3e168c0aa88531cbe395c1ea8e628e9f1b543a745118daa035c015801900520b8415d86392986420c36886850a221142329c091012a20820e9c1d309431284329487181ae035446846538ca621c2468c78507fd21c63c2848c8fa3033400c80848f9f0bf479547079e4a17dc7974653819a00641e8808489430f0425083b9128512861e083d9123d12369ff891e83a7074c250848d0782487a246c3c11331074e25081d301ae00a415d8097012a12343838ec90ca63b4430d89948e0f192430f89990dda187c4c580970056006404a856112b2115423886591dae3bec781832d0992106433a8fe2891b123430f89990c3e0f341e4893507c22342246c0d700520aec324848d13321bb401580190ac2256422a84711d89123606b80290576123492a8e78891b035c01482bb091a3b3437b80951d7e024c7468ec307aa00ac00c89030c9e11d423889911d963b142b08454891b024c7468201012e3b2420c84c9005600642ba85af0fa21f3c8f787a908c21234238849f08a63b12329cebf0cea3b42250c1d30942194c3838841a59e1e5e1dc87848e0f1bf432486ed0f12033447546538f12194c1e488cb11b6196445c46539322266c47083c3133a196430b8943076e024c48f8067012e0244043809511f649541f78e451dea3a3c73e8ed50992106408482e505d2118c4528797051e1c1c0208eb08943128432983bd0f09194e06b80d507820ffa250c6491322266c2508699133a19644af44a18122025432282bf058a)))) (q (q (ReplayFast.packedGroup 6 0x1d0c40983ad1e3e4a5c3f68c111e41204e108821b042e3c8c4d88f1e8eb7087c10987ed1e450cde3ad8f2e81b30364198cf3527ae062c1078f2281b30cc406c8f39066e3c8c107820d04223c7c7908f2d0ba63c9c16d8ed310250cde19880d91e720cdc3e1c2cd1e4d0cde198817f1e3e14cc79880e903ee018410d8f2d066e0854790808b23e648148f787c319ea11a23e1c62318250cc62698ed51e6e08749eb40d981a2036479383350c3a0cc478f93d702fe3c8c1088f2d073a0ac43b8879124621a5a198c33503ee083c79180e9031622747688f3481b3018403881f70ba603641988f1f1e5a08541078f211e46022c07487df0ef21f0a76ac4d109a63cc42978f369da311e4609c5331e61174e2e982111e46304c0bf8c0f859638d22e9c2cb1c6a174c0458f21041a3c8c0bf87ec8ba738d4796833703ee174c0bf8f23058a0b3415f82131e563ce47928f3701d61a9401d84d3181e48ec3ea847908fe1a5c7988f2f0c2e45622e9ce351e5a0cdc3f68f23041a084c7908f3709a63b4401d8f25057a174c769c0eb1e553b461098f3709a60cdc03181f7234603ac762c2c51e553b0e1668f3898270b2c10f8f3709a6085c7908e3501d2036493d47ed858a1fb24d8d23d1e411fb606e8f2b0f9f38d47968403065203a415f8f2528ea0bec17e91491e511f0e1628f2b08061e7635283568ba7022c0fb85d3244d0cc6108821b042e3c8c78f8f2101d205fc93d40d981a2036471a80bf06620cdc1958f291e5a3caca1e821b042e3c8c78f93c102fe0af472d8f248f37018419a861d235a1f7c0028f948e6f01bc04380df278a0c8c1a3833d1e523c9c79582631d860ab407587710f224b8c33a89b11e6519860808f2a8cbf11e406480bf0646106432f861700be3c9401d947900f5197e05f93570ba700ec74242af85923caa0d6c2cb05be3ce407b8f270cbe198479a81ad250a0abc7988c1322ce013c794801f006a3c9438382630e6d0abe3308f350ba63cdc9428f2f0cbe3c9c16f8f39010e01a430f84710826133c231879d235e413c7948345055e3c7c10791e6855f3c9c16f8f390c3e198479a92851e5e11c420985d31e6e133c231879d235e413c794879b22e6197c157839d1e5a084476242af855e003c9e646618cbe3c9c16f8f39010e03dc03486611e5e11ec3e18f3108261f3c794943d068a3cb49a8926d1e6e3c7c267839d23ed1f3e79382df1e721f0c798861f0cc23cbc23d904f0ee21e7c3ad477b84c60cb47978f250e0e012417e8cf70ef60a023e1cf270cbe304c794826305be3ce433080f70356013c0428f250e0e007c01a8737a2de185c82787690ec60a0416c87ce8cbf197c330c1ab00a21cda32fc2df1e723c9c79d8f2f1da2197c79a847b05a6198232fcf3b1da20b7c79c8f270c3a03dc0d687c31e4a1c1ca2f87710fda177432f84df0dc2120a3e1c1ad0f853b4616f8f390d4a37a2330cf250e0e1982766c2db1e553b2e96f81669d9311fc763d16f08363cba609c0f700d20254a1e83451e5a037c9368333041a3c7c790839d18261d2c8d791111cf93b1603494989d87021c30e92811e750ace1038063073a3b0c8f9870b240a003c1594ec38012002c8c94ebf811a098ca304ebd86460cec19e8f271e5a098c1ce82b30e92304a75acf3b09a2134c2668f311e6e3ccc2de917a87633c7c1d88f2c84c30984758c0fb1c690986130827b0c7a3cc43198f390c2e038401d847900f64d5c38e8f3302021d8c79582fd0502280c3834eaf82ee05fc756c1751e3d3aae19282fd256651d2748c4791e713a3e24080eb0e3601fc0c58e8d81fe3c8a742c2bf1e493a0619a80fb04fe3a0430e8e3e84ff01a43b4876d23f61d8c8b9816702c60e7400193c11e5a024c1698217278a3c9406f8f29067a09fc7954e81a8be39f61698f249cf3004400981630e920ab2733c79b0f3a45cc8d781631cc7003c1564e5f88ee174479a4e57839e0712729c1fd06521f7a725c327065a3cac92b8f289c934a6c9dc4e45875a3c7a2e9d285035a174c07b91772792139480984829c8707ec5344e418a623cd271fc2df1e71270626789c11e6d38f600782aa9bd30b647954cf785fa0d52608c20d1e452cc60468fd896133ca49d88f2094d314c478f4a518c4613448f7920508c6004c0114a159e5e280e256902693831324799809727b5227630e8999113926c6037861d278a3ca4131904f22f2473c17e871b1e4a3d942568f2f269a0b4c71a499d9e3e14ec79b49998002002c98d49959e3e4f5c92549918336067c71a84771e6909360fb824d1e4648840cb81171e42080c79684092776216a126c1f903fe07f47908f371e5a14ec126498d80463cc24c5c6230826134423449798a76218479b84e509a6082c920427f84c20bf413f83db243525de05481f492cb33dc4afca0320ca156c2aa8a1492bb0f6c61449598aa6156468b495598ba1534633494796120f6457c49438d060da445d493591d60f741f18b5a8a5714ac368491b93960fa44d34189830606240c58f92922703a4900490f921e0c1417e8f40921f3cf4180900c91ff0f6457548fb93822cc247ac1730a7d23c62cb925a91d70f841f383db15c91c2638489e507c22722470cdd511b7011c6bf48d189a61f7a457ce331c3a188c6f344b780ae1b5436b84b69143016c0ab489d866a) (q (ReplayFast.packedGroup 6 0x7ec185425d9c7e097400f80fb010a09fc185c19b1e3d09fe12e841b1e5e017c2978f3508f601a401580fb01be0c8c00f80850c92109c0d68f2305a60b641e587070c223cac64284031e5a1bdc79d81ad1e4607ec16582d31e4e3c9413f909084bb01a402f916f04ba3c9c31a8f39010e03ec9fd42d1873a15aca4a425d835a3c8c29d8f1f03f645bc30b806900be03ec12e8f3b06221bdc79c8f2d010e0e7406f8167068a1d2c79482b1a35e1cb212ec1ad1e463c7c0fd8e8080fb007c042405f80be3cac03e80d985b238d202fc07d1c6a017c79380d104ba1394a37859b01b20ac41688f2d05a6066c7928f1f073a1432168c21f035a06c42ef42b182ee017c793832703ee03440cd828184fe3c7a06cc0d100be3c9c19380d91e7201f471a80dd24d202140278707003a007c01a8f2504be0ac415687690ec60a0417d82fd05e63ca2158c6170c3e0cc212ec07d1c6a06b479180ed00be3c9c19380d91e7201940fb80d10d460b4c792825d04be0b4493480850e0e420400f8953140a0c2c3be8779240a1f7c15682b10c2e0cc68ab8f3086173c8c076805f1e4e0c9c41283571e5a089410b81ed152d0b4602f8f2700fa38d406c8f3905a63c9412f81ad1e4603b4193806503ee03440bb819b1e3e0b443be88251e5a085c10f8f211e6e022c8f9827f0562132c1568f311e66185c9cd42d180be3c9c19391db240a0aac1ce8f2d042e20b212ec6a301b23ce403e8e3504ba49a416881b11ede3cd48ac84751e61097606c8f390e0e0972168d26900a206c479a84751e62106c421425d80be3c9c792825f01b201f471a81ad1e4603b41938f3901a23cbc3bd804908e211ec7948f311e6a06c4042801d003e455c30b82ad0ed248143b1877d0502209417d82f11e59075626781d51e61036603e82df1c6901f606c8f2d0422086c10b8f231e3e4f0403e8233a2e6201a03ec07d1e720364796821f1e6e1e6c10b82111e4603a41198f3103aa3c84045805f1e4e01940fb872124563c9412e80ca83ab134c2658f3b03aa3cca12ec05f1e4e0c9c12e423381b23cb410b8f210116084479180e9043e3cdc10d8f1f27821e6c03e8f3900be3c9c0fb84cf08623fcc8b98f2b0e4248ac16840d980fa3ce406c8ecc83ab108c18840d981b20c2c78f820f1e4603a410a8f210116087479b807d1e7207dc068840303aa08d42e184e500be3c9c199806503ee1a8c35788251e7623443bc41d581b20c2c78f820f1e4603a410a8f210116087479b805f1e4e0ccc03281f70eb21d7c3ef9363099e185c3ad8f3081b30c2c78f820f1e4603a410a8f210116087479b805f1e4e0ccc03e8f3900ca07dc06880d906623cec35784e50b8614cc79884cf01961d7c16d8f2b08060754119430b80fa3ce4068830b01b20cc40bf8f3b24ea3c8a185c05f1e4e0e74199807d1e721e744d88f2301d23eec988830a85a30b44792479d8e9646bc02f8f27073a01f479c81f7297a1434075830b9e4a09761688f2a80fb017c793825d01d23c8c107820d04223c7c7908f2d073a0c2c4d888a70e9645cc00291af0e4201f430b9494861709740748f2301d63cac06880d906623cec2ee932884bb097402f8f2703ee0c2c798861f08f2513c1998f2d0f361e748db807e8617017c79387ed1e6e09740fb88131e66023c18583310f363cb44669205181e14cc78f4c0f86660e74155800f0e151e6e108821b1e4605fc78f430b90263ccc047805f1e4e1fb479b825d03ee1e6c79d8c0f244a48ac03b8f2f1e4a00148ac8617235a51841968f2b06163ca2607c08f00be3c9c03281f701a21c6c390871f0ea24fcc3af88cd064e3cb479582110436085c3598f231e3e3c8427293c10aea170c0df83d9046920b679093c12575204e02f8f2701ba357c9cd861710263cbc01e847f00f61c6c8e7904f1e5245ec27b937c902712b47b2425d81a203043f68f37099e132c7988f330846097423f8f2f095a4a649aa84e084bb03043f68f37099e3cc412e871b09963ccc211807f00f60cc401a803d1e5e12b49d692988fdb017c79381f7043a087c1098f1f10263cb2158c0c900be3c9c30f84cf05623cdc10e821f1e3e0e74796425da39e032402f8f270fda185c82782ad1e52097406e82f88fdb1d0c060805f1e4e07dc3f68f2d0eb63cdc10e82131e3e204e4168f228fdb084410d82171e463c7c9e088068eb7132c9cd8f3280bf07dc02f875b1e4606b41068213042238d47908f371e5a03640458f3b059a0b1415f8f391e563c94075832900761fb491d84cf09963cc4799863d27351fb623f84791e5e3cc431e91588eb7303c02f81f702fe0cc40748f1f0436085410e82cd057e0b147968f211e6e3ce47928f2b0652022c01d85331e6211e4267923a80bf017c76245d381da03ac79181ad1c69017e06e82cb057e38d4792805f0e461e044098f2d0ba63c7c1078f230e82477c79482fb2291174e16588130eb63cdc2e987430fda3c8c10693c10861204e2e987430f3b07dc10d82171e3e4f040b145d38e36017c60742c986561e7202fc05f1e720b241618f2b29823c9202fcec510260374075807f2456120423c8f251e6a3cc402f863d1e7614cc2e98f1e90270afc409407d80fa11fc23c8c119e5e456479848139e4a204c76249b1841e083478f91d11e41204e1658e3500760e6c07580770e36) (ReplayFast.packedGroup 6 0x94a1f8c5d30c2e004478f82611abe4d8c79386390c7a047479d8f2109a649ea0b2c2c91e56174c017916f0c2e13ec00882611e6a14fc9eb816522e61c849b18f270c6a4b4c79c42aba78e0014155416580223c7c081852f27ae0592175c99923b10b260088f1f020600bc164833b067a0ce47938f2d1e5245bc30b87fb05bb1d2439642c9804e017c40542c1858a3c9a101c755240a098c0dfc39d055500461308103005e045c790808b05ba080c0088f3b067e0d2c1a283491e563cb47948f270ba60f5403281bf1e6214ec79b93f51e66227c26591c8837f0b740088f3b067e3cac1a48f27022e3c841a58f2d068a3ca41ea82630ba6080c13081bf055a187c79c82df1c6a0b040bb8991032e01fc791871b08061e341f842c185ba004479d83491e4e06fc1a28f2904c60984069833f1e560ab430f8f3906963cb408b8f2107aa174c02f82d51e4a1dd42008403261a096479141bf85ba004479d83491e4e019408b8f2106963cb41a28f2907aa0cfc79585d30406022c1308103005e1da490287530f3a47ca008c2dd00223cac19c833b1e523c9c0df87690582185c82742c1837e1da416e80111e560cec79383391e52098c236898c837f045c79082dd00223cac19e8f2d06723ca41ea833b1e4e098c1018261020600bc8fd875305de06fc33a877e80230b0479880111e4e0b7401782b722dd0b060088f27058238d403081171e420b741a38f2d06823ca41ea85d30406034c04582610206017c268873911aa1e040e782c90802100c9848f228593174c3ba82c90a190b0608b8f2105ba004479383471e5a0d0479483d51e5a06b479184030ba61dd41608f248023174c10181171e42022c01780111e6e134c1758e350c763cc497585d30a6918ee2e986230a6b523c73e42eb8406019408b8f21011609848f991ef0e7246bc1758f310c46008e31d802285d7080c08b8f210116098408d8119005e357c15291711e7214cc16bc4811e690a96398923b0c2e081601e8ec680230044268877a80230a9403285d304060b7408b8f210116046c08c8261005e006c6af87390f0246bc1028f2d05d638d40d68f23104a1a9479c82d722aa3c948b8801085d7080c03281171e42022c13091f30a763cc41758a50840b0d0c794826300461dea101c2dd01a6045c79082610042009c05e820503f2080c79b8f231e5a4bc40d683471e7638d4793853b1e622164175c4771c810b76013802100be037c74682eb1e7614d408b8f2103f21c1c013802100be037c07082dd1e4e09840168b310ad51c1e3838f31005e4baa383c2eb1e76009c010805f01be038416e8f27022e3c8404582610c46134407f8f2303f24d7c383463b802611a2175c0270042017c06f80e105d63cb416e8f2700ca045c790808b0236098401786f71e6e08143cd8f33099615d406587d30b5d0bae3b187570c761d6c08b8f2105ba3c9c08d8119005a357c1758617264e3cc42b5820304c2040c01783d516621e760df84c90eff15cc3bbc49d1e650bae017863b0eb6045c790808b04c2080c16e8f2700ca046408d80270042017c06f877f0e721ddc081802d05f23ca413188d507d60baa3cdc49d093216542c4477f8efe3cdc26593f51e651dfe6af853b1e621dfc2648f328eff1a8426c8c0a8ef714ec79847638c76098416e8f270eb6009c010805f01be1dfc3b6802d01fe49347918f2b08060d5c35186a10c2e413c2b5475b8042009c02f920e8c770084013805f241e3cec08b8f2104060b7479380650116098431d853523e647bc2368f310c461c1ea2484688c77185c79d81171e42080c16e8f2704c200b417c8f29166214d608c811709a6134479b85351e610b761d6811b023200b46af82bb05ba3cc431cc63b0da115ae17c8f2885bb0084013805f01be3ac4013802100be037c070811b023200b415d81171e42098416e450d9e7210c61618f2485bb357c16e8f3b09a2185c04586d10c5e3ce423c824d23e10cc60bf8e8c861703fc07d8f231c6a05fc23c807e8503008401380fb01bd098614082611e760cac762426185020c8c0108027005a017c06f82f91e520c94795830b04c23a12185c3750d410b7631c86d085030084793825d80be392a008cf2704be3cc4011876d0ee248148b9879f09a20cd4311817700ca11a4233800d00220a0412e8f36850305dc0d68f2303fe10c48f98f1f01da06747958f3505ba11d479c407981d2062c03c427f83321d1a12ec25d1e62019c0d68f2300d2017c07d827f1e6a390c2e884e50d460a0416b86af0d723c9479d8f2b09a20cac076830b0c460cc2185c1ad1e461ae479580ed0d5e3cec19584d105ae3c9435180fb00ce01a402f830b06633c9c9ea8f29011a0bf48d2430b835a3c8c35c8f2b01da1abc79d84d105ae3c94a47866910fd0a066f48f39050203ec13f8f350ba213949e48681069a1aea140c06901f6017c04380df064609fc79a81ad1e46390c12e8f3106920d147938f290c3e413c298828084ff03ec12e8f31035a3c8c034805f05be3ce4043847501be0b6479580ed04fe1bdc1a483451e5a3c9c79481fd0806187c827876d240a1d7c3be823524ce515213fcf391e623cec30d8f2b00d203ec02f808701be0c8c13f93d505820adc79483191e4a0bf458a427f9e723cc479d861b09a206b47918f2b01da3c9c322944f140e))) (q (ReplayFast.packedGroup 6 0x8d206ccf231c6a05fc06c80230182031c0368163a97a3c9a06cc11d00be494406c411d8056025c0438f331e7213241888f3081b33c8c71a8f2b01b23c9c37b8e3500420a0206ccfbb00471bdc796402186920d2c7938fbb1e59004601781631e62008c7908011099e132479b8f330b0a1272008c0231e42004478f826102060084013805f01b23cdc08e82e701be03fc93880fb1e463cac71a817f04c9047608e8f2702c63cc40088f1f04c20b740b4830b1e76188c1598f2d06863ca482787710f3e4fe44c58f3322a63cba0b4c11d1e4e036479b81631e62004478f8103017a174c79583f1067e0ce40b48f3b1e521d2c31182b08617047479380111e3e0984081834b068a3cb47948207073a497a16ec11d1e4e036479b80231e42004478f826102061614799808f05ba0c2c79d834b1e5a081c923430b85ba008c79080d91e6e16147998573023a3c9c0b18f3100223c7c13086230566124c796867506863ca216ec0d91e6e004478f8103017a174c79583f1067e0ce40b48f3b1e521d143d480231e42058c79885730b0a208c799411d823a0d1c164c3490df5047606c8f370eb6004478f8021004e017c9a88f2301be07ec07d8e3502fe036479b80231e42058c79880111e3e098408191bd0e6a023c2398f331e5e16148a940d98592058c798810300223c7c9e6874d0f3e0364793820904c20b1408e8f2b08c2174c006870a8593036479380111e3e08240b18f3104c20e6c1628f2b0ba60b2c15f811d1c6a3c9401d807b0e4a0b2491d879f0c2e528a08ec2cd05963ce423c8e3481b3047479581631e62036479d862305ba1d6c18542dd80223c7c0818339067a3ca4796839d05ba4f32185c1631e62036479d862300223c7c104826102c9036608e8f2b00223c7c10482610206017c19f875b05ce1c2c06c839b073a3c8c9f18f2c85cf00b4046856a81b30474795833f0eb6004478f820904c2040c8de817f01b104760088f1f0412058c798811d1c6a06b47918e771c7d0b5e3118164823b174c0088f1f0412058c7988261005a0594311861f1e763ce408e808d29263ca208ec0111e3e098410480231e42047408191bd0e1605dc0bf93d707360e7479186eb1e5a102476e4165a6be512c234402382ca008c79d8021004e080e02f925082cb3cac2e980111e3e0804130808b00c60b5c39d87d702ca3c9c101839d1e5a008c79d86f71e6e004478f8201005e16bc2b985750eed0b5e0088f1f02ca3c9c101839d1e5a008c79d81631e62133c37b8f3684073cac10181651e4e058c79880111e3e0084013805f05ae3cb417389c101be03fc71a87ff1e450b9e79585d305cd0b5e10181651e4e004478f8021004e017c06f80fb01fe38d47dd8f228407174c0118f3b02ca3c9c0088f1f0402058c7988261020600bc1a583451e5a3ca41ce83d504061e74173402382ca3c9c0088f1f0402058c79882610c461344011830b1e56174c16b839d0a6a3cb2185c02302c63cc40b28f270c46004478f83391d7a3ca2011c75b02c63cc426881651e4e188c0088f1f0402022c03182610e721cec8d7879f00450b5e0b18f3109a2004478f820104c2022c0b28f270c4647620b2c02700be059407085d3248a3caa0b2c1b502ca0b5c0088f1f0402022c0b18f3104c20c2c79d82cd05963ce471a861b24690c2e04580111e3e080413081b502ca0b5c081802d069248cc15d42d782c63cc4008802d09a23cec1a482bb07121cb20b2c1b50022058c16b82cd02c90b5e16b83470eb6004478f820102c63cc40818021004e017c31991e71e72037c791830b01f61c6c71a874324710b5e16b8ec285cf004478f808b0402040c130870a85af06d40b180111e3e0084013805f0c9205941a480df01fe040407d8f231e5638d4140c17f0f9d0596173863f0d9604820b1c0111e3e018c1308d5f08da185c0b181651e4e18f431a8f3b1e720a04790808b04020b5c39c87d5058a3cac352869685af11b40b28f27056e1d6a140c11d023e18e20b2c2811c6a11b430b81650736004478f802f1abe0e743838f2d017a08240fd820102be3cdc7918f210812047408f93b11e52413c8e7871b00fe45c429782d71e711c1e0088f1f02ca0e74796826108da185c0b185350736017c38393071e551cb627d81208e0f004478f8165073a3cb41408e3508da185c13081030ba61c1c2048f2302fe4af49b1470788da09840b1861700223c7c0b2839d1e5a14d41cd805f07fd14d619e83431e563ca42e98b30850305940088f1f0e0e017c236816300223c7c0d68f2303f60a0430b833d056e0d0c7958f271e52174c75f416382c638d40b280111e3e14d4383cf2d073a18ee1658f268a6b058c71a8021004e017c07d80df06963ad20b1c1650736004478f802d00be058c9eb817f1daa3c8c79d88731e4e0e74796834b2779058e29a80c1018e11b430b80111e3e0984081807f02c645cc9b18f270c7a18d479d8f391daa0b5a29ac103018e00449638f1e8a1b3cb49e28f2887e3004478f8021004e017c97a81011e5a49141ce8f26859309848998f29011a48ea0b2c0111e3e0984017801b00be45bc30b81651c6a06b414080fb1e4602140fd82b702ee3b2c793416585923cac01784fb22de004478f810300be357c0b2852f1e6e08240b4917307e205dc0bf8f2301fe177427284df25e6) (q (ReplayFast.packedGroup 6 0x133c79980071e6d0ac605e806d1e4e0c9c2e9824d82ca0b5c102c61f00463cea003c0691c6a017c8ee800708e6397c1024007817a01b4793832700d238d42e988591e76008c1a2861f1e52413c3b891cf0f3e1c6c2328007278d075622d80bd00da3c9c19380691c6a174c78f81d50c2e093479d80230c92021c23c83f3099e3cdc06c85d505623cb497884091faa52e473d42b1873a52543b691cf22e61c6c3fd8003278d093605e806d1e4e0c9c2e9824c83ab02f40368f27064e174c0ea8f3b049b134416b41d59e3e02f40368f27064e01a471a805f0046187c23c887f0e66474c4148f331e6e03642ea81d51e52413c8e7871b269a081679784ad09bd07564ab9498817f081c78f839b049901b603683411e520d2479d80bd0ba601a471a82cd1e721a9415f8f2523fe02fc33a877d1e661c7c501934d1e5d01b6036805f23ba3ccc10281d51e610816036805f01be00ac0438f390c6a45ba0eac06d017a017c1028f3727aa037c794808700463cec33a82b1010e008c79d8f39017a01a471a84e51cbe075421842b1810e3ce479485d30d4647fc2184205817a01a471a801100be081423c84771e72008c79a8f3b05620ec40ff82091e463c7c0cc817485630cac20c84c9011e174c0348e3500c247cc8f784690656174c04780691c6a018439d87af26ba1de438d801100be0b0c792922b02ee0abc791833b1d5d0abe19585dd0e8e10041ab86a30d1e137424f848e840b1324047806d017a174c0348e35040a3ce40118f3b06560abc91d803b08610abe0348e350022017c1d8820b04123cb478f82af02ea1c6c0bb807e840b017c15840bf864a33da05ecf2b017a02fa101ceaf1e4502f616080bd010e017c30e861f1e763cc419f900e817b01a471a820300d601b403780bd1e4e3cc423c82cf1e4a097c01d807b0e361e548e782ad0192119a101c2031e76021c32480691c6a017c102846d1e4e191419a925301be3ca4168833d011a413c796876d240a473c3e9871b092601fc0bb82e71e3e4f5c103839d1daa0baa249c0691c6a120479a852f1daa233479b446d810e017c922446382ee05d2102c2c104063cec04380691c6a017c19a925301be3ca4168904f239e1c6c1028f3109a20fca102c0691c6a3b240348e35040a01ea1f9c4790e09080e0438202835b0cac8f940699bd20b4c16f8f3907e63cec043806901f6017c06f8f250c760b7c79c86a50646174c0d68f230c3a097c1569179240a0bf43be8f29104a0d0c79643f385be3ce4043806901f6017c06f85d3069a06b4791801106920d141a58f271e523cb420182d31e4a1dcc3ba876f07360e7478f819b02e90fc62978f3087ab07fc79143b18412082c1d8433b82fe39120b3c2bf1e4a1c8c3c0833b1e5a059c78f83ad07a9059e38d833b1e5a0afc79287230f021d0c10383d50736059a1ead1331e5203fc3a08f228677034c15f8f2501c2017c1d491331d563ca2185c03b01c201ea155c3270ba6004402f871f240a01fc155817727ae0e6c0ba42ed9e3e081c4ca422f88ee11f460841d580760cac2e9885900f63c9c38d806d2412017c19582ed10b23ca49ea8f2680473ce435780bf1e560c2c06982cd1e4e0b540ea8f3500461a820eac0fb1c6a3c94069833b1e461abc0ea83d5045e3cc21eac6310d4108be11786170d410c360cf81750a5a47d2117c25f064e174c008805f055a473c38d922b02fe3abc78f83ab1e5a07f40b241d583aa3cdc06c8a6880473ce43188f310c2e0c2c07d8e35017e3cac19d82cd1e4e0c9c79185d303160fcc03f93630e661c8c3af80c703aa1e041178f370806008a185cf390f863ce405f8f2b06763c8c2e986af00be0c9c16f82d51c6a3c9401d825f06163cd40c5931124560e6c38d8723239e1e0415683d507e2185c7968eab0e5e3ca2185c03b064e0cec79185d30d5e004427285c30ba23cdc0ea81ff06163c7c7dd8827061a3cb404581cf27da3c82185c6af00ca004402f8d5f033e05d418583a70a5a3ca4315872e845f0d4c1f5822e87e3062c8ef83eb26650f561a583451e5a3ca417f91de867711b479a85d30d5e0f542318f290e360fc47938349067511b607f927488c706b471a80ff0d5e00446af854707e601fc03d93d7006a00f401d92211e5e3c941d3860925ce509c27243f388fa11dc79780c11e610fc6008805f239e49641cd92211e3e0e74796834b08124b321eac1ad1c6a03fc357805f1abe02541a2949924da01bc00b8f31106a4f5c03f925d27a63ccc39783378c2e280c19b433b8c661a82185c08d0022017c29881751e6e0e6c0ea81ff240d030620d8310817f0b6c79c40bd86163c7c04385d31e56017c03882d110163cc423c80c1017a02fc926806d1e4e187c73c8e6708c50c2e0748f230ba63cac02f817727ae10343a342d19c6a174c795833f06760ce479d8f271e52187482787710f3e0b447988479110d0b4671a85d31e560cec793833f1e76187419c8f29209e1db43e9833d1e5a03a479182d1032e0b9e008805f02ea14ec1cd8f3710360fcc2b982dc85a303a479185d31e56017c78f840d05a205dc3a393d685a3174c795833b1e4e0cf4796833f1e76187405e82d08563021c06f42afa4120ac41578f28856309c41a382f8855f19d415882ae85bb461479042b185da10c2140c1ff27e509862e281698806) (ReplayFast.packedGroup 6 0x3cac035840100021c8439184090ebe1e04791835303f60fac4894001800a03840348e3500ee030c00080bc80d700240038f1f000a01ac05f80bc818700140038f1f017f07ec74640bd80263cac0038f1f00d23fcc71a406b800e3c7c00280e100d238d4046808b01863ca479088332371004e00480071e3e001407080691c6a03f479181fb23720e6c203800f011a022c584400f800e3c7c00280fd1e4607ec07080691c6a01847de4009800e3c7c00280e100d238d4796820700123cac07e8f2302fe058c7628009800a03840348e3500c2001c78f8f2d040e00248f9920523b6004c793839d037e003c3fd40138026001c78f8f2d040e01a471a8061000a038400487df0e36002c797806b006a00ec792806d84d2001406980cf019a01a471a80110576185c0198f7308363ccc1618f3123a63ce2035c013000e3c7c796820700d238d4030800501c20024008805f00d6468a005c0691c6a00f4036400980263cb40038f1f0002002c0048f2500da1c6c8e781bf057e3c9a036c00501c201a471a801100be01dc035c0ff040500260028e8d00d238d400480071e3e0014070817f1cb5004e79680050cc2004c0458f2100120e6c0038f1f000a01a471a801100be03fc79184031cae484a010c2fb061d004e1cd80071e3e081c00280e100d238d403087df23e61d648ed80071e3e081c00280691c6a004402f80ff02023c8c795923d08063c8472b8912801b03fc0024007800a04040038f310a6614e479a800d0e36001407080cf019a01a471a80111abe03fc791818b00fe48ac03b822f1e4a00d42359198801b096c0038f310a763cdc2998f351e560034793832700d238d400280e100c203fc79181ff0b8a0a0479985ab0ae645ea003cf2b001a3c9c19380210e361e548e7800700d60ab40098464800f008438d8f2b001a3c9c19380691c6a11dc79a806b0a62001c79b402180d238d4795800d1e4e001407080cf019a00446af80211e6e14dc2988f3508ee0c2c03d807f1e4a00f408e826f1c923cba010c327000a133c01081ff1d19008600280e104990036008805f001a0eb40ba400d9e56001406980691c6a357c0b6800d1e6214cc29c853b1e6a09cc79b82bb10e6185c31a8f3b1e72134c1958e8f0d4a1e9a006c177000a03840348e35001a1c6c9158f2505863a4403f400d82ee3cac00280e100d238d43ca8991057e4f4c7928f3324560cdc0b34007899e1e5400280e100d238d40308469001a03fc1ea87de800b00840038f3100de02f40368f27064e01a471a85d300c2017c0028023010e037c1a28f29011a02fc8f98b310e3e185c9a68ec6817f00140038f3100de017c011808701be0d2c0ea4005800e3cc403780691c6a02f40368f270ba6017c00281d5278a3ca40dc861722b23cbc01e80bf0f561c7c9028077040a496205fc0071e6206e430b916f082202fc7998f3b00be01bc00281d5278a3ca433a82611e7200846af848f093e138426f86b504c63cdc0ff915f1e45098e29d85d5295106e605f8f331e76001c798805f00de00140ea93c51e5219d40368f2704c6008405e83270022413c3b4877123f61ea43c882ef0d2a1a8c270849f092215cc0dc82dc800b02fc799808f000e3cc4010806f017a01b479383270ba6017c1528b31000a1432152c0bd00da3c9c19385d3017e3ccc04780691c6a0184010873b0f5e3cec9ae8779000e3cc4152805f0c2e45648b7822f1e5e104479a803d0a66468c78f817702fe0abc7914005804202f40368f27064e01a471a85d300c2004402f91ad23b200141cd839d2346118c78f4261817e3ccc79d80071e62008405e806d1e4e0c9c0348e350ba6018402f86a50c3a1cdc9b781d59e5a081c105899c817f001c798939b0c2e01b40038f31017a3cec05f8f2d00423c9c19380691c6a174c1598f1f0a6614ec79a8f370416075479c84811139075605f8f2d000e3cc401080bd0ba601b4793832705663c7c29c842300d238d46af9171023a4d8c3e98978823b004402f8177074e05d205fc0071e62008403780691c6a02f40368f270ba6017c9e28f292736185c501904f1d7e3cbc8e7803d0e364f1c23e8f350a6614bc78f82091e6d008675a81d51e6e02f40368f27064e174c0348e35017e00841768f2d000e3cc4037811d25e1075605e806d1e4e0c9c2e980691c6a02fc01082ed1e5a001c798806f00be134c2658f3b1e660d2c8ee4021817e3c7c0038f3100de02f40348e3500be3b5479d81d51e6e132c79991dd2736008434d91a91e45075600383f0817f001c798806f00d238d405e806d1e4e004402f8d5f017e05d41cd85390a6614ec79a8f3709a6132c79d8f330046047421191dd09020d147949259239e1c6c9e3934d006a3cbc8c083bb22b102fe06380071e6201a471a80bd00da3c9c2e981770a6614ec79a8f3709a63cec011811d09024bb41558f2d0eba065c1308f22800f02fc0638006817f01b4793806b017a0c9c0348e350ba6004402f870508ee3cd400381d5073602fc78f81750a6206641ea8f36817f001c0ea80bf1e5a01a471a80bd00da3c9c193806b0ba61c1423b8f3500be08240fd8f371e46397c0d79490840b0e6c008805f02ee057c75641d580d238d405e85d300da3c9c193806b07e6008c79d870508e63cbc8f68a031e6501ae3118204800f075403582b10992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e07f8012894319c425042ab821e0aaa215c42b27e9028ea6a80a28e0f084c987470590ca40da330c6610f111bae344947a8d6b0bec49a40098202002213fc20f04fd13ae2cf84ea847b159c11e46a586da50fa05cc5630171041e0e881068d2f1a0c802425d8b2625ca0f2c1e504b9085627794a4839b08540e6469581ea4092333c26b21990d76341835c808b018c0224661a8e61d8232fc3f7215905f60be8ea28c7f17ac80f463b8d0e3e12315c3872021109620d84250a49184e02c91988c23069c45145b5a3b6481471e93308b0b45f484b84de8b03052409c83508a6f10f42a594c487af101472341b5836a39ca1e7c561013d077634194c8836b06d41e78b90836b07741e68bd120720f345e886130c22294c0da8bb30a6e16045dd86890166532480c8ba8836b0f345e8861114a6184c2d181dd179e234c46b84f70b7a16245b5948d0dfa510c0da83ed16aa16141bf88170f160f5c2da85368c3704440c646138b02077426e45858dba1612308c1cf1c7516d617193b48b0709aca4941dd8a6e1a0c5c881dd1752532471d44a38152137a0eec583079e07745e1865b28723a920eec3cf0a6e077440b919d0b6907761e785370d0607745ce86110c2507763dd87b3086e128c255850f08be12240ee8bb327d6294a309c5370d060f3c3098ba928722f0c36a914d1c75184e36b859f0c250f3e2c08bbb0aaa155c1e78bd08c27212c29b461191a6235c3248655266a2f221e7c3cf13ad16062db85808c131a24a644607a7ba1b922e9c123218d17160bb84208b6b008c5e445af823a114a050c59d014116ae3b2872a8b0b3b045c845818b5616142c08b55288639ca2c0c5ab25221a3436e8581179e151c5c890390e263b022d5c6fd11ae234c2d58da90bbe004c94845ab8b3a24622c2c56517a116065b583d90b022dfa2c1c3cd17a1160646988d70ad7136c982930c84670a1c11945398abe177a29bcad507ba2daa29ac68706ca21a2286c12b0a1d029602e80a50545124e044806101c6529a248c25f0612039c020924e891f16fc478446da2ba1bd4437832088cf1b4ca5786d088cb17c417c446382320e2a218c59f0a3d108628d82ea85cf0b9c4878f3e88334cf429f44118bd21b4212cc0fd04b10fce1ed8ac687e33c6c98e43d58a82043c88b43bb80b6146c8bf8154876319fc3074341868e0aea19dc3df1475027e277937f0a3e016c2298421083614f42a0821d013e225219bc3db15f10cc61bf880c865b2f4c1ed8c7a864b052428d9028861705fc73242efa60a52c412442ed85da28e41ec8a3685db0f8c931406f80de48da002c4cd00090bae02d8f4d08a90b9e04c890f20160c2480d42dd868e4bf216bc02d006241cc225845485a3016c97342c1872e4f3a158c87b0562049c09589d4856328640928ba6855f4b0437e42ab8322488ca588174853711cc14d42a583e2014c0f7429ba6a64f4a12bc0cd01aa095a140c1151ded09c69b6829d00d509a614e91e484c7014c7c1425d81e202de02980b680ff0a74379807f27260e62001c0030c0e097432d86551a650976303825d1a6d09862da88f084bb17d43038d3a84b7199c99a424d843e1e22119d36d0c2108be34182911dd908161b094d8840747f41cc41d5887a17e20dfc44902c106e62f7846b0c7d06b6344832082cf0fd4986416387b2320209bd0a90b8e1afc7a8411d805e007c0a740d981b2049c0948a5481b32aa40928baa819f08648c240c98d061a2427040c3865a2cc205fc4ef296502f62b1937e80ff1114226851d23c901b61c28137271101ae343861280d30f745b2405f853605341cc40238d0e0a4c71b401386964fa2008c0ed0359003e0ec9272801b0e7440787492929002e10b912a80130cfc3598378800f12cc9cb801f0931001620a93ca8007160444185831a0d00060048f27058a002c1cd80091e4e001c78f80691c6a0034791817f0002032400280e11e560cac19280031e763ca479880232266197c30b8f3326922852005c0091e4e001c78f80691c6a0034791817f00020014070801100be01ac795832b064a0ca40018f3b1e523cb4798802304e211e403f800b0e364ad4790400ba7da0bc48c2859712ed00260008005019e0972001c00106523cb41928f2906563cec1938f27075244ea000c00501fe000403480091e663c8c0078f31000e3c7c71a806d1e4e000c38d8743239e4e6c30b8e63100d00260038f1f00d21334265800880073c8c0368f27000e3c7c0348e3502fe00140098001001e3cc407080770016000c79791590c2e08cc9b1406d9d0a001c78f80691c6a05fc0358f2b0026001407080d300be48ac391878100da3ca43a08eab1e5901b6391878100d63cac0098001001e3cc400280e1226644ec31a8f3b1e721a94010835480d70404002401380020e6c0098f27000e3c7c00280691c6a03fc0808f230ffe3caa009c39b018e001c78f800501c201a471a82bf1e4a03fc791817f28c648aa007c0071e3e001403484d1099e03fc004cf3b01b23cda000c0011e4e00240038f1f000a034c0348e3500be003c0bf8f2307524ef2007c0c300023c9c009800f1e56001c78f800501c201a471a8061234600d4001803d0076475c7978f25073601b2009c08d24223ca2000c0071e3e00140348e35066200240038f1f000a03840348e350026) (ReplayFast.packedGroup 6 0x275209bc537220633a2041c0170f120fdc1fc8083129a0bbc1b183dd161a1a0c07a869723960c72041d44d0b4e1a6427480831a0a122c5bf85770c921f2c9ce87f51611020e274843d0f120fdca2685a70d32211c0418649273a0bd409b848b0bca15dc86987c905ca2b7c1bf86dd0ff104de9ce83dd162d020e00b878907ee0fe434c884716fe256c60186dd0a6e4d9c6794015802e2d5400a894f19b633bc675864d0db614dc2b58ce8802b2d540418ce319ce3384245864d0db6005494886f919ba169c1e58965026d005600b8ce30bca122c4a4894d129610043468a552216126c21a843f0fe61fdc3f287eb0f6e4e94313862904be1864276801505de1e7c068837708c2133c253857b036e2a4493b90cf0dee43da30cc7bf1005020e27480831a0a340c2f28b7f0c921ef43468619108e4e746038b1b06fe34d4a0d47bd8bca122c401910b0b4e1fcca218c0706fe1b7c3fc4083810619243268cff0f7a1a349ce8a1e8f7b122c21e910b0fe61ef41e5845f0aa6281a041c4e916fe10f467f85e30db6020c29b837f19e6059c60149b587962592493c7c502c61f1433b89b5138213a4534944d0b4e0f6464489270916432c2bb86490f9619843fa868328362bea584d41b163529a621e83d9191a3224643881b0c9a46fc7d08a5589164de24dac9b50f8b19dc6208c3b187a312421e84e9188a122c3e28c430d32513453485a708be46442bb47c58c9a2dfa3dfc7f90b4e0dfca218bfc8f73122c21e84e916fe1924376854708be1efc3dc87f50f8a442c85985768cef295433b8ccf19b230e466b8cd5199a334427485e50cae0f641ed8c7d170a0ed45fd86dd06623aa2012c37f004919de5848cdb19c6339466f8ce70cae179459e868d0ced2cf694884dc8cef122c33b8ce496132c2459e83d916d6322a5bfc48b087a2dfa5b5c3db07862e4a59ecb0916d610f459e8cef19da195ca2283d907b61f8c6408b8910020ed45ff86dd0a6e33a45c8c5b716612cf65848b6b07b22e441ee83db07be2cf41e1875a967b10f459e848b16fd2cf600b895b1a0a2c5c0da8a9b0db20ed460186dd0a6e33cc59e92ff225a034410c948c972310f46448c8d0916195c5bfd3792166432a5b5c3d9190a2d561ed83c317192cf600b859d0dea092c46b82a5282a4c149d5840e96634cac37c4b09988a310461e8c471892122c21e84e90cae4de485f868d14d12be6245868f0bce19da56ac3d9191529ee7ee8ea494d34a447d84a55879a294e1e488f294a331046248bd7187e1b7429b4a3b87b62e3251ccc4707ba2c6250fc3dd1629285650a8a1987ba0f6457d4a1595ce0f8c61249cd939a30e2502c9c1187527664da8c4093af0f7458549d587ba2c3a4e6c3d918f927061ec8c7e936b0f6464249b1a23a44542ba904a933b339c87c8cfc9333005c2d9886b00261ffa4cad39f25165102404c8090d4d26462d985de931b16442a3841893170fbc57349878b7a14fa119c0170465240694f81f48863110421847139d82197438948b5853a0c8200bc901002e0f0c45a49838b8e42cc353497982962444367949c92e700fc386415f82be082ca02495792ae0e620bcc17f02f234fa4abc6cf0c49254e0a5949c926b164c9c646078ca2181a491c6872991246614789108c0f1b6c3478606922702cc0d649019246005c1ec8900921f1a0c9bd48f58bc6192c2fc48d7848e44c246ac05b211d0cee1ee833a91a70d14a3b48d186861cb2466c3eb14d50aa634284470b3e0aa2453c6910d4d149e2d0852691470ff4a5842ef85de4c1437d489fa4220c6a44ec0931a01221e1ed8aea91071154228887b8d0a530a434c54129721b3c43446538916194a437d1350a4921a68508e9890b304d429148438da213fc27e803280271bf400985de906b1b6c7ed47499ece0f843a4477d844e29f22dac3df07b6295a100c39d23be0ca42da877c820f041c95887d283f320d40fc82011ffd20d681d8ff6906720cc80481f91ff920ce10081fb208120b62e884dc905305ec249482381a2139240dc64d0db6346a409cedf26d64152407c54f0a962c42403c0011f960c047e847ff8b661be23fdc0d9136a04ac4ec45118a2200023f6cb3d1686192c59b47df843605d23eac6fb26161bf23e9c03901d2061403b47cf82021392142c6cf09e613d4142891083ab10f47bd81d48f8702cc344902e8f5f0a4c03547ab8c9e178c7d647a787f64cfa0e5c7a7039642d45d147a7939a27442a489ce8397155c2a68b86823f072c75d811f005e53323cec21903911e46335874e8f1b20e48f091d4817b13bc05e8563017204d420d851e8f1719a4330477f842252c23bdc01928fd1dde14983690eeb420434ac695064116e62dc88f48ee7060472a477181220c62090c17102411dbe8b794b8885345f421485408ecb0174953435385060a44019423581da0d4ca4282348ec745fc450476189de4e823aec75d29ba049c0928bac8ebb287c4db812b13b51d6e75b90ec8eb33ed49d790068eaf4cdc8c781c48ea708b41128a72883313dc2de84190e2d1d3665f83d918d91d261f48a808e8b0a4c4c34739a28e161a39bc4f70b7a1c5c37e86d1042e4cda399c73328811cd665f83e117891cce298933d273d1cc661783e514e91cb636486cf26f91c964c183db07d229ea385c3db176d04d609a81430065)) (q (ReplayFast.packedGroup 6 0x1f8600b92168fbf005c7b947cb802e47f23e4c017216d1f1600b945a8f7f005c8f247bd802e46023dcc0172259112e00b844a8f6f005ca1e479b802e4f9a3ccc01727891d6e00b887c8eaf005c3cc4733802e4d6a11dc017047519de00b91888b1f005c9a84569802e4bc206fc01701bd00ce00b803288cf005c89a43af953e0fa45ca430d8d0619820dbd42304f606da130c3e5153509461288a7f07d62bea040c02514fe0fa45b8402587c20f945224015804a020400a82610da60c342ca84f70b7a1bf4a2686770b1e10ac7b2849908ce1c9c2a2802f0ad20ebc3ef430d804a020418680148cef085c0e284ff0ead129e2d994252236162a012c261079a020413080150b2e00946978a1884c3005404082610b2a1a049bd80250ad60054130859501021a04313937b07e60092186c5bd0ced0986040801504c2129c27b85bd0dfa51341fc83770de21d5c2c7879b228e3d940178727061a151233bd44d06ed129e1308081002a165c27b85bd27d65134a2181c311e23d94a208727033e05d2130c02504c20ed2236cf650b1d0ed61ec83df14fd0dde399841884c3098450c802484c3005404082610b2e1a0c37a86c70b7a4fac4788f6518320aba130c081004a005413080db14310bd600b86fd07fa259a130c01710d616cc363826112cd020604083cd14a60206012808108da0204012801505ea0f741ed8b190dd62e4a19dc2e3069a50b217ac0810676009400a83b505ea16f400b859506ee151c4b28419282252340558f6b07b624a21bbd44307ba0f6c1bb84a70dba2b7c3758b48894f0f741ed875b07be195c3718817094e15ac1f986890ced129e3f885950db21bac2538b170bca0cc4273858709122154346910a8eb72c443758b8a8cef02cc40b897b0fc61b042fd827b0f9e0c821dac017002a02042d9886b0cee0bd600a8081004a286437588f281030cec01282f501023394673875b19ba26d432b83db170e0ed45fe86dd0dc6207440f87150fba260a3adc08119ce339419d82f5002a16cc3db94430a8e2ff436e86570eb5020626e82f5004a02045b547b78b2216cc3b54081802a0bd419d802507b602043cfc3c31729020600b859110d6020432b85b328861af45fd86dd0eb71b8c40e871516611af632b8a7a85eb00944e0833b004a1af41ec8c7d191a46fc17a843f19051af60128ad5002a0cec01285b307b231f417a843d191251143f18801166119e600b948c8677009451d802507b20f0c64240818a8e0202012c025079a294c01243038b2215944cc4025802a0c0c012868128f62d741f38ae70c4e0fa45354025802a31041818025189230ec61c86790b661644a26944310f22652012cc490676009461c433b987610f419d8679987e3ec421f864d18861a6442a443f887a14dc35e86bf121617e219dc5b30b222664a2685471886206c62243039892310400a8c4709420cec21f83030c522f5a181cc3b12061b741818b5d07ce2b9c34483e914d602cc33c8eff187d19e600b85b30cef135ca4643038dd62b9c6228857060510fe19d8c49094230ec00a8c39087e18a62de9442887f31246208a5117ae16cc36e83630a8e02844c643639fba29ba19dc8f3184a005419d86eb06c50cee61d8c39076e310421e8c4909422f5c36e8fe51889058e2768a6a802b058c00a843f0c520cec00a843f02c618a434088ed07e518a657388cd0d0223b42bb426b87b62e520b1c015087e058c00b884905de034c9da80ad05f209ac34b462786d21866489942d04d615f617c949306861bea2bdc0b322da07cc244857c88c30f845c643f387ba0fca21fc43f079a11822bbc3e716b915ae1ed8f5a89db0fa45ae4461887e1b4c00a846107b228641ef83ef14fd11863698c25077a0f8c4c5443f802a10fc61d837787ba0f6c1ef8b0d170e0ddc548443f802a118421f846d189110fe250843f07ba0f6c1ef865716321d6c1bb8f588943310432b8c4688c3058c00a84a108c211b61ee83db07be2c6c5ca8377153d118600a816308c212841ee83db07be11b45878b8906ee2a4a236c3df07b60f7400a84e909da22e45638a45016611b47a18b8a88db005c23644ed876a1b6427483df07ba129c36e84ed162e179419888170dc60f1c4df44ed8dba0f7c34483ef227e2a6c54a85e50a960cc453744a795be0fbc52e44a19892005c61e84e912060f0c5ae83e707d22b9c53580b31e8630fc236c24b11ba03442dd948c88c30054620843f87ba0f6c1ef8b13171a2a5c1bbc6d907dd058e00a816306ed10d634480b3063d0df638a87e70d51058e50c868902c50dde00a8025984a0094344836387c62b9a17acc8b0cae32320dbc7cf1225058e1ec83df11e623b453f4025984a23cc47683bc802b00541e68025139904de00b9366804b009450240838d061282012c01513b200940b187b907b23222012cc3d0f72311200ac677002a333c66c8c39199a3344274808318fa06dc0128699289a211c66a8bfb0dba04dc324939d13ad04de2f287110fc2508c13d83db07ba2e1458586d90d060db42364025836e13a46688cd919a6178c32686db19aa04dc3468847004a2fea0dbc37f06fa2fec1da8b84826f1fe438887f30fc219e4a1182e305ca09ec3528b0a81070f6461c40158cee113c3e2892716aa005434c88470936020c66d8cef17fe1b7409b8649273a) (q (ReplayFast.packedGroup 6 0x2dae33f947d25de183a5aacf8f06392d2604386490c2a183c22687f48897021c32486150886112a05fc563017d2cf62f5876e963746348c1448387fa120a58cccbb0caa321258bc3e1190d273650289cc96272df41ed8c3096072c0c1ee8c30962319243408205010e228c46a4b0fa31a478a586c3e5135d2c2e1ef8a8694eb0fa453a4b0987ba30ba573ca230a96285a0e9c1d315ce0f841ec83b716cd2b9e1dc8c2f07b60edc5bd44a187b20f8c57941d38942196c32683b903a52b7e2c886f495ab13bc2a2448f89ee123a563c4670da12aee8a7933d221d2ade36b86d089e31b5c27886d0953f2a0c0194a9b8dae119c3fb4a978b0e1bc43684a9587b22d82176c2ed07ca0fac1ef8ae4949f014c190483b829a293a291c83b0a452a0ea50852089430ee41db84a115060f6453f44a18942021c3c5868311d51d8610a855f08a61d82549c6130a492a4602e906c95073df45bd4a7f96ba196c5b34a07843e037a250c3b90941195e1f48a8c8943281c32b865b0dc2322c1ec84a094f70f846454a6f87d22aea535c3e5196d294e5298a6987c229761ec8b6c94a730d41ed8b80802716dc0094a51971a0f6c6204a4f827600ca4ccc591133127064e08a4f07b629d2522c9d5150d265e1f0899694773bbc5d24a07876e281c50fc9b51789286e34f80de940f0edc5034a1985724fda503c65d0dc228ec2504a0587c20f645b340178272005a4eccb6707ba2b424e6c9cd185d275e7e08a8693ab0f941f48b7a939b0f6c5bd49c187be0fa45b349b587b631b24cacbc1131b0fa455b498b97d20f845a4494d929a2fa24b3ca1b1631256e1a693b292a32a641f48b8e929f10f47f2494d87ca29724a5c42f1293157c3b049278b422542485c865050918960a58865050a1892480c571251614fa43ac0b30b4607c23cfcc4907b20f6c3cf8c8c8e6716c4050457b8b3624fa2b5cbfd0aa6277a276c5a30af50fce3408671040a235200ac4ed10ea00541f940c1971e0f9c58a401590ea0304276801503ba15aa276c73314d613b443ac3c310e91cce060801503ba2b9c1f3873316b915de1f9857691ab136406f4875802a030450a81dd076920162de86fc8e671b5c2d0814b121e1bd4340892709de1494a2e89032125058e2b581628a4f1ccc18c40c181820f7c1f4852716b9200e35086fa81830304293856b14d5149e1e185268fab13bc401401380261be2293c0c107690dde2de837688170d641b380de876b0ef41da8c248693034c1a4826b810a0b8207ec0d322c1030606083cd01f9078620587d481fb005427781e1002a1684060852703e203f413581390dae1bd448184b189624faa293c015018203f413581a10472091c09c814b0292168436b91652592149c28f84410d1620dc00a86d70066037c3ea8273267e4432345c3f50a5721c43f34527802a030407e826b0dae052c1238139027e458c29341e1802a030407e826b09de168436b86f5098a02ac8b2880503c202440a58139027e147c29385c10cee1f9c37d833f081d149ea2186fd0a560fe495f44f58b6612c412e44b5a4fe4614241c5bb0df909ae2d086d70dea40cc135949d098a12d40f981f527d6091c11c929f277e1b448c6831581be1f9c99f426b8b421b5c37a826b09e213d42bc84c50a4e120c121831503dd15e648081f284d7130495740fd802a168436b86f50d160054485813f11aa030413584f110ea16f49f5944301fa1262135c01509de09aa18ad27f0af21bf2135c0151216235406085a1062a0d94135809e920749fca58918484d7005409c80c10b4209ac0f88409a4fe103a135c0c10772151c0608239048e005409c86d70f0a102406f865f267e0c64001827b0c26240c78d90a10bc209ac51d452b8a8a4f44295867900520e2a18ac015121603042d086d70dea02440f280a9062a1f9c207490b802a242c00a85a11cda00542d0894903e607d4a2e929e9293235406080150dae02bc22983b928b1249e0a5890b8b42217c9f548d58786030245cc5bb111b0fdc3dc4869911a1262111c223045708ac8d34701a8b2114a060c01511721c1406088f28aef15dc57340c1818222e400a85a10296285414783c70732417410c85bd277d002e157800b0df9030606088f2884b086c2a240fd829204e436b8f1b263a151440192bf01ba086c350870081830edc00a88b912160f1c0a585a10dae0a1429286ff124e151421280c122de4c9c31e806f00ae017402888d503ea0b8407e869f10d1249e945903092170edc48544a189423122485c0150b42052c46692c09207310462490db188909ae14a826b189108ee11d80df01ea4d2a478d1a1062a0b82476c217042251bc2609414919b085c82248b9831e005244ed46f055d21f681182ee90f32e34437c3e9152d005e00b886e90d3005c44e4859802e21a2421c0171085004e00b801290af005c42c40bd802e02f2309c0170c250a1600b82848fab005c3ea4353802e0d4a09ac0170269160600b85809037005c7d34325802e0c92134c01704d101fe00b807e8407005c1014271802e09c216bc01705ad0a0600b828086a3005c1a84803802e43aa12dc01704b50bbe00b82ee9003005c72447f9802e49423fbc01724851fd600b936c8e07005c38147f3802e52623f5c01715050d6e00b835a8fcf005c98247e5802e479a124c0170491) (ReplayFast.packedGroup 6 0x2564573464d8cc20f741ed8ac08b97123c27b81c32029051e1e384a90732051c14083d489531b3c1c29116888720044ec441f883e0f8c1ec8ada883f2f541ee8adc876323ac35a909b15890c3657e83dd18510aa637080870c920c3415483b10006107c56186dd09521a1c14594b522b60f1c36685eb085e110c9c4812310762a6c2a98e8689530c341d8841f0952194451c44a9962a0f74568441f861a0ec437080030552030404386490cba1954610841f0d0e0a2ca5a915b078e1b342f5842f145a4e242ad9139024620ec40b88b11a45107e1d8830d0cba195459d83dd0b950ec6254841f0552021c32483b1002912a6154841f061a12a41e18250883f0c3415484a9010e192420f864d076319fc14b87e107621b3484c464d8cb60c3432a82a909522ccc1ee8c688953030432484478d06250c147836922660c8417083c72341107e15483c305d90aa620f82a9002a2a7449182a9061a111c54c83e916d1111e154841f061a19242238b8f0c9a2e3433f8a9d290226343bb44478552107c22385a115e1111e3248a9d0eee0aa418689510c9a21ba154c41f061a196c32a82a916d22f0422384598b42239a223c65b0caa2f0432487770caa3f12154c6550cba196c20f830d0182192434a8d33184234e436e87450552345422c84470d0e0a4c9708615169210bc9308d2909161b9c1f08817198a1ecc254883c88b3156c8ca8a2c888f197432a830d08b10aa622382a88e8b0c3432a865d14de1a5620f830d0d2a195432d85a111ce2b4a34aca93061a1d1220fc30d0c922a7434a8775002a2da414983e91532107c1b289950ca229ea4cac30d162d107e343841e8eeb1a5454e877515e626524c6cb8f0c9a26345c64af38b3a2bc64738014932b00544c6c8e70b461a0c579444b8b22112a43ccb5506351dd654e86830d2a0c3432489510c9a0da43ba88788d2b0c3432e86550d2a2f2c1ed85ca8d2b195432d8a9d061a265434a859d11ce2f0432d830d010e0da426d83e116321f9c90646958e8a1a0c32a865b0d2a2f023a2c683131a1a561b4874505261a524c6c6550cb626324caca9d0d06195432d830d0c9226545788bc106d20a4c20fc913083e0c82578c68315e21b541f78af386d20a4ca6584de95e3195432d830d15a70f6c6344995861a265454e86490eef1a0c3bb477585261dd254eca930aed2a6654c865115392b462e5865118852b0e0608c010ca2301254dcce10ca23392549c30d0caa2bcc56949958caa196c4ca40f181e20c723eac7d509bd0a36146846694831a249914a3796ae228e1ed8be68fab03d418e47038dae1f522dfd1a105c1027624582e5013a3da22c6c4ef0b26161c2c684f10b7e4cda186c30d00461c0c4518a148e07228c381865d146512d625a81c10b660aba519ca3307b20f8c57b4a33960e0f7461a48a38786228a43dc29710f5287ea2c8450914715dc381865d12cd1c0e18680870e051d363a683dd07be0f6c519474d8e9a2b0c1f48a368e9b0fac1f38a408cc32d141f38ada861b005432e865b0cc20c3450f83c30e990c3604386490619198600a865d0cb6228c3308b3507864f82330c8a30182021c32486610f12513488186810b820f0c84e83fe8ca704a432947358cba1cd253fd19b07c62c2250cc65b0029228e4518014942f156c2a78a169147196c4008ad107ba29fa400c3db07ce2bc23f5d17308651ce61ec8b7a8b9731cc32a8c4688971b2c2d987388887172c505441f815e4b721d6cf7505c108762218eb883a708741d940c18896074c1d6841f0181112e0e983ad083e13bc04386490cfe4b2c9708ff9006649f43f58a92883f13bc36a80870c9217a431591e314310eb61d68801018303041db8b68875b20040e980c10dc2021c32488a30d3a206c588844b01be0edc1dc83ad05262e2456943ad81f60eb420f8883877e15c2400c1d30daa021c32485e90572408401191e327ee2e1484188830772002454843a987520b82060c1d3010e2dac06084ef1536113422287bd112a1fd493e851714022dac1dc8b8a8fd7145c47340c196d60304986929109060fec350844b810e136c3f540c19536074c5b5838d10020efc22582930181112e370857103a619242258b9325ba015c5ce4b939726074a5cec1d30c92030418f832106b209e2225c44308962e5627d927c97271a1c060444b8d0a112a400ca9b16d6074c36a86e1010e192433f88a30d3a2c447fc881b01be45fc07d83bf0ae2107c1d683a710010eb61d682e095372a6c1dc81d30d0e2dac5c5c38d15e62e2632a8fb29537074c32486150c1a1b342f58087170a05c48a283f5052623aa549c0870c9219fc451908128fa41ac40d86cd0bd61fd435d916f02e23a5c37b91448d3b0fec34e86fa94332a6c8418a1915252a6e2228a9a96d7074c01183b911d52da65b486512079279e1ed89e68553168432486850552527c09c8b6a96d32f2c32a8b9295a72b4c1ee8b6895e70f9c1ed8af292cf259c56bcad707ba2db2512ca251a32156450e496787ce51a2060c9670ca219740604967971219544b34b8988b22f2a5c2c299050e00ca08ac115245122d634388b496ff17ac2f6883a95271b5404386490c1a1bcc5494a9b8bd2113454d4269907609a25b5c64925c21b54043860d0d962a4a20fc67f083e2cf42a0947d08362daa5b8c3211485)))) (q (q (ReplayFast.packedGroup 6 0x31400a9139102e1eec375930d0b2223441cc81231186143c21b8d0e8dd7140422786e104aa1ddc2b89079086e2562285c28f0d060da419086d907de449425141278e62049c1f08738824f088c15486dd0e621b8c40b87bb139a1ed454389fb024e143c2858ca9190a10dc3758c928f6b0a1465d828f0db221b465f8369121e036c48985971966321464987b5195121b6417833b0912324c9f5886c8ea71b743a9493186c62c9c63e4753964e0052398c2230dba0aa437188170fc619f67d280148447088c18682230d6e2a7411182a90cfa005439883d918ad1cc689c88170fe21b7468d8a8107b228e233ec28f0dba32742f286e3102e1f8c3f89445085e19f2111ca9d04460bb415486dd04461b8c40b87e3101e10bca228a7e84471d4c398822305521b74371881f0fba205c3f1880f12c610bc55047538552088c36e86e306fb205c3f19445085e252440787530029088e15486dd0dc6207438a828506fa32ec1118901298e32fa111c6dd0dc6088c40f87dd19661ddc2e64223926227ec14782fb0db216844888c850b56324c559822286fb0aa437188170fc651142178949101e1fc49b2881f0fba207414286d915260ed44d2911312de167c344837d226e2ace96c84468cfb19f4558cc8f222631fa497d1130e9124b62e080de914f0f6c6134223903e1f7440e8715102e1f8c889892f125a32fc45386a70d1a1a4c35592911966088c2e64a9d8dc20f4a32bc65717012a6e3368446947750a4343860f142b1b3450a40a7a15e244c05382c504be432243dca3b07c221ec5c34a81a1ca179468d8a4984f610bc33e4a359fe23c5c0c2908a942b42643f04a0d8cda42024d7c3e507c628d24cfc3e107ca28fa4a9c42f101f242c4a9460787ca0f8c4cf428d852e0a3219dc8350676181a3e4d37710822dfc0ae405fa86609c403586cd00bd09a6a14868725c20a2c30a844d04d11dde4078f5d149232ca383c66d0eed14562f48b3c887f152c21f42d780520b5a146c7c910ca0a3208ac5150229144e07f8706843b17ac10e44eb89e613aa192c51306491246193849085d319b4174429b807a0a6a16bc01d05ad0cce0768e5285670ccc159493f81fe283225ac4b523d101fea14807e84e350a4138487b8bca5114a119113164e10bc13d867d172d21b62458ca88cfb10d433e916c901f2a1c4d7822d156112d6901880f0aaa2c92142c3c70dc221b425a82850a8e0bb449388fb061a0f8c1ee854b18590a161db886d083e1b7443684b5127e0aa45458285061a2854a558a7f052e21ec7b784dc850b0edc382814b050a107ca4e86dd085e346c53f82970f9112d643684b5127e258c50bc9bf07c627de4fb85530a9e27d24fbc9f70ab631fa49fc86d05d912d643682a9151612d413d829721b629fa25ac86d05da258c186859d05520edc20f86dd0dc6205c3dd893f14fe19942f4887b214e10bc28781230732424c1c284b4927f17d454d430d861a23fe1f188fe92331994841486d8dc224fc48c8965127e0edc1478023153a21b4659802317e227ec8a8881f0fba207438a86dd197a24b449782fb0552005450b8cbf0e33229c38c86a70d5617340ff90f290db2a7448c886d127e0a3c01182a9002a285c75282a90fc650e45409113036e323a54ec93f00460aa41ec86e9103e1f7454e82a907b21ba440f87dd102e1f8c48c886d127e0a3c4f782a9288a008c00a8a17036e28e248cc86d127e0a3c38289190b56285c26e4aa187b227bca228a9d98c64dc44f6486d934a29e40118731127e0edc14782a9076a156c3a98a931532454436e8817103a207c68d87f10fba10e49b2896f0d120df450b913686fb1c542ad82fb114e1c641be86ab0b9a07fc34980ed044e21b48d34753934a156c1f283d90ea6391c53949e58ab6005249fc9e5051e285c1db859d0b6e24fc44e49e5831e1adc54e8553134b27941f283d913492a7635b80230e620aa43748a9b102d269e4d383eb1379296e52d83eb15b927be1ec8c6526e227ba54dd43900292a665ea83df14b527964d383df13c92a4e54283df18591f2643287c895172a2c58283dd18652a2e1f183d915e921ee332887a950331641ec8ca092df25bc61383df150129e653c8a8998660f7c5454a178cd2285a53cc3e507b229e24b7c3e507b229b2480c683290102b634480ad12dd1c5e2ca84f70b7a240438b4a7b8ae245a2537c0b113b30c844ec831e94d710d448989d986b20be22d5c6cf07262762053c49f05f6073c0598f8d008216ac053445780b6115a50bc68306d23804373458fa89a0fdc2c74a0f8552282450b854f0ab617947d68a0e94c713e42a24a39887610e46254a2d86a22b1a512c54f0ab628722f7c5ef214127662758383107606fc3e549d78aaa156ca5f49d58fce1bea4cac24b0b3a44f49574887910e263656583dd16c1221e1f3888691d725e44758a25233e39fa4bccaa907ca328a276c42f09d9233e2d081ee8e63233c398495995420f9464948eb94d62aca467c3d916150a8604c84aa828b0514a13428d829625e4a4e82a1051922c699c840e913f4c34467929090df3b941f48a88907b086c37e48019e3a2df239cc73916cd1dd61ed83e1186108be057822e875b0da4341894322660a3c1d6474593aa275a373c89f05c11a5600e8283270912862508b028cc32fcc1f28a628cab) (ReplayFast.packedGroup 6 0x173435385c70d5607fca2386932381010e12880431412094413089fd0086151c13183e5136509861b780430ab60944130826886df0944021855306de156c671436f8086156c1288547124e06d41f0826984a23222131c927243109461318251008609a44f0854f13bd09a6128826313ba09a41f289a284d3098c128804313ba151c49389c684c7098c021855b04a22532131c0430ab609442b580430a8e09442ad8927131509461318251142e010a128c25104c6010c13486070a8e249c1f183e1137109a61318251137a010c2a383e71396249c4d3425184c6010c2a3855b0ab209a41ec909f07c209443128b5c84d3010c2ad826315f60f74612426380861b841b783b504c609a41f286ac883f28945054269808627dc131c5f906de010c2a3841f088e0a743e4826912ae0b6c13188b4888f107c1da836f0dba0aa422386e5102e1f8c4a4842f288a2c32223c41f076a1b741548446883f0ed41b78043083e0f944d6855513510ed6021855b06de0ed22fcc5f906de246c1f283e1134117e6021855b06de020229bc949085e51144cb44a987ca29321becb7915090dbe1b786d906fa142c1be86dd05521b9440b87e30086151c1b789270db200548a08a0e86fb010c2a3836f124e257a1b7c04306fa12a41b78537032a273a29bc3e106f914064e7854b13a10dbe36e86d70a020f841b789d30a171a1c892436f85520dba280c3e120ae2742254c0430ab623ca1bec37d0e11111e1b789fa883f27e42aa89f486fb010c2a9837d071b25745ba437d808615642ad86d706fa1a1c8928c8286fb279402140c586f603121b7c94b1fc90cee2d188e685ff15c488b42978b662cc2142c14902721fd20a3c68301a60dbc396831a80db2e8c1b18b98808701b40a38bf514ca01b40a3804317ea1b8414b8285183e0bfc2238ae085ff1b6c61182a90dd2207438a88170fc6306c43b88f504f610bc4078c0d06c63024570828da80e244a021c06d028e2fd4370804315c2008c54d83d2808701b40a38bf518362b84036814717ea29941b4806d028e0aa414b8285051e0a3460f8913182e1b6c60485370086254c606429780da4f640a3c06d052e051c1be429780da0bfc14b8285028e0aa419d8bf317ee3b7c40e8715298d0df64d78a5a86771ba440e871507ca1984a638a6685ff0a5c142806d028e0aa454d8a990dd20bfc40b87e307ca297c33e8a6085ff01b40a3829715320a1454d82a907ca0df4530429780da051c4cf8e8b168d051e14b8a9d0a02051a14bc06d153a051c20f828d8db2036a0a3c06d083e0bfc146806d153a0a1415486e1051e051c14b83d917c22f6c5ef8be317ce10fc19d8bd8852f2fdc5f986db10260a5c171843485ff01b420f850b15390a5e5f78bed17e214dc5f5428d80da2a74154880f085e0a343748817103e1f8c3ee944517e2278c9b88c14814f2d1c1ed8bd480db0a5c14282ff00da029c44f82a90dba1b8c40f87dd13dd0bfe0368a8900da2a2c053806d19921b74370829705fe111c65e42ff850a330c14782a90dc6205c3f188f5085e203c6508363192a256c489429780da06d4036921484470cac11540a780da029c54541519a42342c3d58ce2824f2c6c0a840a7814e01b453c40a7814e0da415486dd00da1b840938223050a0a3c48983d9052e31646358363189d0a5e407842f18d6010c6384223814e01b490c40a780da29e403680a7050a3d8a053c06d0dc2049c65e836905521b7437188170fc6330c2f18a9d051e244c64a8fdd0bf2254c650406d814e01b417640a78552088c0538a9d071a0bfc142806d0a020f9434386dd0dc6207438a8297296a456c366842f2712048c4758e870c7d0a5e34388530dc6207438a88170f760a5c37085710d1e12a416d806b116a1b3428a9389021e014c3fa468f92f218fea638aa6871b0bfc0538a9d05521b74111828500da0e34280c285113d0e3634386e3103a1c5440b87bb0dc20e34a5a915b0d9a10bc9c481231d0e1ada1c6c297071a15c4254806b0d961b349c4863f07a912a63438853085e143c091938905b612a445a84a180ae01ba17fc0a70d0e2a74429829700be113422287bf0a3a4dea111c06d153a029c1428a9b05d903663fd80d9143901b615480a7044601b454e828505fe1b74371881f0fba227c1f183d913764dc457742ff8dc2111a036c2a90dba088c371881d0e2a205c0538a9d050a0a3403682a90dba28cc18684a10bce1a3c41788130d52122417f93eb15ca2bfc274833080db0a3414b86dd0dc6207438a88170fe21eec3708a3b028e0e3416d806d0d0e0a3445a88bb015e0b8c138842f272a117c9978caf20aa32aa0a3c28d0ae20a5c0a38a3a888f1a1c14b8a3b051a1b548928571028f0b6c036868710a60a3414b88b5122602bc138907308a2106c0a3438d9946531c64f4223814e19b433f838d2272205c3dd8223052e456c67d842f0d9a43041cc438d814e1b84093838d04460a3447f438d814e19fc3368223052e0a3467d892b1429088e37080a70762049e336829314760f4a053c0a70e6229fa062c37f16b5029e0628127050a1cc4111850105521b8433980a7113e15c412a87772115029e0938285018a227c0938285018a1b84339828f071a088c28082a90ae2029c26e40c5824e0a3c34183690642250c14286d90e62088c48784470a16)) (q (ReplayFast.packedGroup 6 0x3cc18d46858986276221bc6851a3e10dc21d8d128d0b10e421d8d0c88db14bc2364227957e0f946654225844e089465c4229944e08a44ff445f88be197432d8a288cfb0f644f9466381a6195a06ec0dd01a20de2330c8c31559123e24780de8caf4df418c463fa63a150214dc0eb0535189668b84371a2117ee21c843b163916fe21c843b1a1116ae59b8659168515ae080930309c1156e2978f6504b914dea4585710b560e62287c759030a05fc7ce437da4f21e944bf837c8a071ab42a8855b155513b64df8b2b0aa2271225cc6cb0d9a17ac1cc916f07a912ae78b903521163e34829817f25c912a62d085a3089d129e9d78e88855b517c156832721f512463f388b088bf28c432c8a2a8833079418c43d780b611521dec4b9089d0d5e0758357245a01da129c0d301ba094a1dad431284500e601c803700010df63d28f1486df097c2488d7286a31a14991433b8b22129a18fc33f0d410c367bd88f485eb192c2f181d485db16dc17a429f8fea1ef444a429d9292280c997426389d242fa130c02f038909469db83510fed080e3418202848b244c21a833926f9080e1b482b90cd216fc19040a787b606d2012c261004a029c1ec83e1168907365ed8bdf17c210fc5ec4043969a2d4421f8b4a804b00945458025008629e20a0c5911321012e27b89868087010c1e3804b004a4862025c0250096167449d80bf808602062b3801280970094154804b1992010c8ca8ca1196a152c36e86e3103a1c540bb81cf126e24e440f87dd00ff1a9c2e685c70d56511c19581ff2381012e01286dd00860aa434191951942012c26a82a1192a32f4644854f06c5012e0128043232a328449d86dd055232d42a586e3102e1f8c0258c9501660cec4bd8cbd0d8213a4656848f0eae244c13d85fa80971b7401282a9008646546508cb50a961b8c40b87bb06c632f464488e7086e165c22f8cac804b010c1e383b100860f1c02580250552010c04080bf00fe042c36e83e107b22d845b68b650a960dba099c8c308be048c276407f80fe0bb4012833b028101fe021802500961b7415486e5102e1eec0a081cd067624cc09983bd0a9e01fa0e6c0bf06761ada0dbc09501220c7a0a0c08105da02040a0875314fd05060219195061a0206012804b0552010c04083c71265020636e8081078e2732099c29d0d120e640db86cd20cd01fe0918141026601fc28741b7853a50a41cc82030d9a0a7a0a2c5950831012e02183c7009504f61c1856a81031b9440b87f10fc606da025c3b1027a00942d18a01004a010c154804b0dba29147f2842f010203162b188c68097009402185a30096159ca74404b8096010c01282a90dba03140a241b78bca3f945249422818b1b7437288170fe203144e685e51fca2a04281880c828b1b9440b87e3232a06dc64e404b8762012c012833b0e0d04f6131894116b5012e09e82a90086009402586dd148a02064c78b27010104f61548043004a012c2b184ef0b3e147c21784d50dba0df452280810aaa346a025c6dd232a135402586e5102e04f46598ca91e8a327209ec7f10dc246fc540404b891e09a43ab891304f61b7437288170fc6508c4e64025808600940a2825105da159c122859d027a4d2c0f7804b03660734003932e871b198c35d4251828a0944521414580860f1c1c686dd028a0aa437288170fe2010c0128567076a0f5c1f283e10e9236b44cc8a4b0916008ca17886e87af00941c6868705410ed61c68687004a0a84383438d80860f1c36e814505521b9440b802500860ed4128838c876b1f8c8ca8536871b263c3a486dd0dca205c3f1885d132d09a63418095012209a2150c6d5224909a644c831c828b09841288145004a1b744c7874904d22914040854f0e0e195c7d0871284d3263c36e82a9129d094601280430ace1674a744145804a25242178043232a05141549105148a08be3439480804b0984128822f04d212a42aa802484d30944117837d0aaa0202131c3db1355094602183c7045e010c8ca82510dc21f6a128c22f0086465482f422f80860f1c1d88261045e094436e826305520f84254836f0e0e36b2131c269045f010c1e3822f04a20f8436e82a907ad08be1318043232a08ba131c25107c2010c8ca9139102e1fc43f186dd0552098c15086dd06c62812150c3b51735098e8ca887a84a3010c1e383b104a2098c38384dc84a3098c36e804302ee0aa40e79195071a0a7409e83990d9a0e0c371806b102e207440f842f0f461c543ee85f90f761ecc17d82a90956117c6488ca704a20a841ae44ab9936323c63f85c70b9a121c25581ff006e1c322f3d3eb1eca1c9a1c6c6dd05521b8c40a826300860e3406285f90c0e13a438885e700462c4a303cc2b16ed17e634386d528d509463038250871b46541c6426384c20ec436e8043055217e41318a45131e0d8c3a4426382ee1b74371881f0fba205c3dd87b30fc6073c17d8263126232cc6428c930c0f17342e38437095607fc4b98e7e8bf3010c8ca82698dba0aa4134456ba926234437d44478b3a239a117c2930cfe19b411792dc87af0f64534836f16c90ed636e8015164e2a521b7c3d727650a2606680d706f109c6144820280ff10bc138405f80fe50a414e805f2712425422687ca84d31b8c40b87e3010224bc3a2426395623272130c3c70085094649089251916) (q (ReplayFast.packedGroup 6 0x1b5456f416f8772036606c86d502de1684174416f852e036402f82a908b213ac16485f9146e008c11783db02de2f8a275c0251f2e0b2427586a488b3036436a859d05d351c4164c29700be193214bc0d90daa0a5c343931f004a0a5c34385350cbe0be48399058852f0a5c06c82c908b21372164c297004a1b7402f82a90dca207440f87150fba0b24174896707b60f9c7cc8aeb0a9614da174c0250592017c15486e100d22b5c4948982859319fc7cb866d040a0f2c1b982e924d22832150c05f07610a5e14b85470afa036436a8503004a0a84050859d0ad6138490680f50dee0b22281c2970a8e03643998024852f036436a850b05521b74371881d0e2a2e4414b448d87ce12321e4c3dd16c50a5e14b80d9004a0aa436e86e3102e1f1c3dd857d00be0f240c7824b0b3a0f9c28143c984961f1c3dd859d031e0f2214bc57d05521b74371881d0e2a017c14b896687932ed45cf8bab079206d22bec44701b10a162d0806b050a4e0a2bdc3db15d914de4c18f988a072cfc5908b2907922cb2275c65f05f112361ed8af488bb2b241ee8b5e879341dc2e988c280d301a456742b187d20f6c52c422f96ae2d2c5a981b515f22d3a07cc0f90641065619580ed03fe469a06cc3fb08da1a1c71c853500460d9422e913305c219b426e822f07f611b43438e3908ba0d94011853522660b8433683cb00be0aa436a8adf032a03641e488810dc6205c3dd82b107d2198455442b19756230c5da419580be0fec2368535004608bc1e582e30dc20ac45048835032a0fa42818950832b06545d342b180be11b401183fb0a6a0b8c34383cb045e1b5456f82a90dd2205c3dd848d036a20d41588ba711862ec2246c3db07d2251441a8a76845f0fec236868700460d9471c845d0a6a44cc170866d045e1372236c05f0e99107e3fe9300846b0ca4201823487f7017c47c43e5833e151205bc0f3016e034c17c43c9883e28942a98ce4878f02a477543b7a5360e0a1d6c59525f10e4e2e887c507f61bf21c2ca210916284a1c1c26f2649098e9f585bd04c50bd6496867885a315644f442c9849626543da941482df2f745ec871302de2f92163c2770af90a3e1fb933e84eb154c4f5425d8dba0dfc13a416f891620ba0a6c3f90389052e129840e80df1a0c3c5405f87920edc1e3805f07861b640a584f7282216f40a6825d072617bc368901110761c5c53d806f02de4afa12ec14b0786053412e85710e2109761e1814b029a16f4a088593272224d412e8759051e14dc42f414da61a425c10b92928297017c37583c30db20b2417a8383072617bc0a5875900460b9c16884dd0b461f0a0a5c05f0dd61b64277813b029a052c80882c714590e0e1e1805f05920bd43ac828f07320e0c3e586b709b90bd6334944d0f1217041ff80d3117e0812164c05f0786440c2db87590af62272138c05713b1017e1e482c900be1f2c2d186d90eb20a3c35b868910a6244c122801d006209c416d84f70fc20f5c3e142c98dd6017c3e588650296242c0df84eb0f7e0a3c36d42bba4d20b82155c4371339049e4cd8885123e22944b5884d12f9017e1db83c700be16f409393eb04c73d942e5412780be1e8c1db83c707920f0c386871105760aaa037c1750759017e37583c90f460a3c1db805f078e0f0c36c87db14761b0c2468127070a0e4c164817500de11b41f286ad0cfa0f6463a8c5318f2318462e89550c96098a037c38507060a3c40785a10af202a405791a100de12e456a83591259049e1e183c70fb60f2437586d9076e017c3d186c3051e28ec1cc891105ea11b409186ad0cfa0f9409383d912a91b0e06d889e897306f4170446d998227fc5fc8cc71932329461b8cb1197210f42f186df06fe13a42a686c2875b16f427b8711055e1bf42a2821708d90d0629882ae85eb0da425c42c98d06250c102872c8577017c1db83ac837b0aec1a082c8827b06f423c9482824f0bd43d2405f80be1e8c09382d505b604f425cc90f0d0607ac190413d879204f433942f587b231d462982f518b904f602f81270f460b6c39c88b4824f1e8c02f82db05aa0f1c36c813d097219b43418a4f024d12e61e4867300be1e8c09e82d5076e0f1c1e4934700d612e4155c89f0ae104f61db83930db213bc368813d121e0aac28c863f0edd04f609d814d0db20e4c27786d10f9250a43fa405f85aa017c3d18943027a0e62250d2d5253617ca17fd14b23561bea02fc2d505b60edc1e383c90f460e6402f889f070a1b34367867305fe50a445a84a100d5017e1e4805f0ce51fee2b889651cd51fde1ff88028fb70f243e5c6eb07860b9a3e4c3c90ce51b6e1e186da8eb30f0c3ac47a58f4a33023dad27f230a086437f47a5998e326417a8ca48f470f0c1e487598dd61b6a3a4d20b0df90a060198281021e14fa0bac175241652c239cc1eb14011cc62888fb685870df400a42bd857a0b0c35d47278056115497b4713a38e2f7a388c5bd009620f4157470d8b260dda375c3c3076e0092116c65d0029089611286eb045a2ad2375c9ff044a2a3a287c59927422a0c95643e587b231ba173c2e707b20f7c54742e794fa0f9461b409b85ce05ec04d4229845226da253c50f094e39ba36dc6db128d013e26d804e8db70f741f18c368d83033426f46b7851e29aa356cccb07b231ea354c6310ce51a3e19f837881e7) (ReplayFast.packedGroup 6 0xd402194c90bea0fdc1fc806d002a275c34586770dd202ac40b818d0fe204e448193eb10aa1224346910b05d101b62d1813f08b207bc26292a102c100d61588043006a1a241d0861903c201b201ac0a1056200d412181e50442054437e85a702aa1b7432641558b9201a20a8c2b1006a091c345403584460ac402183cb006a05542d183f9031a07c408884b1230900d615880430446168c05081510dea00d40aac0ab0d1500d62d18401039e1b840c681f1022201340aa80350ae2257c6ab8da1061636fa111c40f29621ab2036c0b30b461a2403641e58dc223ec1f381cd8a02154c2ac8ba2832b0f24566415f8cfa3862050c043056204342d980a0821b507c26b8678814316ec356920d0d1602ac7a7406d87964a7471c404380860ac41e5854700da17d42e9407f87b60b4413a8c5480db01b4037c3650496507c050920d028222e2036c24b014205042dd86ad241a0b247a74043808601bc374881d0e2a01b403f8401039a197c1ed837b0dd220543c386dd07460f9c2fa8c51120a313c172801480ff0f6c5c88c5080db010c03782b10dd2205c40e8715102a1e1c7ee807f07ce207c3ee87b30802073c08686dd06f60e8c0af806d07b60652036c5c70d561a9c2e6898900d9065640b87e30bea0654632415f8fc60f6c2fa819518ed04361f382b1039e228c1ed88e511c62f7c1158be480ff0f6c0c78b9118b501b60af807e80871ba440b87e30562010c0368365036a1794a11944504462d2c36e842f009209eca6482fb094a168436b88150f0e205c5af837f0662139c20b852503ca103c1f6825d073e043418341e583ca0b1c18c42238dd2205c3f181b50bea0656889801480db01bc3748815103e1f7402182b1232a53240368ad7094a1e1c40e87150802065436e82ef06fe0e8c1b18acf1372171c35586a70b9a057e269815f04450d8e03786e900da207438a881f0fba2b5c1ee82ef93062d920cacac107ba2d12036c18f008717d403786e9102e207438a82ef06c6010c36e806d0afa100440f87dd05f606545cb943b002906563d98fdd0b8e262435586a70b9a22f4269819486c70d8c5c88b9e86c73f745c88baa85df117437488171fba2632172c6e9103e1f7440e87150e3107361ed8bd882a3488c11881ee80df17d403782b103ba168428487850796005413181cd02a2151c04f41cd8b42163c26f80f503e207d409c890282a3193436e86e3102e1f8c0a883e70af2444c5744151836a444c22e406f85ca1a0c03782b10a121e141e586e10bea00544b281cd0dba1b8c40b87e30b7e0544a11827b1cc20bba0a8c6e112ca1b8c40b87bb0fc6054421d836328ca28420e6c5f5039a0f6c02142e58bea1b8415885090f0a0f2c00a89650ae216bc8d582e50cd2193436e86e3102e1f8c2df83e70bf651142bc45bf8fc606d42df9439172d0b962fa844f2232438c2fd8691147210ec1728d0a8b5f0dcc43e45098a120ac22bccb390f562c7a284c3730b5e4832281cb650a962d8221cc65b07bf17d400a42b180be0f7c158859f0dae45943a642b1887238ec2fa82b10ea625a221cce3b0bea10e43a9896088730ac42bc43df8bea017c21c83df0a0510e628483df855217f41f485fd07be08b413d84390dba2d122fec2a9045a09ec2fe82b10dba10e22fec2a9147e1b74116827b08731b9440b87e3087217f205bc0b713b11a9615c85f2845b017c47c826b045a10f22e9c9d7002915e65a283df147d08b61e5805f045a174c4b685590bde15e22e9c2a900be09ac00a86e91c76205c2f287e31f5a1424281c3db0a0501be424806e887b017c4e0422d8772017c35b86a504d610f42e9822d17891ade21e826b1431149e3db8526887b063c21e83cb00be1adc4b485530bdd1ade2bc855312c110f60c7805f04d6270402f86e9102e1eec35b83e907b625a421e8a6c8d6f25843dd843d0a111ab61b8835f0f0a037a352c3730d4a19a423686830d2e0f2c8d086e68d4b0dcc23686a50d2e0f2c89991a105c21abc42484db0fce1bfc2ea8e9a8d271a54a4945af89b61a2a290c521150616bc28f46918bea10e2034cf9900d1123e015848e89e700bc5ca4233803a08ca218c4f3086104de0498136864b04e4192458f8b1e1e2218bc31711e10d2619f83488d1f017c96446398dae18e2119c0290465098613084988cfb11cc707466583e207d4088927e859303d49cb82c9003649fa330c6a71a6515f62be8b9e84571ba4415881d103e1c543ee807f0d4e171c2e686930d2207fc115465f87b63132312c3db18a917be1f489708ba70f6c53a45bfa22621745c3457d977a10fc5d5457993420f7c4e44509948e0f7c5af443d887a14241b14439887200522b5c5bf0c4913ae78d893c84d70364011856a819b3dbc2f486d50cca0ae448c9021077e11348f18445019a1a3c13540d989d615ac49184eb0ad61a1c2be80d90dc2174c03586cb0bd606dc2bc888324f9174e275856b0d0e15f406c86d50dc241cc0db89d9015e220c228841b262e41cc1d388588b971b84955457d89d61674500856a8af31a1c03585ed0fea02bc4ec456b82de0a8229bc3d916e502de02980b68a1713bc2b188568a070fa453644eb82de0fea222c44d088a0a7a246c5a1003605242bc44598b423f82174c48d03690b26125859d28690a5e277937f1506047493e814e845f))))) (q (q (q (ReplayFast.packedGroup 6 0x26640a085b3049604dc0b084b3001504de09b81d10ffe1a7c2d986fd10d60cec10b823a849704dc2d987ff0d3e21ac37e85910b16085c11d81d183a216442d986fd02820ac4125858a8563074415886c70d9e061c19842b18b661bf40a094250497085c15741d1826e1ffc34f886b0b22120c3e2818f0102017c7a68499265d04de09b84d509621a843ff4137867616cc37e84b10ffe085c09b86a0838b356c0e1ce1d08e6384a0acc9c515b204a4595414d8eba0ac45524141829a0504125846c828305042d9859102b2034426b81d1067505660ac868b081d05662d9886b020219e20a0c5b30dfa4cbc0a0886b07ee16cc1fc823b0d1606a41e184d70896510c0ac83ed09e105667a68498829b056443581c502990706842907d08e63a9a0acc5910b6613dc2c3886b082207041ad83f7288608ec0ac83c30f8a112c0e188690dde1b5c20b43ed9e3612620e2c59107da45920a6c5910b6610440a68587093200bc0e280d10cf1053627f814d0df910462d98591284a162c27e914309310d6e1ad920c854b0a9457143c587b60e121d7c3e906710e1602f8339870a274c19c8e6907890ce61d7833913b609ac14984e687d719bc3a743c593420fac03589b8875f274c1c2c3490672276a1a8c3b900850d261a480430e110d261dc8708867327241ec83cd1395098608d802f062214f2117c543138618c441841d184c24cb2027c67f045e013a092d44311f102ee05d8e9f01da3b9a05dc0eb01d241ba027c66d268a013c04384db075e017c27a84e90822440c248404f882219fc26a8349024a42240278f13088e136c228805f075e1c1c05d8f89067206140c58fed06a244ba092c447009e049420884d5075e11441c2805f0cfe1b5428081d11cde4e8c0a941d19d4e048c0e884a71d763a4a092c4d5075e11441c2805f009e13a420883c502460614253908d088e3aec280903f024a14121e2c4470822140c7da805f075e13a41e2450389aa0ebc228838500be062c22388e70b32175c0a98ff08a032af4557848b154513d617683d2870b0e1451743c5878a054a228c4d504d60a4c36a867f224a11b21e2c5990a710ebe2b3867f075e0f14274801f0bd245bc76743c5a52a183a1d7c67f075e183426a84e90822177c2cc84510056136c2ce804f00be1d8c0d983c50d764bb498643af89d210442ef859d09aa166433f92dd009e17ac2f486050dda45bc1be805f07960efc01283ae809f13a426a84110cfe1b54027866d05a6183c84086cd00a24c5c2cc856d0bbd013e336804f24d24202274c67f0daa4572208c67f0daa457a1a0c059029d0ce6509946d136d0c5636a84108327064c19c42a58682307213cc431153d093e179902b130908fe127823f062903260f882a501ea0322026d1a10099052e13c814a806b13a401a826b05262b5a274c725006a09e456b4035978a00d41dc8a52806b00d452941558d3a055437d44e793720f744e4413389d204ca151c031003e0a8a141c5070505130e02f8625174513060bb805f039625941e685570aa2358a258c5b30ffe0d2c37e44af83220b021a7c0d3067e0d3a246c5d509bd032626080c9272d0cce41283330ef112262b9849c88c7017c0a74079807a01e222ec309083d10d62ed85d5129213bc25d853d0ed6239c28743518abe054a19cc10f07910be602f815285df1be497e86fa85cf363c37a414b852609aa085c9130b0650b2035c6d50d0e0a4c035949f05161a1437a406b84f201ac173810b02950b9e13c82ef0cde0b9a177c06b0bda19bc149802304f21a1c0858351036e0bbc0a58025110613ca0a5c5ed06ca14d494482f90796052a035c2930d0e1b540358339086911660bd841e886b1bd4261832086730d941fd82798d0e0a4c21a891306720b6c13c443998ea0f6c02f8bcc882f0f2c71c8f4d06a50ffe07491c287db16cc2cd86c70b121ffc37e821706961f121e4c51b24510a0e1418bc68137026c168c2d10e610e8e7ef8bc6825704ac56c43a18292119a178c2f124190e7e10f879885cb0d9414982e484af1c1412b439389061e9c06f437f8d9a4ae2136c26d08c50d8e01c8076869312645019016809b07d40f881110099062629881890df909c602e8270866f0cdc238847f1d3d0d0613e805f16b10cf615486e48437034c06883fe8313086c1a04187895e226a0bece6b03120cf40be81871ce90cf60c487731cb10cde83a84791d390cc649e849885d307d417481f282bb0cf437d40d982ba036218cc22d04e90c2e4058646860f00b400d82a285df1a1c3fa860114dd03c6078887885d3083412c42e5922609aa164c2c91d062dba090c389024104ae595812b14790b46000851106123f1a164c3d907b62e0a097c327025d0a0e5e9864b179909d62da8b6f07d229f212ec25d15b20f745b7425d87ce0cda115c8090b8d088e66583e117a5079613b80f2824313ec09041e1812a024418e416189060e4a0aac3fd11a902be057848c82a30064393413f812a1dc2086c26f006502ae3ba8800802f0a0c148801706a502862a58f111ca2140a036c0250087017c01ac4390562010c01a8609006a010c15894c900da130408684f50b763d3a036c2b1006a1b5c02187850b464be437085f500da090c12380a109de1bec37e8f550d1e24b4147867306910286158806d048e14aa036c2230562) (ReplayFast.packedGroup 6 0x2c602c856302da13bc34480c525b611240664059877202c402c80b7078200ac0788399284e13bc36b80fd0de61a249db852508a6015c15c8a9105d2036207ec05901e2509c990859f04061372058c0b10de61a241dc80f109de149401580590dae4edc05b845300ae0e64a1383c101b207d40f98e4d041a096432b40b181620b6c18d40b1836e016401588950c5e13bc36b862b01f21c0c16d805901e2509c19080b1213a119207cc17125120eca02cca41005603c4a1380b709de1b5c07c868301fa527444a8059003e42749be80f281fb02dc01586d70942225207cc0f1284e1372078c0b701e21a2434186f3013e157c26e40f181e202dc01584ef0dae22540a380f904e61a9207cc1470056225407e80f9019a02dc0a4814f0be6080c0158895016e17cc27786d70c5a25243e782e0829f03f40158895028e1b5c2f888e90edd052607e84ef0dae23a42a04147805603f436b88e9067503360db802b09de146c2a0841b22de13bc36b889504a21604066411d881a096207ed4c924ca03c600e805313b103661168eb2816f00ac34388950bd60a4c0db80b702e20a7c222861501b2014c16d94b681b300ac44a82930d0e06dc05b8171088a17ac14f8215270e283426e40b7805622542f685150abe03c49c380b7251218ec26e40b780561a1c44a80b70526036422680f90bfe0dfc37340d9805613bc18a829301e203649c48687036e0f0414283b91d6503c601588950a2a146450040b782da158c28a40598be60e0c00e81e480571b3407887af07820efc02c81dd0056034c078894909c900ae02c802b059e03c44a4872d285a02dc0549399063902de02c802b01e22524167872d285a137a015c0fd00b205241c38389070200ac9478033016e13bc36b814706b20d9c247811c828f051c8d086630109051e1d282e0823b01642d0802b016e0474a6483a5062d04761c4890303e1016607e838107120e1c0a7839500b20c6207ec0f1070213bca4e821e816f03c41c48387070213bc36b83bf05aa02dc02c8e71048a053a05bc2db05aa04fc1dc80fd01e2252405b814709bd02de1c083870ce611ac3de80b70ab602bc47c40fd81e2252407e82db05aa4e6427780fd01e2252436b8229063503f605c80f100560e241c383810d9a13bc2cf868925ee01647388033029e10b443a8495044903c61dc80f1070e0e2407e80910066106c05c838104ae06fc0ee811c837f0e2407e8091037e03c41c3803308821f7c366827109461632138c0f1070e0e2407e80910066106c01584ef044a233c1c088f884af06fc0788387071203f40488033088213720dfc0f1070e0e2407e80910066106c05c8441088a0e0427786d70abe166429080db0152138207ec0f100560e241c084ef01fa157c2dc9427053a23741df814e81fb03f41c3838904ae0e040df84dc84af0e1c1ae868307020e2407e81bf06d2199c18e4229a13a4df20dfc4ef0b3e1a2413c884113b2502c41081e081fb0e1c015851b0a2e07d42a38561070203f413d8293070209d41c080c11382436c71d40fd93b21a2418c40f180560e1c1c0805900b6017402b8271016e1bcc2b081f5063101662778689016206fc02c89d8816f007c00c84ef15061bcc2d082710a164e041ca80b680571b5c015855f0b3210d437a402b80561a0c52084e280570ee40158a412992095407e93750e5a1e6c078402b948200ac12b884909c500ae0158a41284e25242cc8a0111ed08961c480cf230e461207cd1a101f2021210fc3b911f106b61128228819b0efc066851b05f103361df80cd02e24e9c279801b1a62017c0a984fb07120c543478a4128b903361df805f02a6146c28e829707720334a2e821f05b246840d68a42843f0e2402f81530dae0a5c0b893a709f600bc1dc8027003600b414082b90766087c31682e10816290a27ec5bd15764f0a27ac5eb085913c602f8e6911f113a60da83db122d04a61ed838f110e04a41a444e780861952258c49127020cfe8ac833e892312c4248433f89de445c19f8540897f113c22a805703590cfe08c84fb005e006c19f9380896304748b7449187aa054a19fcab70bfe148a0aec33f02b912363bf874687ab13bc1ea44618efe514a228d0011d3a05ec7d5444b836a0aa4a1144479e022f1a20bc3ab10b51046a1d943687a7017c1e9434993e6017c208834913d910464f9805f06720f9c38485ef05ca26ea1c2c33907b627c21a0c9e707090cde1cb834083830cdc0e0407988fa01e207fc0ff091908ce016823287cb0f942b843ed82ee1fea156c25f05590d6e01d9226867713e431f411f8f3a047a066c02301990cc6801896480d70a4c035826a860712fc190428b851632141e18a508517017c23040838cda0a2c04194930c750ac6336828b0d0e01ac924813725123a6a125c3db028105be78c806905622efc18180431772092c149816e84970ac478c8bbf0606010c1258bb886070ee478c42b1879a3c62099c7bb0f8e04ca125c06b00d107462ee878e82830744633814102c3017c5b283e914e6058461682e500d108ee8b791590bd63dc20a0c05f16ca05040e88c6700be318c1dc823a83ab04a40ea423b96ca010c0a041d1879a30b40b0c05f07c22d920a0c3e1185904de1b687d48017002c02f85b3028204dc0928024826f0c0c02f800b02823aca005c1d110d6)) (q (ReplayFast.packedGroup 6 0x16dc02f80c10dd2151c009812482e31554261416d83be219a0a7c6c50daa1cf200ac0150665053600a83fe829300541ad4147802a470a0a1c0151fcd004600a8010827700549134139802a48ea09ac01504c9048600a8ff28237005439d40cb802a032a08cc01523e5045e00a91ac821b005441340f9849a5132079c21704321bf2078c6d3261a15942db9291268a0eac11740d980be3d1a066cc6100be1c2a016c02d0329031e5d783db18bd026602f860680ab034c3dc402d87ce15ea00fc01f060a0c246f5401f9b920c046e54007800e026200dc40f2585001e2d384cf0996007c29982fb2296001c02a819f003610ac11886fc8037025c063802d003600bc08c88430939031e0cf874880ab35c46f683011bed007e29990ef003e009c00d81030232046c08b904d1c2e0bec368918b21ae0c0417e8f7f214603d48fc92a30d1e4bb488481cf0c0244040dd91230eaa1c7c9a6401f8a6643bc00f853321de385c17d852d018e435c18082fd1efe428c04880550219031e29685331c2e234a062d0bd02a5007e018853305f614b400f90d7068a0bca00fc01f1c2e0bec18082fd1efe428c8fc84f50d1d026626582fb0132388487a80c71f0e024407a80cd25da3fa488380d9210e031486f82fd21560154a5681e925050366265832f0f2641440e7933c819b0bec0638f8723f2014c9cb80cd21560bf48a590de819b064408788c70581031e17d8309060242ac9b490de818b083c3f94099899e132c06280c7019a108c1888e2b1bf61b1417d917b000e280c6ba830901324da46ea40cd899e132c062939b05f6001c06c86cf11a63d841d380cc81b318dc873917a819b0e4413640bd85820e5c862403f830a00fa04cc0991ec20c0486a9373269a1c6c3a880bd100e043c25740bd8ae637bca0c9043017a05dc0cb803f20d1031617d912121e203147c08309060242949b490d8818b0bec003403f83b200fc0ff82a707c646ea05ed28b074e439a05cc75d0182053203ed16f01f601f204ec3c30659004e2ce805f21fe004a047cd8d1a7e060c6bd408d878a0d22045c1b51742295c5db8b6f013a2b62044ca4102a602cc94e4023898a50540fa811107910056011805f01b20052011c3e1002b005405c80c501f2010c47786dd017a0cf200ac05f002a008c46c80b900d619ea011c0b90552031405c806b00464fbc3368089011a022ca5693691ed9022e33f866d1ff202e403580cd011e023410e849d049e4382011c66d0172023c04482a904d6283425691f91f11005605c80bd01161b9432e8015017202f404586e50cba194443f805f116e008c3f7408b81720334062808b011e023435f86dd01e60484060805f118a211ca21868d0b4e03c40da412180be22a2079c0b90dba0f6c47283db018a02e406086bf019a022c047808d1212245442394430d1a169c078c8190afd033605c80c5019a010c02f80f11192129436a806b28d61d32078c0b9018a033402180f1017201ac42740cd8c52031205ec0bd102e017c06687f126ca03ca05ec0bd102d03f602782b0817b017c07e80bd00be223c1f388ac81fb017c431868700be1f1c045808f299217e407e83db120e4d8448440fd8116023c4609361118903e61dc80c481e30f6c48640b9817203c2079c0a7122903c602f8851116603661ec88ac819b24341ed88c8818b23f41ed805f116502e61e6891d079a0f6c05c40bd87b60f7444440b980be237a05bc05f1c9d02c61a8805f0d6902be125816e80b3106c47b4029802e00a402c85a10ac21bb402f83d10cd612c202cca4114020f3a014c059148200a41168293002e0164014806d087900a600b8059004a29048ca8263016202bc01440b1802e0164012892303ba29048ca826329920c4c05b8845016102de036818f232a3d5c15486e9103e1f740128221048e08e405b85cd130102de036818f1eae0aa4374881d0e2a005401289d50d1a286c33086790b4e45d43538d2c805300a4491919503ba005c1b2813f0162091c11c89d5010a286c33984b88053248c52084ef0dae00a4137827725aa52741b2841901631b5c2d091651402017c00b84ef081e02bc380949d0272015c46b87e680b3016436b85a122ca063c05e405980be09d202bd29f081100ae02189c0802f0ee402c8057016e00ac27786d7076e02c436b85a10056015c1df80b900be4a3c00b893d22da252405ec1dd09b902e602c8057016e00ac27786d7076e02c42d0805700561b5c4a48705002e24f48b6924881630ee41df86d709de00ac05b805700b20f041db8949112a0e0c213826f1eee178458783372702151c169825504f60b3c16a80b1017206b414a877681734224753907d210a0a6c83840b184aa03040d681c10029016602b8291148213bc01586d7276e015c1df80b707821d8422980590a4a0cc405886c10c2502c605b802b112a178402b827b078204ec09c83b91d66030414a874480b30efc2d0805908c604ec10f405989de00ac36b93b70b26168402b826f00b202447c7803301a20724090405980ae1bcc277802b0dae4edc15c826f059e0784a1580f90065015e02b80b100b2158c8ca816d005613bc36b93810a3e050c37981b701e60cec13b813480af02c402c80b90ac605b405b802b09de4b54a2e877b083602f409a803322de1bcc31c805700a241ec190875b0365) (q (ReplayFast.packedGroup 6 0x1b4c36b86ef0db2101c2068e091b860d941dc8129058a0b641e582a51bce356c046839d030a3694173810f25160312032c02500ca1bc4369809701024c3494883d307fa1fe204bc6d3012a10e401286d50db2025c1418f010da61b643258222812f1b4c04a86d50db2111c3698025012a1b6411186d30dae02541a686d91f9e418c208806e812b1b5c01a40658db2025404b80d7010e37c471286a11c6619d4274402585b20b1436486d3004a0dcc16d8065024a10e404692c3028a379c6ad814b02e636941d9817f0eb6370a0a5c36106d2202c70e8623001238ca0a2c373004a0b1436982db00ca049421c808d25860d840a28d490296202c36481730766365c3ad817f1b69052e1b48009112d05161b980250da60b6c032812508724b0c1b083690c3e18740a281731016002470f41458da6019421c861d0c3e0b14012837306ea0b6c09292c306d21b241d9814b028a00246ae414b9c3e15a42b7414586e60da40a280091b4d051616286c906e6009436982db00ca049404692c307660d840bf81451b8a0844405414586e60da400440658da600941b982db00ca04a406083d282530b3c6ec4065858a00941b983610de21b5c37786d925860b6c1cd80c11bce356c0328e2b008e0b9c0a990ff1c561acc49f8e331b860cd4074818b262101961b98025058a1b4c96180c105b6379c0328d5b07361b5c3598e33066a444490285710ba217747178dc309a607fc0748118804b0dcc1df86b9004a1acc162836906c20b3c0944025804a0492094c06f02ee04a46f38d5b1c66376419a81451c2611cc23e8e1d1c5614bc29981af1c5e36946e184d30219051636a86d7089e12b425e88d51c4a35e40fb8133899a124a094c06f0da605140999159112e04a20a2c6d50db211fc6a385f7160104ce3698e151bbe1874094c025087104961b486d50da61b64043882129123762084c05b254903ee6a48d530c46357205fcd4102f23512057c6ef036e0a22037c0af079a01ba057c05f11e501be1ef805f02c61e7c02f857702960a2a01ac06b00de052c01a806d0056024e02f89cc806b00d402ac14b00dd00d603780350056017c04980548143153c0b840559c9e294c0508054812701bc01a802b00be189c05789cd0182393c21f809281531a0c89380de80ab004c40e87150182393c4e686bd00aa09ec1468093824a0f8445340558026205c3f180c10896508c90a4035806a017c035807f0b3a00ac05f4035806a01ac037805f00fe002c24180550726227a03fc59d280643fa037c02b054100d6035803500de1a74241804f0016017c13487b880df017c41b82ec80d700ac1fd404b8b36054201ac025005700ac035802b00be00d4734874c806b00ac03783f9006a09ac025829908da4e5c7a7406f805600d4027806f0f0a09ac02f86fb00fe08fc823407f863e48343a6406f82ce00d602f80350e9901a60828134806b0f2c015826b050e0a6404983f510e201bc13d8069006a1b5402f8a1f1ee101a603f80690df20aa4015826b050e0a6404983f510e201bc1fc827b0dc217a43008605006a092412380fb0476257c2b88a3506fa0d0203fc2a9005609ac143829901260fd4438806f07f21b54370805f08024f3c95f91830222180430186f503d6079c308895f0ae212aa037c6d500be53242d084670c16180c2929183236101a6025809307ea00ac36a806f10e209ac14c828704f60f2c37b93ef006a53242d084670c16180c28f80a91cd900d6154805f00fe1ba440b881d103e1c543ee810900d200d2084c7830dc204a41bd864c812700ac135828700961bf482385a70796088424d8797012653242d0860b0c0639b42d080a90742147a054c52f0649024e154805f00fe521c0b783db02c101fe03f81cc805700ac1fc94b080df017c2758496808707c4a2b81f480570ee4021814500de0ee4021802b0096017c09983cb036a06fc1fb8093048e4f9427187e70212149a049c3f70126037c05486650de6072473041bf8552017c37e85a700523f240df41c987ee472c88f87e6826700ac0258133048621d4a2b93a882670ee4021806f0056168c30480b30552012c0da86e9102e207c3ee81330b9a171c11085a70cca1bf2099cd270266130a0dfc16f1a4e34445118d2b0ca6130a0dac02909cd024e0498091281a07c2037c02b283e06d403785d1037e012c02a8678837f0fe43d841b5877206d20ddce95097d042e37d84d90fcd00ae02f83b90055012e2de810b03760aa4a2180430096017c37e86f90d1a27049fe85970086012c3f38247015225dc09183db17c21b741bd86e5102e20743c18715071e1a9c13d869718d9042e0dd94430086012c02f88cb037e16548b286c70b121bf437c87e706d64ed40858974837f510c021805f0096002c37089c1037e13dc8a785e71eca0f920dfc0290377012ca2181b58086051602f84428097012c36a8629100a0fe40da81450b2a39a41bb85e90e6d06d69f5940f09fa4cdc9e890e6828b1b5402f84eb0931012e36a805f0c52012c2de8abb028a09ac8a3826d21cd0516734814481070f3404182a083670ff40e986fc82ab1abc0aa41ad8d2621e20cac5c1084a52c2092c53716bd01a64c1816e8027004c0c78013002e049402f8068824b030437485550026005c02f85768027030437480130772017c2e54013877e) (ReplayFast.packedGroup 6 0x1bc00c86d50dae37fc6ec82e1008201c422784bd004e127c22e8d78808318f4439803122dd00ee010805d0da61b5c36c8035007620b42e8857109ca0f2c0568fd2807701bc00c86d50da61b5c7178dd70df237f433980dd0c66185c70d8de508e60dbc70890611aed00860e8805d1ab6351401085d11ab20b340ff86d50da6356c339861700ba351c00c8d4d1a920dbc0a18d3d0996099c6aa40219a8a1b5436986730c2e351c00c8d4d0dae15c40bb819f1a8207ec1668d49035236f469f87eb0ed9001e02081d10082001c02e8d471a9e00646a680210c2e35140fe803b1a920dbc0a18d3d01ea099c2728d550ba2132c6ac403b859a356a006c6d30dae00ea003c00700fe0104010805d00321b4c36b82e10572003401dc5dd22d5003600c8dff1c1200ec37886ef1b86006c0fe840302ee06a48dd81db05cd001e03f80410042185c003812303a203842e185d10032103c36482cd07664b0c0bb8089001a03aca60871b0e42473c3af8dbd1bca36d46ee820b02d1003600c8df31b6e376c0068d9881c3074436986d709ba15c41f6849f059a0224272803b0032038407a80770e361c743a191cf0e5204a46f98fbf1b3104a66de88391ad1049e00c8df71b7a3782091c6d30dae048c2ee87cc8247048c00c86c9024e18d41d980890035049e0d480bb8da61b5c2b885d10add001e36a86d300de01fc02080210c2e006437886d70db2049c2b885dd0a66001c210810f02a642ec0e781f1269e1cfc05d847301a637d205dc0191bee38146dd92731ae1001e02086d30dae049c29985710bba17442e1806f00fe151c00c812908e637dc70280bb1b76362c70d8329059a07f42018185046a053c00381488253010436986d7024e14cc2b885dd0ba2008430b805d00320b340948e0b1c0637d46dc8e111bbe0ca407581fd099e0592094c019081e1b5436b86ef0db2113c25e818d16e1049e0cf804080ff0104010805d00321b5436b86d91b9637646e6832900de01fc6e884731b9e113c25684bd1ba6359c26481271b2a064c6bf812902ee066424981fd1b6504a636986d70ae214c42ee8dd7007e36ca093c0191b960ca436a86d9040e20a424985c51afd01fe00c8dcb01d61b4c36b86351b8e14cc6ca8f0b02fe05dc4498db2808301fc010861700ba006436a86d700de04440208e2b1aae039e6fd8e1908e6383c22784bd1aea0dbc1668de2808301bc02e80190daa1b5c0928d4d1a9e354c194806708de354422784ad097a127c6aa8d3d09920104073830923d607f41058d4522c63562092c06f00321b5436986d70dde11f423b8e0b1bee113c25e849f064235c4184841f02ee13b2088cd471ba211dc6ea407f804201fc31886fa820300646a6847d1be9038e6c0836f0001034e6ef836f1add02fe00c84e509ba02b407a80bd1bf6378c1b78d74817b01bc36b80a1048101fe6ad8e2b00f71bc4377806f01ae34c402d8079808e0b9a03ac01901d6038c6b6402180421bf2025c019027e1bc436392e90daa1b4c36b86ef0db2012c03f822d024d00868b18019017a37fc6ad805d1bb203ac70480751c2601246e180bf00f21c8c3c0802105c101e603d80790a5e0312010c0191bfe38243a091df004237c205fc1fd003237fc19480eb1c3a01c403d81390e4613443c08e330e821cbc6f840bd8daa1b4c33940af84fa2e0a024c0bf1aa201246a340758daa1b4c8ac867300ba37647048e1d22c6356c01d80191bfe0ca437886d50dae1bbc6e181fd00ea132471284b7083a12b46bc8457001e0b9a03acd5b003237fc0758139027611dc013405d80ea017469882d5057e1b4c36286430daa000c03a82bf05aa1b1402e8d310c861b4c04a8439015e1a841a586fd01a638746ad806f09ca11dc2e88e2a815f225c457408982ee00640d4819f1a7e36146c08d87107e35ea03ac06f05aa02bc16a806f020202246ad80d7018a0b5401e86d30dae1b642998da500ea15c42e185dd1b8605fc1d785ce80eb00646ff80eb0de21bbc0bb81a9035e01dc17380751b850226080806f0dae11fc23d8d570a6602240d481af1a7e159c27284dd01ea00d40c68cf108762ae2044c06f0de21b5436986d70db2117c2b885dd004a0b0405e8153011204441e384e082030b546a88e1302021b5436286d30c92000c15f8640820301bc36a86d301ba384c06b80031c1e0afc30b85331b36040422f81d102fe36e2080c0191bea377c193806f01ae383c0758177035206bc9b18d891b7245cc2ec40dd8daa1b4c354407180e2025c0e140d7890211f470940c59c1e11fc71540bf807a00ec6e740af838a025e04b81311aa5025e23884791aa101966bc8d7108f234f2013c6f10dde1b646ad8dc31c5606140bf82e70326369200cc01907720064356801906e20d7c06a82f4804b009423f80be804b11446a881851b11006636c801906d20ec200cc2db0032009406e82890d8a04043fc923f06f1006600c82cf258602bc205823d1045006600c80250d920ae40d94019804a1b1400c80d705b60d3a00cc065004a1bc436b86ef0db219a41df881b0032009c04394db21fe055c1734065804a0ae437886d50dae1bbc080806502a21382032c6c50ff20c2a012c6d50da60094339806481031bc4a6f85a880cb009436a86d30db20254032808105060d941f387ec8103019404a86f10daa)))) (q (q (ReplayFast.packedGroup 6 0x6a40088061003236dc6e18d931afa03ac3578209086637148ed832b09a60462008c6d30dae15c40d4817700de004c002801f004e11fc01e80190de21bbc07481ff0022361417386af1b220cac269813a8023007c0ff86d30dae15c40bb86c707ca14cc0378013000a009c23f806100321f4c38d871f0e8610cc6cc8da50d5e00446d34027801a006436986d70d8e37d46dc80eb004e13541f285710a6605dc0d48d9b29363622013c00d1b721b4c36b80270ae2137c0d480f51b1200fc6b740278b86009c01884cb1eca3832018c00d1b72170c01385331b3605fc26d80191bea018435186d3006238543578e13010e0054701834b01be085c6d585851c1a15d40838d8903520232018c5331b3605fc0ff80191bea03ac377868d06561aec0a482d51b9d009e0068db903fe00646fa80eb00de01840388e0b0d5e133c70a832b02361f5c6dc81ff0b59007e0378013000a1b5436986d70d8e009c6d180311c5214cc1f2801f1c3500c600c8dfd00de004c00286d50dae11f423b84811c22386c717844f097a1d9424f84d51aee00c46eb40278d8e056c29f800d1b8205fc0fd80191bfa009c71786af1c620cac075806f0076384401e84730276386c2668e23008319a49cd403b803237f419586d50dae113c25684bd1c4604cc6bb4027803237f403786d50dae120423c847f1c52386c708800d1122106c2278dc11aee3a5424f817f004d00c6260845c805f0c2422c402788ba375a00fc47309aa113c70840138d8e007c29f8547003e356400286d50da61b5c2b7845b00de009c26a8567089e35441558013258600bc1548d5a805f15bc00c86f10dae1b6416a866910c208b4a20802f1e9a015c05a40138182004c3108484804f350436986d70ae205dc104806300323534002800d0352351469f80ed08661d2c8ed8781235e009c3578d5d0023134c00840278032353400286a30dde1aec01386170d3618f46a483271b7a413c1aa8d471a960bec4c94027800a006437786bb1a9a45bc9cd80311aaa0efc43984cb1a920c9c08c401f9ab21b4c36b801f0042355c29985711aa6133c03380191a9a001436a86d709aa1774037844f1a8a025c6a881ff1ab6104c3578d5d002247bc23482cd01f5008600c8d4d0da61b5c37786d9008e34fc08790bb279e34f41908d47061213b4037401f833e06446ab80471a7d006e36a86d30dae2ae468f400f8daa1b4c36c80af1981001600780050c92017400c806f05c2007c0128021097a006a012c47b08fe355a010cd510902383a00fc0050c92017400c82e100de138407a801b8dde006419086d50da60aa41878020801f0014324805d00321b5436986d70db201bc00181d105c20ae415a801f001e025c00d845f0ae24b0c0128153004e138448982a90746196404e402780321b5436986ef01ea39841788007055216aa00dc1a90796006a010c0070b55006e36a86d3000618f40e8801b01ea13942e886f880371b543698003057201bc00c86f10dde0c840fa801b0b5601b432e8b3480371bbc00c83210daa01bc36c801b01621cd200dc06f0daa1b4c36c82270cb20e8a007c05d0032001432486d30daa0b8400182b903a201bc2a386c50d921b5c37786c7089e127c25684bd0642008400d81770352003c2978a9705520c3c0038040801f192400c80650076009c6a68d4f1a8e003c6a24027803211e420f8df706123742010c6d50dae113c25e849f000a0744324805d00321b4c1708003056e01bc04386c7004205dc0d480271f9a019437b83e50b861f140fb803b01ca351423c8dba8077362c23c8d3e804f18f429786f880431bbc00c86d50dae113c25e8321095a1b4c00182b700de151c04386f10db215c417587c5265e233405c91ab05520b44020401f80de006436a86d70a66067c04b801b24de482a003c019003e35b46b382fd1ad50016003805d00321bc436a86d300de008401386730c2e00ec6a68d571a8e012c6a8846f1aa618c431a8d5d1a9236f405f836f0ed234f43d4809101ea099c2708d55093e00146a583430f6e281c2ef404b9a8e355c00c8d4d00de1bc436a86d30dae1bbc22784bd093e05441908d3d017a0c2441c84d709da1cac692920501be36f41a38d4880771b54369805d0042009c339861700de00ec0258dd508fa373c698805b11b5012e36a86d300ba008401380190ce6185c01d86350c62001c025807f1a62224402d804701c6361203fc06f000e008436a86d300ba009c3398617007618c431a804b08fa02fc08080d30122028a025c061003237ec7168de301d60cac156836f0ed248146ba87a901ea099c44884e11c42383c24f8005099a37bc08c81f70f3100ee013806f00321b5436b8111024a039a013cd5b1bb238ac03d8124804300ec2d3800700ba006437c8021075203741df83ab0175008601d85a70df200840e8854700de001c02e80190daa1b4c36b86ef004e19cc06e86330c2e012c6fb8db71bb611cc26780e903fe37d4061844f1bd612f419091aa8097169c36386d30dae0f94005804b0c2e07442a380eb00fe36cc6e88dc703fe133c193816480ff03ac2d386d7006a01bc03f80f509c219e425e92c302ee530438d91cf024e36f42398dde80ff0064377832100820c246b48d651ae20c9c12f81ff099e045a020c6d50da61b5c5a08b43165e2cac7cd8b36804f) (q (ReplayFast.packedGroup 6 0x1b1c59b8b2b025610ec6c48051254a1502009c025012a001400c86f10da61b5c36c82d3234201343ae801305be0b2c15d8020804b025400280190de21b4c36b86ef0db203dc0d582d3034202143e891a100a20b7c190802102b21d74003870f068a08343f240218dde006419086f10daa1b4c1738d7f1b0a362400085f706122cda00fc0191c0e37ec2018dbe802b069c6c64013800a1b5c36c81a702a5004600286d30dae06c42b8400d800a1b5436b8d1c800b0044002853b0041001600a800d00de004c23e800509aa007a010c00d00de004c23e86d50dae005400284d5089e366c00885d51b7207ec080848100f61abc70a832b030603ac2a386ef0b6210a470684cd024205246ef82bd1b9d005600685470dae1b4c363801100de004c23b80210a821b64494848100f6005426f80f507ce00bc25a4015801a01bc00984810a8e1b5c363801108ee00842a0807b008e11f400c80151b12361425e91590eca4f7c30b80e311c10056006806f002612042a386c7002211dc010854100f611f400286af0a8e1b5c36986c70a821b64494806f0982259400c83e7096a00544558d311b36385419581a3005e36e425980b3006e3832010c0470dae1b4c4b2853b0322362a009c00d002635040108047032234fa009c0191a9a0014037800d0a8e056c0098d51004a356c3578d5d0656018c00880390b86175404085b109aa351421480ed030207ec6aa84cd026a49ec0a38103004e350a01cc00d008e34fc00c8d4d000a01bc2a3815b002635440128d5b0d5e357419586d50da61b5c36c8965098224a405081a3086e35141f384b5002a00bc25980b31aaa00de0ab84cd020604d2017c0190dde4c4a00ac0190dde014c72e4013801a151c36a86d70d8e011c2a081091a7d00360098d5700221b5c36980371aa601bc00a85d10a62350400280971ab61abc6ae84d100323534195857102ee00340d48d4500d234fa00ac6d50dae113c25e801500261b5436b844f093e00646a680050d4634f40178d5d06561e3416a8d46805f1abc002401580261b5c36a86ef0de2113c0a88d57006e354c03380191a9a004400286a30d7612b426c8d550ad213246a78015001a351200ec6d50dae4182009c01100321b5436b8013003a00dc6fd8e0f089e224420d853b093e35d41eb8e951b4236340178dd4806f14bc008401d8026004400c801d0a5e37ea00ec01300de11fc00880050a5e38ac0208011002601bc002801d0a5e11fc715853b1b421abc716832b09b2127c075803d0d461b5c36c8e21082a00dc200803922de0d5c0bb817b1e9a023a01cc4cd0022001435186170c6a1eb46f18675056637bc1cf8e06806f0044009806f000a0074297847f1c561abc7168e21099a105421786f10dde131c075853b1b420cac01e82d5059a37546f1810d04be36fc022886703be36c200ec06f01d611fc008801300c2169c00280ff0a5e38ac6df86af0a7638b46d0832b02fe07ec00e85c3010216c42148e21099a49ec09a814d1b62040c013c1cf038d007636a86d30dae009c21b401380de00442d386d50da61b5c009844f012e007400f84370ba2009e7e4856a803f01bc36a86d7089e00740388011000a00643698df51c1603fc2e886af1b7215c470a853102ee0cac2688d9b026a04140d48d88802701bc00880050d46006424f801300e2007400f84731bee1abc70f8531065636740138dd10f1a35c42598e17099a00340868dba804f0b54038401f80de007403886d70022001400c86d31bea382c2e880eb0d5e15c470a853102ee0cac2688d9b24f636ac6cd80191bea00143578e15065605dc24f80110d460b540248dcf06ae04343c684011b7205b46b74013893e004400c86d50da61b5c36c80131c3237dc2e884bd0ae235c40bb841f05f60c240528dd08027001426a86d30dae1b5437786f102a201bc23c80130ae205dc0088531000a006426c84ad097a01d400f86bb1bfe01946d28e250ad200dc2648e090652081c09d401f897a01d4256800509b2004436986d70daa1bbc378815124de01bc23c80130ae205dc29886d90d5e042c37d8855125a0d1c0678323034a007c43388a1099200e41b1813b0e3620cc0fc879527f1007e00c8df91c4e367c6d7832b09a249ea009ce2b000a1abc71680110da61b5c01a810b02aa1bec16e86691bc6188c21c40118d8e0044009853c803b05ac0af4013803a004400f806f0026001437886d50dae009c2e184d509b6177c227803b007e11f437885df0dae1b64363853f008e065c6c48f4d10c100fe03786d50dae113c01d86af01d601843638e2d0656134c29f8197082e381c10593190195009e002801300de0044013803b0d5e1be201dc0d70189009e00e8011003e004c00286a300321bc436a86d70dde113c25e841b093e05441eb8e950376238405e8d751b1a1e3401f8323127e36fa00ec01100de004c00280190daa1b5c6fd8477090204046fb8dff089e106c3b2823709aa06ec05e40118dae1b5400886c70da6001422784d507ca106c74a84bd254a007400c81bb001a522c17b8007002600e42b881770a6601d424f801f004e07fc03b841f0e36358400087430865009e20f8d648023007c0098005004e004436b86d50da601bc26a8031806a10da008c06f0026001400f802708fe003436986d70d8e0f942b8853302ee) (ReplayFast.packedGroup 6 0x2a32028c03f04a9013e01f8b7c809b00fc5c0404b807e2dea024c03f160d011e1e88024808b0f2421081130629010e1e08024808302dc01fc3cd004900e6003830c806f19bc012403185ae08ca015c02b271e1e82017d02d09b900a6335802580be018c02f8029004a168c0304029805e012c018800109b9005e02f80170052018a00bc3d1002e1d3c3358036802f0fac2b0801707a20f5401f803900b100fe1e8805f0ac2005c80e8791092100e62b08431002e0f441ea934322dd00de2b093810e9e0cfc00bc05f0782005c031403180be0f3401c80608007000c024402f80be018a015c48700dd00862a8806e8037152403740118ae64612001c4f70005002e01e846080131bcc064400180020f04010400580be00c2000c03f0542008401f805f21fa004401580010a520abc27c84fb001634bc34180d506d20d4c18192988003008400280010106002c02f819500121a0c13487571a5e0fcc2d28037015219c410240098042065401f805f008243f40c4854500220054041802d003600bc0ae800905dd00be02182e08037006c151802f060e0e2a021c7d107e64f22020c3d1004100160028020807f0f340104031803e1152016c6710041005600a81bc80030044020800100be00ac27e400180be000424c402b807e45ba010c05f0041009e2de80028043019402280628023011c0188789005a157401380f9051e1a640158021289a002c02f878b0cd20f2c17f86f30b1e023450393db01ea06e442a93f100861e7403480110a7614bc0be809f02a50046046806f00be191415f804d0a62013c21081c107b60042027c09b094e04f4028404d813e113c1614047879a00b2018c789005a1574341825b008900b634c802705421a0c935402b8cfe0e32013c02701f2206a013c02100161b02010c02106d2017c1b983b080431a0434c926a8017008401e805f0016014c01383e700a9009e01e805f008a009c02b400b807a002c0018047091600f4023804f0056440c948806f005a019c346864f076900b6023827b00de17d402f800b2522440c0c780030d1a019c327802d09aa00c452a805304fa0152016c06f2206019c32792910d1a002c001818f0b6e011c2fa8683004e00b408f849b0062113c7a989b105c61ac418d404b80be0192022c04509aa0114341804b1d36176c009404b808a00e41b6868309b621e434a9288808b01141b680fd08021a0c1e5808d0ae2259402581cf001a004c02e844f009a00740f581e323424122026c36d21d201bc20082fb0d2e3de416982bf1dfa42e4039812e80970f0c1e5804512ca15c407e868300b6054c009804b077a3f5a025c3c300de00ac21d804d07d2012a022c901008a1a5c07a8a4109bd011602291cd0d06290409b404583ba212474d80450796094c3f240459d36084c06881dd06da1a0c37f8a41035900ae0158044802300ac00840698056022a033c02b0871019601582c880c700ac12e4061805609d202ec02b0555016e015875c80af00ac759405580562c8a029c02b174101460158a3c809b00ac5d6404b80562aaa023c02b18f2017c053402b805601aa01ac913015a0da4272402b80aa00ac04980350052011a024c5870005011e1a882a0807316741b2920d0072004c4768365241a507c005888c808b31bc1ed805f178d00f62b283d1252216dc37680f1007a09840ba4001800213aa020c001075900fe00083f0807b0004117403b8002061a01cc001109500de00082c6805f00041c1402d800244fa013c00101b50096000916480430004408401f8002516200ec0012629006e000921c8033000498b4015800209ca009c0010de900463be8140801f1654001400d80020fba001c003001a0262001c3cd000500361f080d880070034001805f1e8e2dda006cf0f0007017c00180c706a20332001c0cd00060b9402f802c800f10ec03740058ac243f2001c05f00060f6c774400394e20fa45b140018022000400286d50d8a1b4c0038003000a184400686f10dde01e2006c001000a0064377800f000a0b7c0068001000a1b4c36b8013033a4a442b840138002001436a86c50da6004a006c001000a1b5436286d3001a004400380139c56000e00182cb0c8100460008019000a1bbc007c2df0d75003600685d10021003600080050d8a001c0068cf901760b2c320807c801b000400c800502ee06c40d5800d1c5a37ec6d08e291b7e041419584d30269003600281b10029001e16f80048003001437886ef00de004c0d881a705be00046c682e708ea11ec6c5800d1b1100060098005000e1bbc00c800107960efc165831b05f6069c0cd81b102ee009404a86d30db2011c6df8dfb1b42378c1008e072762525c759400785a60012000c0050026069c0d8806f012a1b5436986d70002001c59b8b2b0876003c023801d1c1d003e00e8d88800f00940028013034e1bc4000876703de0f2c1df80950032001c6bf8d851afa003c17e84031b064ec46c34007804a001400981a70de200043b381ef07960efc0d8809511c2003c02380191bf6007c17e93b11bdd00060028013034e066c0d88025012a1bc40fa8021000e000400d80471ba9006e0028013034e009437881f5012a006c0d8819b00421b4c36c827d077e0f2c52b8b8303ae4ec4023801e800300646bf8d8506120002010c06f000a1b5436986d70db2))) (q (ReplayFast.packedGroup 4 0x5c001800900164bec02180050062004400785a322fe006496b817521a10046012805f09f213ec08a806b0065003e001800900ae002c02f81ef002e48a47a6804522de3a82005c017004a1dfc08e800b003a000c02b804300be018c00f8529002a0b8474a807325dd0026012800f0012007401f80f3008601b2007c0f30086009c031400980ae000c02f8009002e03cc001917f002100262d180230025000e02b802500ea137427280f500060144004861b00f5002600b8057004a137402885a30006139407a807500be00240f6802f1e9a1222001c027001e00ec001405180be01a200ec02900ae06bc00e805900a1007602b805900fa005c00e844f095212ec009401d80ae06bc02e801d0b46222a00ec057035e016c3c7924900c20834340801d27ea11ac531401d803a131a03ec07703a2015a03dc0f3002100ae003802a807b4e3c3ec803d0b9901e6003850c806b02cc94e8034807b006c003938f080a50da018c037050e00c2012c03d004901de0418024807f00fc7264075807e1232005c03f00160092039c03f09e101c601f80aa80df00fc10d406d807e1fda035c03f01dd01a601f88f880cf00fc4e64065807e0ec2031c03f055d018601f827e80bb00fc289405b807e1d1a02cc5650049015e376802480ab00fc64b4053807e) (q (ReplayFast.packedGroup 3 0x192400480070016019a009c3e10011001e00b8041000e23d43f487c128ca001c47a87e90f8201e43ee80130072171c2e6812d007a07fc8dd802a800b002400280210036004e02380252975003e023838480130024012816e8013005c008802d008e010c00785c3039629742e1800900de1392008c0010005003e00b8041008e0ce4005804b004a05bc2a68001000601343248029000e013c015938f00721f640c285cc801701dc01b80028013192437d86fd0d1a169c1154005802e0102001c04700be01a400b800300ae010c004800b25f600140078e69002e010c0028a0100be0eec83f400f80ae003c2d1882c801f) (ReplayFast.packedGroup 2 0x17c0348005003a00a4001800100ca005c02385a309aa00d2002c00500e10006000802509b900160088007005a002400283e107ce0fa4024800d00a500160048007005a002c4da8017001e001c002802d0c9200242f180130082075402a400f800e00b40074007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36841 : (runProg 6 (evenMask 217) (s36841,get4 s36841 0) p36841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h84 h92 h93 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36841 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,Z7194,(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R Z4839 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5449 u100 100),Z1606,Z1606⟩,⟨Z2590,Z6530,Z2590,Z2590⟩⟩,⟨⟨(R u84 Z181 84),Z4112,Z7470,(R u84 Z181 84)⟩,⟨(R Z887 u20 20),Z4980,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1838,(R Z5590 u100 100),Z1838,Z1838⟩,⟨(R u126 Z2812 126),Z6757,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4374 u93 93) u100 100),Z7776,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1079,Z5241,Z1079,Z1079⟩,⟨Z2136,(R Z5699 u100 100),Z2136,Z2136⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6861,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z553,Z4652,Z553,Z553⟩,⟨(R u121 Z1265 121),Z5349,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,⟨Z3550,Z7018,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,Z7244,(R u65 Z25 65)⟩,⟨Z758,Z4881,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5500,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z6658,Z2629,Z2629⟩⟩,⟨⟨Z269,Z4244,Z7543,Z269⟩,⟨Z910,Z5006,Z910,Z910⟩,⟨Z1931,(R Z5613 u117 117),Z1931,Z1931⟩,⟨(R (R Z2874 u103 103) u117 117),Z6787,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z436,(R Z4421 u100 100),Z7819,Z436⟩,⟨(R Z1128 u94 94),Z5265,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,(R Z5779 u117 117),Z2185,Z2185⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩,⟨⟨Z583,Z4735,Z583,Z583⟩,⟨(R Z1364 u28 28),Z5371,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),Z6218,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3653,Z7060,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3984,Z7306,(R u1 Z41 1)⟩,⟨Z795,(R Z4938 u93 93),Z795,Z795⟩,⟨Z1743,(R (R Z5526 u93 93) u100 100),Z1743,Z1743⟩,⟨(R Z2661 u123 123),Z6719,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z306 7),Z4275,Z7614,(R u7 Z306 7)⟩,⟨(R u84 Z999 84),Z5193,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1966 104),Z5641,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2945 57),Z6807,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z480,Z4462,Z480,Z480⟩,⟨(R u71 Z1167 71),(R Z5308 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 Z2239 107) u123 123),Z5962,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3415,Z6906,Z3415,Z3415⟩⟩,⟨⟨Z629,Z4774,Z629,Z629⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5403,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6338,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3713,Z7100,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,Z7412,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),(R Z5564 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2689 u20 20),Z6737,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z334,Z4308,Z7676,Z334⟩,⟨(R u84 Z1019 84),(R Z5218 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5667 u100 100),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3071,Z6828,Z3071,Z3071⟩⟩,⟨⟨Z514,Z4514,Z514,Z514⟩,⟨(R u84 Z1215 84),(R Z5330 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2271 107),Z6034,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3488,Z6955,Z3488,Z3488⟩⟩,⟨⟨Z683,Z4803,Z683,Z683⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5425 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2507,Z6422,Z2507,Z2507⟩,⟨Z3775,Z7154,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,Z7201,(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R (R Z4845 u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 Z1638 92),(R Z5460 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2602,Z6594,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4191,Z7477,(R u7 (R u1 Z195 1) 7)⟩,⟨Z895,Z4986,Z895,Z895⟩,⟨Z1871,(R (R Z5594 u100 100) u117 117),Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6762,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4391 u93 93),Z7797,(R u1 Z398 1)⟩,⟨Z1088,Z5245,Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z5710,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,Z6866,Z3321,Z3321⟩⟩,⟨⟨Z561,Z4675,Z561,Z561⟩,⟨(R u121 Z1277 121),(R Z5355 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),Z6138,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3579,Z7025,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7269,(R u65 Z29 65)⟩,⟨Z774,Z4891,Z774,Z774⟩,⟨(R u65 Z1703 65),(R Z5511 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z6690,Z2635,Z2635⟩⟩,⟨⟨Z287,Z4255,Z7550,Z287⟩,⟨Z932,Z5018,Z932,Z932⟩,⟨(R (R Z1949 u46 46) u54 54),Z5626,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6792,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z456,Z4430,Z7829,Z456⟩,⟨(R u7 Z1137 7),Z5274,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),Z5829,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨(R u92 Z588 92),(R Z4739 u100 100),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 Z1372 92),(R Z5378 u117 117),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2423 u43 43),Z6234,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3663,Z7069,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3996 u93 93),Z7373,(R u1 Z45 1)⟩,⟨Z799,Z4942,Z799,Z799⟩,⟨Z1756,(R (R Z5530 u93 93) u100 100),Z1756,Z1756⟩,⟨Z2666,Z6724,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z316 7),Z4291,Z7628,(R u7 Z316 7)⟩,⟨(R u84 Z1003 84),Z5197,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1990 7),(R Z5647 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6812,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,(R Z4473 u100 100),Z484,Z484⟩,⟨(R u71 Z1174 71),(R Z5315 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,Z5978,Z2253,Z2253⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩,⟨⟨(R Z649 u93 93),(R Z4785 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5408 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6354,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3737,Z7110,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4067 u93 93),Z7430,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R Z4966 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R Z5572 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u84 Z2699 84),Z6742,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z339 7),Z4318,Z7708,(R u7 Z339 7)⟩,⟨Z1041,(R Z5224 u93 93),Z1041,Z1041⟩,⟨(R u57 Z2089 57),(R Z5680 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6833,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4542,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1221 84),(R Z5335 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2278 107),Z6050,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3500,Z6976,Z3500,Z3500⟩⟩,⟨⟨Z693,(R Z4816 u93 93),Z693,Z693⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5431 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2535 121),Z6446,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3782,Z7159,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z7208,(R u1 Z16 1)⟩,⟨(R u71 Z739 71),(R Z4855 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨Z2610,Z6618,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4200 u93 93),Z7494,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z902 84),(R Z4992 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1895,Z5600,Z1895,Z1895⟩,⟨Z2828,Z6772,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R Z4403 u93 93),Z7802,(R u65 Z418 65)⟩,⟨Z1109,(R Z5251 u100 100),Z1109,Z1109⟩,⟨Z2164,Z5732,Z2164,Z2164⟩,⟨Z3327,Z6871,Z3327,Z3327⟩⟩,⟨⟨(R u92 Z575 92),Z4688,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1316 92),(R (R Z5359 u100 100) u117 117),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u126 Z2377 126),Z6166,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,Z7037,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3951,Z7275,(R u65 Z33 65)⟩,⟨Z780,Z4901,Z780,Z780⟩,⟨Z1713,(R Z5516 u93 93),Z1713,Z1713⟩,⟨Z2645,Z6706,Z2645,Z2645⟩⟩,⟨⟨Z292,Z4262,Z7577,Z292⟩,⟨(R Z942 u20 20),Z5036,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1953 104),Z5630,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2911,Z6797,Z2911,Z2911⟩⟩,⟨⟨Z462,Z4448,Z7849,Z462⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2222 107),Z5850,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R u92 Z592 92),Z4746,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨Z1384,Z5392,Z1384,Z1384⟩,⟨(R u107 Z2428 107),Z6278,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3671,Z7078,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4010,Z7384,(R u65 Z65 65)⟩,⟨Z805,Z4947,Z805,Z805⟩,⟨(R Z1760 u100 100),(R Z5539 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2671,Z6729,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z320 71),Z4296,Z7660,(R u71 Z320 71)⟩,⟨(R u84 Z1009 84),Z5202,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1996 7),(R Z5657 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6817,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z488,(R Z4490 u100 100),Z488,Z488⟩,⟨Z1198,Z5320,Z1198,Z1198⟩,⟨Z2257,Z5998,Z2257,Z2257⟩,⟨Z3441,Z6935,Z3441,Z3441⟩⟩,⟨⟨Z653,Z4792,Z653,Z653⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5413 u117 117),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u104 Z2485 104),Z6374,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3753,Z7124,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z141,(R Z4076 u100 100),Z7442,Z141⟩,⟨(R u65 Z849 65),(R Z4971 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R (R Z5577 u93 93) u117 117),Z1821,Z1821⟩,⟨(R u84 Z2710 84),Z6747,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z362 71),Z4348,Z7714,(R u71 Z362 71)⟩,⟨(R Z1070 u93 93),(R Z5229 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2115 121),(R Z5687 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z6838,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4570,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1225 84),(R Z5340 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2294 u100 100),Z6074,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3506,Z6985,Z3506,Z3506⟩⟩,⟨⟨(R Z702 u94 94),(R Z4823 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1577 u63 63),Z5437,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2548 121),Z6486,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3803,Z7168,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7223,(R u65 Z20 65)⟩,⟨(R u71 Z746 71),Z4863,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2618,Z6638,Z2618,Z2618⟩⟩,⟨⟨Z247,Z4232,Z7515,Z247⟩,⟨(R u84 Z906 84),(R Z4997 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5606,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u127 Z2856 127),Z6782,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4410 u93 93),Z7813,(R u65 Z427 65)⟩,⟨(R Z1123 u94 94),(R Z5255 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2175,Z5771,Z2175,Z2175⟩,⟨Z3339,Z6880,Z3339,Z3339⟩⟩,⟨⟨Z579,Z4704,Z579,Z579⟩,⟨(R Z1339 u94 94),Z5366,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2386 126),Z6190,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3645,Z7049,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3967,Z7293,(R u1 Z37 1)⟩,⟨Z787,Z4924,Z787,Z787⟩,⟨Z1724,(R (R Z5521 u93 93) u100 100),Z1724,Z1724⟩,⟨Z2652,Z6715,Z2652,Z2652⟩⟩,⟨⟨Z296,(R Z4268 u100 100),Z7608,Z296⟩,⟨(R u84 Z952 84),Z5045,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1961 104),Z5636,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2923 104),Z6802,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z473,(R Z4455 u117 117),Z473,Z473⟩,⟨(R u71 Z1158 71),(R Z5303 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2230 107),(R Z5863 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3388,Z6899,Z3388,Z3388⟩⟩,⟨⟨Z615,Z4768,Z615,Z615⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5397,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u107 Z2434 107),Z6318,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3707,Z7084,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,Z7402,(R u65 Z69 65)⟩,⟨Z809,(R Z4952 u93 93),Z809,Z809⟩,⟨(R Z1764 u100 100),(R (R Z5547 u93 93) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2678,Z6733,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z327 71),Z4303,Z7669,(R u71 Z327 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5206,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u104 Z2072 104),(R Z5661 u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6822,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z492,(R Z4496 u100 100),Z492,Z492⟩,⟨(R u84 Z1209 84),Z5325,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2261,Z6018,Z2261,Z2261⟩,⟨Z3469,Z6943,Z3469,Z3469⟩⟩,⟨⟨Z663,Z4796,Z663,Z663⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5420 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2493,Z6394,Z2493,Z2493⟩,⟨Z3759,Z7149,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z163,Z4098,Z7464,Z163⟩,⟨(R u65 Z856 65),(R (R Z4975 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R (R Z5582 u93 93) u117 117),Z1828,Z1828⟩,⟨(R (R Z2741 u54 54) u61 61),Z6751,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4362,Z7727,(R u71 Z366 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5693 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6856,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z547,Z4628,Z547,Z547⟩,⟨Z1232,Z5345,Z1232,Z1232⟩,⟨(R (R Z2318 u46 46) u61 61),Z6094,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z7012,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),Z4831,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1589 127),Z5441,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6510,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3818,Z7180,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,Z7195,(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R Z4842 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R (R Z5450 u100 100) u117 117),Z1614,Z1614⟩,⟨Z2593,Z6570,Z2593,Z2593⟩⟩,⟨⟨(R u84 Z184 84),Z4114,Z7471,(R u84 Z184 84)⟩,⟨(R u84 Z891 84),Z4981,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1839 u40 40),(R Z5591 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 Z2813 126),Z6758,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,(R (R Z4376 u93 93) u100 100),Z7778,Z387⟩,⟨(R u30 Z1081 30),Z5242,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2138,(R Z5700 u100 100),Z2138,Z2138⟩,⟨Z3317,Z6862,Z3317,Z3317⟩⟩,⟨⟨Z555,Z4654,Z555,Z555⟩,⟨(R u121 Z1270 121),Z5350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,Z6122,Z2334,Z2334⟩,⟨Z3564,Z7019,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,Z7265,(R u65 Z26 65)⟩,⟨Z765,Z4883,Z765,Z765⟩,⟨(R u65 Z1698 65),(R Z5503 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6662,Z2632,Z2632⟩⟩,⟨⟨Z270,Z4246,Z7546,Z270⟩,⟨Z915,Z5010,Z915,Z915⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5614,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2878,Z6789,Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4422 u100 100),Z7821,Z440⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨Z2186,Z5780,Z2186,Z2186⟩,⟨Z3357,Z6886,Z3357,Z3357⟩⟩,⟨⟨(R u92 Z584 92),Z4736,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R Z1365 u28 28),Z5375,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),Z6222,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3656,Z7061,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3986,Z7339,(R u1 Z42 1)⟩,⟨Z796,Z4939,Z796,Z796⟩,⟨Z1744,(R (R Z5527 u93 93) u100 100),Z1744,Z1744⟩,⟨(R Z2663 u123 123),Z6720,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z308 7),Z4276,Z7616,(R u7 Z308 7)⟩,⟨(R u84 Z1000 84),(R Z5194 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1968,(R Z5643 u117 117),Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6809,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z481,Z4464,Z481,Z481⟩,⟨(R u71 Z1169 71),Z5310,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 Z2240 107) u123 123),Z5966,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3422,Z6909,Z3422,Z3422⟩⟩,⟨⟨Z632,Z4777,Z632,Z632⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5404 u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2454,Z6342,Z2454,Z2454⟩,⟨Z3729,Z7104,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,Z7415,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),Z4961,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5566 u93 93),Z1788,Z1788⟩,⟨Z2693,Z6739,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z335 7),(R Z4313 u93 93),Z7683,(R u7 Z335 7)⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5668 u100 100) u117 117),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6830,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4530,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1217,(R Z5332 u93 93),Z1217,Z1217⟩,⟨(R u107 Z2272 107),Z6038,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3489,Z6963,Z3489,Z3489⟩⟩,⟨⟨Z687,Z4807,Z687,Z687⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5426 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2509 57),Z6434,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3776,Z7155,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,Z7203,(R u1 Z13 1)⟩,⟨(R u7 Z725 7),(R Z4846 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z5461,Z1640,Z1640⟩,⟨Z2605,Z6602,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4192,Z7484,(R u7 (R u1 Z205 1) 7)⟩,⟨Z897,(R Z4987 u117 117),Z897,Z897⟩,⟨Z1879,(R Z5595 u100 100),Z1879,Z1879⟩,⟨(R Z2821 u117 117),Z6764,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4396 u93 93),Z7799,(R u1 Z401 1)⟩,⟨Z1103,(R Z5247 u100 100),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5713 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,Z6867,Z3322,Z3322⟩⟩,⟨⟨Z564,Z4676,Z564,Z564⟩,⟨(R Z1282 u93 93),(R Z5356 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2345 u125 125),Z6142,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3591,Z7031,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3895,Z7270,(R u65 Z30 65)⟩,⟨Z776,Z4892,Z776,Z776⟩,⟨(R u65 Z1704 65),(R Z5513 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,Z6694,Z2640,Z2640⟩⟩,⟨⟨Z288,Z4256,Z7553,Z288⟩,⟨(R Z938 u20 20),Z5019,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5627,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6793,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4432,Z7830,Z459⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2217 107),(R Z5839 u117 117),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩,⟨⟨(R u92 Z589 92),Z4741,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1373 92),Z5379,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2424 u43 43) u63 63),Z6262,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3665,Z7074,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,Z7375,(R u65 Z62 65)⟩,⟨Z800,Z4944,Z800,Z800⟩,⟨Z1757,(R Z5532 u93 93),Z1757,Z1757⟩,⟨Z2667,Z6725,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z317 7),Z4292,Z7636,(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5198,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1992 7),Z5650,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6814,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z485,(R Z4475 u100 100),Z485,Z485⟩,⟨(R u71 Z1175 71),Z5316,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z5982,Z2254,Z2254⟩,⟨Z3428,Z6925,Z3428,Z3428⟩⟩,⟨⟨(R Z650 u93 93),Z4786,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5409,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6358,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3738,Z7114,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4068 u93 93),Z7432,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),(R (R Z4967 u93 93) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R (R Z5573 u93 93) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u84 Z2701 84),Z6744,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4330,Z7709,(R u7 Z340 7)⟩,⟨Z1044,(R Z5225 u93 93),Z1044,Z1044⟩,⟨(R u57 Z2093 57),(R Z5682 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u92 Z3117 92),Z6835,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u107 Z526 107),Z4548,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1222,(R (R Z5336 u93 93) u117 117),Z1222,Z1222⟩,⟨Z2280,Z6054,Z2280,Z2280⟩,⟨Z3501,Z6978,Z3501,Z3501⟩⟩,⟨⟨Z696,(R Z4819 u93 93),Z696,Z696⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5432,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),Z6450,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3787,Z7160,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7211,(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z4857,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5485,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6622,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4204,Z7505,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z903 84),(R Z4994 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,Z5602,Z1897,Z1897⟩,⟨Z2829,Z6777,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z421 65),(R Z4404 u93 93),Z7804,(R u65 Z421 65)⟩,⟨Z1115,(R Z5252 u100 100),Z1115,Z1115⟩,⟨Z2166,Z5741,Z2166,Z2166⟩,⟨Z3333,Z6872,Z3333,Z3333⟩⟩,⟨⟨Z576,(R Z4695 u117 117),Z576,Z576⟩,⟨(R u92 Z1317 92),(R Z5360 u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u126 Z2380 126),Z6174,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3620,Z7038,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3955,Z7276,(R u65 Z34 65)⟩,⟨Z782,Z4921,Z782,Z782⟩,⟨Z1714,(R (R Z5517 u93 93) u117 117),Z1714,Z1714⟩,⟨Z2646,Z6710,Z2646,Z2646⟩⟩,⟨⟨Z293,Z4263,Z7580,Z293⟩,⟨Z943,Z5039,Z943,Z943⟩,⟨(R u104 Z1954 104),Z5632,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2914 104),Z6798,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z469,Z4450,Z469,Z469⟩,⟨(R u7 Z1146 7),Z5298,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2224 107),Z5854,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨Z594,(R Z4747 u117 117),Z594,Z594⟩,⟨(R Z1393 u123 123),(R Z5393 u117 117),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u127 Z2430 127),Z6294,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3672,Z7079,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,Z7393,(R u65 Z66 65)⟩,⟨Z806,(R Z4948 u117 117),Z806,Z806⟩,⟨(R Z1761 u100 100),(R Z5540 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2672,Z6730,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z321 71),(R Z4298 u117 117),Z7661,(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5203,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1997 7),(R Z5658 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6818,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z489,(R Z4491 u100 100),Z489,Z489⟩,⟨(R Z1203 u20 20),Z5322,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2258,Z6002,Z2258,Z2258⟩,⟨Z3443,Z6938,Z3443,Z3443⟩⟩,⟨⟨Z654,Z4793,Z654,Z654⟩,⟨(R u92 Z1443 92),Z5415,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2487,Z6378,Z2487,Z2487⟩,⟨Z3754,Z7145,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z156,Z4082,Z7459,Z156⟩,⟨(R u65 Z851 65),(R Z4972 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5578 u93 93),Z1822,Z1822⟩,⟨(R Z2713 u100 100),Z6748,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,Z7716,(R u71 Z363 71)⟩,⟨(R Z1072 u117 117),(R Z5230 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5689 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z6849,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4571,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1226 84),Z5341,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,Z6078,Z2295,Z2295⟩,⟨Z3517,Z6988,Z3517,Z3517⟩⟩,⟨⟨(R Z703 u94 94),(R Z4824 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1579 u63 63),Z5438,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2556 u117 117),Z6498,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3805,Z7170,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7227,(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R Z4864 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5495 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z6642,Z2619,Z2619⟩⟩,⟨⟨Z265,Z4235,Z7516,Z265⟩,⟨Z907,(R (R Z4998 u100 100) u117 117),Z907,Z907⟩,⟨(R (R Z1921 u103 103) u117 117),Z5610,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2858,Z6784,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),(R Z4412 u93 93),Z7814,(R u65 Z428 65)⟩,⟨(R Z1124 u94 94),(R Z5256 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z5772,Z2177,Z2177⟩,⟨Z3351,Z6881,Z3351,Z3351⟩⟩,⟨⟨(R u92 Z580 92),(R Z4716 u117 117),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1341,Z5367,Z1341,Z1341⟩,⟨(R u126 Z2388 126),Z6202,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3647,Z7050,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3974,Z7294,(R u1 Z38 1)⟩,⟨Z788,(R Z4925 u100 100),Z788,Z788⟩,⟨Z1726,(R (R Z5522 u93 93) u100 100),Z1726,Z1726⟩,⟨Z2655,Z6716,Z2655,Z2655⟩⟩,⟨⟨Z297,Z4271,Z7609,Z297⟩,⟨Z969,Z5048,Z969,Z969⟩,⟨(R u104 Z1962 104),Z5638,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2926 u128 128),Z6804,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z476,(R Z4456 u117 117),Z476,Z476⟩,⟨(R u71 Z1161 71),Z5304,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2233 107),Z5866,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z4770 u93 93),Z620,Z620⟩,⟨(R u92 Z1426 92),(R Z5399 u117 117),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u127 Z2437 127),Z6322,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3708,Z7088,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,Z7403,(R u65 Z70 65)⟩,⟨Z810,Z4953,Z810,Z810⟩,⟨Z1765,(R Z5548 u93 93),Z1765,Z1765⟩,⟨Z2680,Z6734,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z328 71),Z4304,Z7671,(R u71 Z328 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5208 u93 93),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u104 Z2076 104),(R Z5664 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3020 57),Z6823,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R (R Z4500 u100 100) u117 117),Z493,Z493⟩,⟨Z1210,(R Z5327 u93 93),Z1210,Z1210⟩,⟨Z2262,Z6022,Z2262,Z2262⟩,⟨Z3470,Z6944,Z3470,Z3470⟩⟩,⟨⟨(R u30 Z664 30),Z4797,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5421 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u104 Z2495 104),Z6406,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3760,Z7150,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4100,Z7465,(R Z164 u20 20)⟩,⟨Z864,(R Z4976 u93 93),Z864,Z864⟩,⟨Z1832,(R Z5584 u93 93),Z1832,Z1832⟩,⟨(R (R Z2743 u54 54) u61 61),Z6753,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4364,Z7729,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1076,(R Z5235 u100 100),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5695 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6857,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z548,Z4631,Z548,Z548⟩,⟨(R u57 Z1239 57),Z5346,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6102,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z7013,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),Z4832,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1597 127),(R Z5443 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6518,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3823,Z7181,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,Z7198,(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R Z4843 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u30 Z1620 30),(R Z5451 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2596,Z6574,Z2596,Z2596⟩⟩,⟨⟨(R Z189 u100 100),Z4116,Z7472,(R Z189 u100 100)⟩,⟨(R u84 Z892 84),Z4984,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1843 u40 40),(R Z5592 u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u126 Z2815 126),Z6760,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4379 u93 93),Z7780,(R u1 Z389 1)⟩,⟨Z1082,(R Z5243 u117 117),Z1082,Z1082⟩,⟨Z2145,(R (R Z5703 u100 100) u117 117),Z2145,Z2145⟩,⟨Z3318,Z6863,Z3318,Z3318⟩⟩,⟨⟨Z557,Z4666,Z557,Z557⟩,⟨(R u121 Z1271 121),(R Z5352 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,Z6126,Z2336,Z2336⟩,⟨Z3570,Z7020,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,Z7266,(R u65 Z27 65)⟩,⟨Z770,Z4886,Z770,Z770⟩,⟨(R u65 Z1700 65),(R (R Z5509 u93 93) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,Z6666,Z2633,Z2633⟩⟩,⟨⟨Z271,Z4248,Z7548,Z271⟩,⟨Z917,Z5015,Z917,Z917⟩,⟨(R (R Z1946 u40 40) u46 46),Z5615,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2885,Z6790,Z2885,Z2885⟩⟩,⟨⟨Z452,(R Z4423 u100 100),Z7827,Z452⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z5786,Z2187,Z2187⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩,⟨⟨Z585,(R Z4737 u93 93),Z585,Z585⟩,⟨(R u92 Z1369 92),Z5376,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2396,Z6226,Z2396,Z2396⟩,⟨Z3658,Z7064,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,Z7346,(R u1 Z43 1)⟩,⟨Z797,(R Z4940 u100 100),Z797,Z797⟩,⟨Z1746,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1746,Z1746⟩,⟨(R Z2664 u123 123),Z6722,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z314 7),Z4283,Z7621,(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5195,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1969,Z5644,Z1969,Z1969⟩,⟨(R u121 Z2951 121),Z6810,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z482,(R Z4470 u100 100),Z482,Z482⟩,⟨(R u71 Z1171 71),(R Z5313 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5970,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3424,Z6910,Z3424,Z3424⟩⟩,⟨⟨(R Z646 u93 93),Z4782,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 Z1432 92),Z5405,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2461,Z6346,Z2461,Z2461⟩,⟨Z3733,Z7106,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,Z7416,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z825 1),(R Z4962 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1789 u43 43),(R (R Z5568 u93 93) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u84 Z2696 84),Z6740,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4315 u93 93),Z7698,(R u7 Z336 7)⟩,⟨Z1032,(R Z5222 u93 93),Z1032,Z1032⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5669 u100 100),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6831,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4532,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1219 84),(R Z5333 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2274 107),Z6042,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3491,Z6964,Z3491,Z3491⟩⟩,⟨⟨Z689,(R Z4813 u93 93),Z689,Z689⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5427 u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2512 57),Z6438,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3778,Z7156,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,Z7204,(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z4847 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u92 Z1649 92),(R Z5469 u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2607,Z6606,Z2607,Z2607⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4196,Z7486,(R u7 (R u1 Z206 1) 7)⟩,⟨Z899,Z4988,Z899,Z899⟩,⟨Z1893,(R Z5596 u100 100),Z1893,Z1893⟩,⟨Z2825,Z6766,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z402 1),(R Z4399 u93 93),Z7800,(R u1 Z402 1)⟩,⟨Z1105,(R Z5248 u100 100),Z1105,Z1105⟩,⟨(R Z2160 u58 58),Z5715,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3325,Z6868,Z3325,Z3325⟩⟩,⟨⟨(R Z572 u28 28),Z4684,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1288,(R Z5357 u100 100),Z1288,Z1288⟩,⟨(R Z2346 u125 125),Z6154,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3606,Z7032,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3931,Z7271,(R u65 Z31 65)⟩,⟨Z777,Z4895,Z777,Z777⟩,⟨Z1706,(R Z5514 u93 93),Z1706,Z1706⟩,⟨Z2642,Z6698,Z2642,Z2642⟩⟩,⟨⟨Z289,(R Z4259 u93 93),Z7561,Z289⟩,⟨(R Z940 u20 20),Z5033,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1951 104),(R Z5628 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2907 104),Z6794,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z460,Z4445,Z7837,Z460⟩,⟨(R u7 Z1141 7),Z5289,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2219 107),Z5840,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨Z590,Z4744,Z590,Z590⟩,⟨(R u92 Z1375 92),Z5380,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6266,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3668,Z7075,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4004 u100 100),Z7377,(R u65 Z63 65)⟩,⟨Z803,Z4945,Z803,Z803⟩,⟨Z1758,(R Z5535 u93 93),Z1758,Z1758⟩,⟨Z2668,Z6727,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),Z4294,Z7639,(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5200,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u7 Z1993 7),(R Z5653 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6815,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z486,(R Z4476 u100 100),Z486,Z486⟩,⟨Z1182,Z5317,Z1182,Z1182⟩,⟨Z2255,Z5986,Z2255,Z2255⟩,⟨Z3430,Z6932,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),(R Z4787 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5410,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6366,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3750,Z7120,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4069,Z7436,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z845 65),(R Z4968 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5574 u93 93),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u84 Z2705 84),Z6745,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z342 7),Z4342,Z7710,(R u7 Z342 7)⟩,⟨Z1046,(R Z5227 u93 93),Z1046,Z1046⟩,⟨(R u57 Z2102 57),(R (R Z5683 u100 100) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3118 u123 123) u128 128),Z6836,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R u107 Z529 107),Z4562,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1223,(R Z5337 u93 93),Z1223,Z1223⟩,⟨Z2281,Z6058,Z2281,Z2281⟩,⟨Z3503,Z6980,Z3503,Z3503⟩⟩,⟨⟨(R Z699 u94 94),(R Z4820 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6466,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3800,Z7161,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7219,(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z4861,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5488,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,Z6626,Z2612,Z2612⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4207 u100 100),Z7506,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z904 84),(R Z4995 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,(R Z5604 u117 117),Z1902,Z1902⟩,⟨Z2848,Z6779,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4407 u93 93) u117 117),Z7806,(R u65 Z422 65)⟩,⟨Z1118,(R Z5253 u100 100),Z1118,Z1118⟩,⟨Z2171,Z5744,Z2171,Z2171⟩,⟨Z3335,Z6878,Z3335,Z3335⟩⟩,⟨⟨Z577,(R Z4696 u117 117),Z577,Z577⟩,⟨Z1322,(R Z5361 u100 100),Z1322,Z1322⟩,⟨(R u126 Z2382 126),Z6178,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,Z7045,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R Z3959 u117 117),Z7288,Z35⟩,⟨Z783,Z4922,Z783,Z783⟩,⟨Z1718,(R Z5518 u93 93),Z1718,Z1718⟩,⟨Z2649,Z6713,Z2649,Z2649⟩⟩,⟨⟨Z294,(R Z4266 u100 100),Z7581,Z294⟩,⟨(R u84 Z947 84),Z5040,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1956,(R Z5634 u117 117),Z1956,Z1956⟩,⟨(R u104 Z2916 104),Z6799,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z470,Z4452,Z470,Z470⟩,⟨(R u7 Z1148 7),Z5300,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2226 107),Z5855,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨Z599,Z4748,Z599,Z599⟩,⟨(R u92 Z1421 92),Z5394,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2431,Z6298,Z2431,Z2431⟩,⟨Z3675,Z7080,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,Z7398,(R u65 Z67 65)⟩,⟨Z807,Z4949,Z807,Z807⟩,⟨(R Z1762 u100 100),(R Z5544 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2674,Z6731,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),(R Z4299 u117 117),Z7663,(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5204 u117 117),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u104 Z2070 104),(R (R Z5659 u100 100) u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6820,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z490,(R Z4492 u100 100),Z490,Z490⟩,⟨(R Z1205 u20 20),(R Z5323 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2259,Z6006,Z2259,Z2259⟩,⟨Z3445,Z6939,Z3445,Z3445⟩⟩,⟨⟨(R u30 Z655 30),Z4794,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1461,(R Z5418 u93 93),Z1461,Z1461⟩,⟨(R u104 Z2489 104),Z6386,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3756,Z7146,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z159,Z4084,Z7461,Z159⟩,⟨(R u65 Z853 65),(R Z4973 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5579 u93 93),Z1826,Z1826⟩,⟨Z2735,Z6749,Z2735,Z2735⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4352,Z7719,(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5690 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6850,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z540,Z4582,Z540,Z540⟩,⟨(R u84 Z1227 84),Z5342,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,Z6086,Z2310,Z2310⟩,⟨Z3519,Z6989,Z3519,Z3519⟩⟩,⟨⟨(R Z704 u94 94),(R Z4826 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u127 Z1586 127),(R Z5439 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3806,Z7173,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,Z7240,(R u65 Z22 65)⟩,⟨(R u71 Z749 71),Z4865,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6646,Z2620,Z2620⟩⟩,⟨⟨Z267,Z4236,Z7518,Z267⟩,⟨Z908,(R Z4999 u100 100),Z908,Z908⟩,⟨(R (R Z1923 u103 103) u117 117),Z5611,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u127 Z2860 127),Z6785,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4415 u93 93),Z7815,(R u65 Z430 65)⟩,⟨(R Z1126 u94 94),Z5258,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,Z5776,Z2180,Z2180⟩,⟨Z3352,Z6883,Z3352,Z3352⟩⟩,⟨⟨Z581,Z4724,Z581,Z581⟩,⟨Z1358,(R Z5369 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2390 126),Z6206,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3649,Z7051,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3976,Z7300,(R u1 Z39 1)⟩,⟨Z791,Z4935,Z791,Z791⟩,⟨Z1729,(R (R Z5524 u93 93) u100 100),Z1729,Z1729⟩,⟨Z2658,Z6717,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),Z4273,Z7610,(R u7 Z304 7)⟩,⟨(R u84 Z997 84),(R Z5052 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1963 104),(R Z5639 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2939 57),Z6805,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z478,Z4458,Z478,Z478⟩,⟨(R u71 Z1163 71),Z5305,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 Z2236 107) u123 123),Z5954,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3412,Z6903,Z3412,Z3412⟩⟩,⟨⟨Z621,Z4771,Z621,Z621⟩,⟨(R u92 Z1427 92),Z5400,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6326,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3710,Z7092,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,Z7404,(R u65 Z71 65)⟩,⟨Z811,(R Z4954 u100 100),Z811,Z811⟩,⟨Z1768,(R Z5549 u93 93),Z1768,Z1768⟩,⟨Z2683,Z6735,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z330 71),Z4306,Z7672,(R u71 Z330 71)⟩,⟨(R u84 Z1015 84),Z5209,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5665 u100 100),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z3022 57),Z6826,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,(R Z4504 u100 100),Z496,Z496⟩,⟨Z1212,(R (R Z5328 u93 93) u100 100),Z1212,Z1212⟩,⟨(R Z2264 u43 43),Z6026,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3471,Z6952,Z3471,Z3471⟩⟩,⟨⟨(R u30 Z669 30),Z4800,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5423 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u104 Z2498 104),Z6414,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3762,Z7151,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4102,Z7466,(R Z165 u20 20)⟩,⟨Z882,(R Z4977 u93 93),Z882,Z882⟩,⟨Z1833,(R Z5587 u100 100),Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),Z6755,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4371 u93 93),Z7769,(R u71 Z368 71)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z5696 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6859,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z550,Z4644,Z550,Z550⟩,⟨(R u57 Z1242 57),Z5347,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6110,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z7014,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R Z4834 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1598 127),(R Z5444 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6522,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3824,Z7187,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,Z7200,(R u1 Z7 1)⟩,⟨(R u7 Z722 7),(R Z4844 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u92 Z1637 92),(R Z5452 u100 100),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2598,Z6586,Z2598,Z2598⟩⟩,⟨⟨Z194,Z4190,Z7475,Z194⟩,⟨(R u84 Z894 84),Z4985,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1844 u40 40),(R Z5593 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 Z2816 126),Z6761,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4383 u93 93),Z7783,(R u1 Z392 1)⟩,⟨(R u30 Z1087 30),Z5244,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2151,(R Z5705 u100 100),Z2151,Z2151⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩,⟨⟨Z559,Z4674,Z559,Z559⟩,⟨(R u121 Z1276 121),(R Z5353 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z6134,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3572,Z7023,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z7268,(R u65 Z28 65)⟩,⟨Z771,Z4887,Z771,Z771⟩,⟨(R u65 Z1701 65),(R Z5510 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z6670,Z2634,Z2634⟩⟩,⟨⟨Z272,Z4254,Z7549,Z272⟩,⟨Z928,Z5016,Z928,Z928⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5625,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6791,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z453,(R Z4424 u100 100),Z7828,Z453⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z5817,Z2188,Z2188⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R u92 Z586 92),Z4738,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1370 92),Z5377,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2401,Z6230,Z2401,Z2401⟩,⟨Z3661,Z7065,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,Z7370,(R u1 Z44 1)⟩,⟨Z798,Z4941,Z798,Z798⟩,⟨Z1755,(R (R Z5529 u93 93) u100 100),Z1755,Z1755⟩,⟨(R Z2665 u123 123),Z6723,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z4286,Z7627,(R u7 Z315 7)⟩,⟨(R u84 Z1002 84),(R Z5196 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6811,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,(R Z4472 u100 100),Z483,Z483⟩,⟨(R u71 Z1172 71),Z5314,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨Z3425,Z6913,Z3425,Z3425⟩⟩,⟨⟨Z647,Z4784,Z647,Z647⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5406,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6350,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3735,Z7107,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4062,Z7421,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z827 1),Z4963,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1790 u43 43),(R Z5570 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2697,Z6741,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z337 7),(R Z4316 u93 93),Z7705,(R u7 Z337 7)⟩,⟨Z1038,(R (R Z5223 u93 93) u100 100),Z1038,Z1038⟩,⟨Z2083,(R Z5670 u100 100),Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6832,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4535,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1220 84),(R Z5334 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2275 107),Z6046,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3498,Z6969,Z3498,Z3498⟩⟩,⟨⟨Z691,(R (R Z4814 u93 93) u100 100),Z691,Z691⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5428 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2518 57),Z6442,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,Z7157,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z7207,(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z4849,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5470,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2608,Z6614,Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4199 u93 93),Z7488,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z901 84),Z4989,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1894,Z5598,Z1894,Z1894⟩,⟨Z2826,Z6770,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),(R Z4400 u93 93),Z7801,(R u65 Z415 65)⟩,⟨Z1108,(R Z5250 u100 100),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),Z5726,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩,⟨⟨Z573,Z4686,Z573,Z573⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5358 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2347 u125 125),Z6162,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3609,Z7034,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3935,Z7274,(R u65 Z32 65)⟩,⟨Z779,(R Z4899 u117 117),Z779,Z779⟩,⟨Z1712,(R Z5515 u93 93),Z1712,Z1712⟩,⟨Z2643,Z6702,Z2643,Z2643⟩⟩,⟨⟨Z290,(R Z4260 u93 93),Z7562,Z290⟩,⟨(R Z941 u20 20),Z5034,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1952 104),Z5629,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u104 Z2910 104),Z6795,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z461,Z4447,Z7838,Z461⟩,⟨(R u7 Z1143 7),Z5290,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2220 107),Z5841,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R u92 Z591 92),Z4745,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1379,Z5391,Z1379,Z1379⟩,⟨(R (R Z2427 u43 43) u63 63),Z6270,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3670,Z7076,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,Z7379,(R u65 Z64 65)⟩,⟨Z804,Z4946,Z804,Z804⟩,⟨(R Z1759 u100 100),(R (R Z5538 u93 93) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2669,Z6728,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),Z4295,Z7640,(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5201,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1995 7),(R Z5655 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6816,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z487,(R Z4484 u100 100),Z487,Z487⟩,⟨Z1197,Z5319,Z1197,Z1197⟩,⟨Z2256,Z5994,Z2256,Z2256⟩,⟨Z3434,Z6933,Z3434,Z3434⟩⟩,⟨⟨Z652,Z4789,Z652,Z652⟩,⟨(R u92 Z1439 92),(R Z5412 u117 117),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u104 Z2482 104),Z6370,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3752,Z7121,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,Z7437,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z847 65),(R Z4969 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5575 u93 93),Z1820,Z1820⟩,⟨(R u84 Z2707 84),Z6746,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z361 71),Z4347,Z7712,(R u71 Z361 71)⟩,⟨Z1049,(R Z5228 u93 93),Z1049,Z1049⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5685 u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3204 126),Z6837,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4566,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1224,(R Z5338 u93 93),Z1224,Z1224⟩,⟨Z2287,Z6070,Z2287,Z2287⟩,⟨Z3505,Z6984,Z3505,Z3505⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4822 u93 93) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1554,Z5436,Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6478,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3801,Z7167,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7220,(R u65 Z19 65)⟩,⟨(R u71 Z745 71),Z4862,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z5490 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6630,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4208 u100 100),Z7508,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z905 84),(R Z4996 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1919 u103 103),Z5605,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2850 u63 63),Z6780,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4408 u93 93) u117 117),Z7812,(R u65 Z424 65)⟩,⟨Z1121,(R (R Z5254 u100 100) u117 117),Z1121,Z1121⟩,⟨Z2173,Z5768,Z2173,Z2173⟩,⟨Z3337,Z6879,Z3337,Z3337⟩⟩,⟨⟨(R u92 Z578 92),Z4702,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1328 92),Z5363,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u126 Z2384 126),Z6182,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3644,Z7046,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3966,Z7289,(R u1 Z36 1)⟩,⟨Z785,(R Z4923 u93 93),Z785,Z785⟩,⟨Z1723,(R Z5519 u93 93),Z1723,Z1723⟩,⟨Z2651,Z6714,Z2651,Z2651⟩⟩,⟨⟨Z295,(R Z4267 u100 100),Z7605,Z295⟩,⟨(R u84 Z950 84),Z5042,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,Z5635,Z1957,Z1957⟩,⟨(R u104 Z2920 104),Z6800,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z472,(R Z4453 u117 117),Z472,Z472⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2228 107),Z5860,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨Z609,Z4749,Z609,Z609⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5395,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6306,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3677,Z7083,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,Z7400,(R u65 Z68 65)⟩,⟨Z808,Z4950,Z808,Z808⟩,⟨Z1763,(R Z5545 u93 93),Z1763,Z1763⟩,⟨Z2677,Z6732,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z325 71),(R Z4300 u117 117),Z7667,(R u71 Z325 71)⟩,⟨(R u84 Z1012 84),Z5205,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z2071 104),(R Z5660 u100 100),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6821,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z491,(R Z4494 u100 100),Z491,Z491⟩,⟨(R Z1207 u20 20),Z5324,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2260,Z6014,Z2260,Z2260⟩,⟨Z3446,Z6940,Z3446,Z3446⟩⟩,⟨⟨Z657,(R Z4795 u117 117),Z657,Z657⟩,⟨(R Z1473 u61 61),(R (R Z5419 u93 93) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u104 Z2491 104),Z6390,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3757,Z7148,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4094,Z7462,(R Z162 u20 20)⟩,⟨(R u65 Z854 65),(R Z4974 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R (R Z5581 u93 93) u117 117),Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z6750,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4358,Z7720,(R u71 Z365 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5232 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5691 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u127 Z3257 127),Z6852,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z546,Z4584,Z546,Z546⟩,⟨Z1228,Z5344,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),Z6090,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,Z7009,Z3524,Z3524⟩⟩,⟨⟨Z705,Z4828,Z705,Z705⟩,⟨(R u127 Z1588 127),Z5440,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2576,Z6506,Z2576,Z2576⟩,⟨Z3808,Z7175,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7241,(R u65 Z23 65)⟩,⟨(R u71 Z751 71),Z4866,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5499 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6650,Z2623,Z2623⟩⟩,⟨⟨Z268,Z4243,Z7532,Z268⟩,⟨Z909,(R Z5000 u100 100),Z909,Z909⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨(R u127 Z2869 127),Z6786,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4416 u93 93),Z7817,(R u65 Z431 65)⟩,⟨(R Z1127 u94 94),(R Z5264 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,Z5777,Z2183,Z2183⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩,⟨⟨(R u92 Z582 92),Z4734,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R Z1363 u28 28),Z5370,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),Z6210,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,Z7053,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3982,Z7305,(R u1 Z40 1)⟩,⟨Z794,Z4937,Z794,Z794⟩,⟨Z1731,(R (R Z5525 u93 93) u100 100),Z1731,Z1731⟩,⟨(R Z2660 u123 123),Z6718,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z305 7),Z4274,Z7611,(R u7 Z305 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5054,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u104 Z1965 104),Z5640,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2940 57),Z6806,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z479,Z4460,Z479,Z479⟩,⟨(R u71 Z1165 71),(R Z5307 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 Z2238 107) u123 123),Z5958,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3413,Z6905,Z3413,Z3413⟩⟩,⟨⟨Z625,(R Z4772 u100 100),Z625,Z625⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5401,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u107 Z2440 107),Z6334,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3712,Z7099,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,Z4054,Z7409,Z88⟩,⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R Z5560 u93 93),Z1771,Z1771⟩,⟨(R Z2688 u20 20),Z6736,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4307,Z7674,(R (R u71 Z333 71) u103 103)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5210 u100 100),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5666 u100 100),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u57 Z3033 57),Z6827,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,(R Z4508 u100 100),Z499,Z499⟩,⟨(R u84 Z1213 84),(R Z5329 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2269 107),Z6030,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3472,Z6953,Z3472,Z3472⟩⟩,⟨⟨Z680,(R Z4801 u100 100),Z680,Z680⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5424 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2503 u128 128),Z6418,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3763,Z7152,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4103,Z7468,(R Z166 u20 20)⟩,⟨(R Z885 u20 20),(R Z4979 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1834,(R Z5588 u100 100),Z1834,Z1834⟩,⟨(R u126 Z2809 126),Z6756,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4372 u93 93),Z7772,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u30 Z1078 30),Z5239,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2128 121),(R (R Z5698 u100 100) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6860,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z551,Z4650,Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z5348 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),Z6114,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3548,Z7016,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),Z4836,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1600 u93 93),(R Z5446 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2589,Z6526,Z2589,Z2589⟩,⟨Z3825,Z7189,Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36841 ok36841)
