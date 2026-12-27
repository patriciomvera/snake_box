import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s23765 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 112162400469046) (lf 155659) (lf 155659)) (node (lf 3959873587) (lf 1117019159478976576) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 7305631313796454940698) (lf 52232909840411) (lf 52232909840411)) (lf 140203706269886)) (node (node (lf 1187857) (lf 139652204838996) (lf 1187857) (lf 1187857)) (node (lf 175926223028256) (lf 8855392030659290234956) (lf 175926223028256) (lf 175926223028256)) (lf 6913040483) (lf 3293511)) (node (node (lf 12416393365) (lf 1144014369366540342) (lf 12416393365) (lf 12416393365)) (node (lf 8043708269824413548682) (lf 8855473103149164445786) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130857655943338) (lf 3506547)) (node (node (lf 12013838499) (lf 1117012562409111610) (lf 12013838499) (lf 12013838499)) (node (lf 5704933443) (lf 7674539165976971395084) (lf 5704933443) (lf 5704933443)) (lf 1007699) (lf 1008926172627337306))) (node (node (node (lf 873787397950750852) (lf 14630469690) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 34638307581975) (lf 963886874261880904) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 1071957877122252832) (lf 6241869901) (lf 6241869901)) (lf 3260687)) (node (node (lf 5570207763) (lf 125359358771296) (lf 5570207763) (lf 5570207763)) (node (lf 1613893) (lf 8855464088253328293964) (lf 1613893) (lf 1613893)) (lf 13134604257418382426180) (lf 3490133)) (node (node (lf 2214813709) (lf 9371927874227233570870) (lf 2214813709) (lf 2214813709)) (node (lf 936861435992506508) (lf 9150639029324633423974) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826572574767) (lf 3473789)) (node (node (lf 6912663591) (lf 112155286896704) (lf 6912663591) (lf 6912663591)) (node (lf 12544308438262509879364) (lf 891813890684928012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8523817079) (lf 136349643374616))) (node (node (node (lf 581639) (lf 15704342592) (lf 581639) (lf 581639)) (node (lf 9076653869361651925142) (lf 1008926169741606984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 8781505959779352690736) (lf 69825364451415) (lf 69825364451415)) (lf 3227943)) (node (node (lf 5704425477) (lf 136355548954736) (lf 5704425477) (lf 5704425477)) (node (lf 1026937276964839618) (lf 9150566961834990714964) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16577847527) (lf 3440993)) (node (node (lf 6375858207) (lf 126450682822714) (lf 6375858207) (lf 6375858207)) (node (lf 16040730831) (lf 104465953628222) (lf 16040730831) (lf 16040730831)) (lf 131407411994799) (lf 524299)) (node (node (lf 128654538793098) (lf 1035940071326974016) (lf 128654538793098) (lf 128654538793098)) (node (lf 14967038163) (lf 7010501419716539875348) (lf 14967038163) (lf 14967038163)) (lf 16577781975) (lf 1026904284635594776))) (node (node (node (lf 9887797105876965343236) (lf 117661435084876) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35738356244535) (lf 1144039658134208584) (lf 35738356244535) (lf 35738356244535)) (lf 8265145767599913156766) (lf 3473723)) (node (node (lf 118209782161559) (lf 963870381587300406) (lf 118209782161559) (lf 118209782161559)) (node (lf 126458200121538) (lf 9371927891819419615318) (lf 126458200121538) (lf 126458200121538)) (lf 16108011748) (lf 3457387)) (node (node (lf 4362346513) (lf 1026932871938015290) (lf 4362346513) (lf 4362346513)) (node (lf 101553901350691461298454544) (lf 7010429357724455305228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1657386792662171696) (lf 17046683659)) (node (node (lf 16040452267) (lf 1026940568519524416) (lf 16040452267) (lf 16040452267)) (node (lf 16711950551) (lf 828750302432985110) (lf 16711950551) (lf 16711950551)) (lf 1007709) (lf 9150503878454858579992)))) (node (node (node (node (lf 548883) (lf 123157516910646) (lf 548883) (lf 548883)) (node (lf 12282388643) (lf 1117024657037197376) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 891813891624452122) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260675)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (node (lf 5033730115) (lf 8855401037858544992332) (lf 5033730115) (lf 5033730115)) (lf 15504023779) (lf 3244363)) (node (node (lf 1515673) (lf 8412634131997808754742) (lf 1515673) (lf 1515673)) (node (lf 1679437) (lf 9150666044325327929434) (lf 1679437) (lf 1679437)) (lf 7315742821) (lf 3408249)) (node (node (lf 15235080355) (lf 1144037459110920250) (lf 15235080355) (lf 15235080355)) (node (lf 14430150867) (lf 7231844329804901122060) (lf 14430150867) (lf 14430150867)) (lf 111830139851395718072385586) (lf 1117021359777448042))) (node (node (node (lf 1155205) (lf 15704342586) (lf 1155205) (lf 1155205)) (node (lf 11437512780695877238806) (lf 1035944469373550664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794717) (lf 8191237162221244547104) (lf 794717) (lf 794717)) (lf 3227927)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (node (lf 55530505183301) (lf 9150621000632472748108) (lf 55530505183301) (lf 55530505183301)) (lf 15369789637) (lf 3490135)) (node (node (lf 6241394709) (lf 9371981917422762115126) (lf 6241394709) (lf 6241394709)) (node (lf 5436465227) (lf 9372063010803357253738) (lf 5436465227) (lf 5436465227)) (lf 110620845065368920025317422) (lf 3383707)) (node (node (lf 126455515504802) (lf 123151745351744) (lf 126455515504802) (lf 126455515504802)) (node (lf 12544308438262509764628) (lf 8781587004781436207116) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8523800679) (lf 7527091320773662916632))) (node (node (node (lf 1245316) (lf 13690830920) (lf 1245316) (lf 1245316)) (node (lf 12416639129) (lf 1080983764853276744) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195735) (lf 999906881764573252) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)) (node (node (lf 14295441557) (lf 100060390441014) (lf 14295441557) (lf 14295441557)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 3375461)) (node (node (lf 14966595743) (lf 112155286896698) (lf 14966595743) (lf 14966595743)) (node (lf 14966972615) (lf 936859781019861066) (lf 14966972615) (lf 14966972615)) (lf 140203773452463) (lf 1138760)) (node (node (lf 3288719399) (lf 981901273039798336) (lf 3288719399) (lf 3288719399)) (node (lf 16577716439) (lf 828759098391920660) (lf 16577716439) (lf 16577716439)) (lf 2039929) (lf 918817891968155672))) (node (node (node (lf 81605370723245044590002182) (lf 126457528238156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823216705591) (lf 1144040757645852744) (lf 69823216705591) (lf 69823216705591)) (lf 1843297) (lf 3350935)) (node (node (lf 963870386017198226) (lf 1116992771199598646) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 180325276262468) (lf 9371972927815693402198) (lf 180325276262468) (lf 180325276262468)) (lf 1925227) (lf 3285391)) (node (node (lf 123705863954585) (lf 963886874261880890) (lf 123705863954585) (lf 123705863954585)) (node (lf 123709085556881) (lf 7674512144379207122956) (lf 123709085556881) (lf 123709085556881)) (lf 132507191877809) (lf 131950724382784)) (node (node (lf 1450033) (lf 1117012562409111616) (lf 1450033) (lf 1450033)) (node (lf 15101239449) (lf 855785094336987158) (lf 15101239449) (lf 15101239449)) (lf 1711434936395595868) (lf 8412697165899917639704)))) (node (node (node (node (lf 1335429) (lf 131953610063926) (lf 1335429) (lf 1335429)) (node (lf 12013838485) (lf 963882476215304264) (lf 12013838485) (lf 12013838485)) (node (lf 120410684874907) (lf 6494019613846566944800) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 11879456909) (lf 139652339056726) (lf 11879456909) (lf 11879456909)) (node (lf 14161584323) (lf 8412697194487219961932) (lf 14161584323) (lf 14161584323)) (lf 15772475619) (lf 3178833)) (node (node (lf 50031738740763) (lf 9150539923744552026166) (lf 50031738740763) (lf 50031738740763)) (node (lf 59928551710789) (lf 9150621011627589025888) (lf 59928551710789) (lf 59928551710789)) (lf 7315693645) (lf 3506553)) (node (node (lf 1351717) (lf 1117019159478976570) (lf 1351717) (lf 1351717)) (node (lf 14698602707) (lf 828753600296828940) (lf 14698602707) (lf 14698602707)) (lf 1859795) (lf 10201071640))) (node (node (node (lf 10000375941) (lf 589888) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091751) (lf 1144030862041055304) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 8191291205416773091360) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 12013723795) (lf 136354743648356) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 9150666036628746534988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3473755)) (node (node (lf 1279072873855746060) (lf 9372026953419035902006) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 5302214727) (lf 936833392740794394) (lf 5302214727) (lf 5302214727)) (lf 140203907735787) (lf 3506559)) (node (node (lf 162730942447652) (lf 131948912115776) (lf 162730942447652) (lf 162730942447652)) (node (lf 14295802005) (lf 7231817312605183361044) (lf 14295802005) (lf 14295802005)) (lf 7986798647) (lf 83567716024344))) (node (node (node (lf 352267) (lf 15033172040) (lf 352267) (lf 352267)) (node (lf 34638576115755) (lf 1053965465221333064) (lf 34638576115755) (lf 34638576115755)) (node (lf 140202833862863) (lf 8781560015069509140550) (lf 140202833862863) (lf 140202833862863)) (lf 3359031)) (node (node (lf 47832447000599) (lf 981884780365168694) (lf 47832447000599) (lf 47832447000599)) (node (lf 56630687883331) (lf 8855491114249139077204) (lf 56630687883331) (lf 56630687883331)) (lf 135805726941351) (lf 3506533)) (node (node (lf 12819095703) (lf 123151745351738) (lf 12819095703) (lf 12819095703)) (node (lf 53331750395977) (lf 5534689831825006821388) (lf 53331750395977) (lf 53331750395977)) (lf 9372026984762365821102) (lf 14227767307)) (node (node (lf 4228243495) (lf 1053958868151468096) (lf 4228243495) (lf 4228243495)) (node (lf 16577650839) (lf 891813891221798932) (lf 16577650839) (lf 16577650839)) (lf 25233924212) (lf 1008889885857742872))) (node (node (node (lf 1695889) (lf 139651667968076) (lf 1695889) (lf 1695889)) (node (lf 140200551833759) (lf 1117024657037197384) (lf 140200551833759) (lf 140200551833759)) (lf 12986944728738600452128) (lf 3473729)) (node (node (lf 153933775577110) (lf 963870381587365942) (lf 153933775577110) (lf 153933775577110)) (node (lf 99740291233317385788735498) (lf 9372062999808240975958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 109412288176133265261609002) (lf 3408241)) (node (node (lf 123156108132504) (lf 1053958868151468090) (lf 123156108132504) (lf 123156108132504)) (node (lf 1008921229322190992) (lf 7231799293808627335180) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 958563) (lf 131948912115723)) (node (node (lf 7583834161) (lf 1117015860944044096) (lf 7583834161) (lf 7583834161)) (node (lf 123159665344664) (lf 7453367393773962166294) (lf 123159665344664) (lf 123159665344664)) (lf 14093884496544902529086) (lf 9150593950447406153752)))) (node (node (node (node (lf 1597579) (lf 589882) (lf 1597579) (lf 1597579)) (node (lf 1351829) (lf 1035940071326974024) (lf 1351829) (lf 1351829)) (node (lf 120410617757850) (lf 8781442900588476366880) (lf 120410617757850) (lf 120410617757850)) (lf 3178765)) (node (node (lf 1712273) (lf 128657491050586) (lf 1712273) (lf 1712273)) (node (lf 15235342531) (lf 8412724216084984234060) (lf 15235342531) (lf 15235342531)) (lf 15772442787) (lf 3375445)) (node (node (lf 119857371897994) (lf 8265123229802647207990) (lf 119857371897994) (lf 119857371897994)) (node (lf 100344827939109294114947140) (lf 8855491123045232099428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826572574827) (lf 3375485)) (node (node (lf 125355399856260) (lf 1144042956669141050) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569875) (lf 7231916387398939181068) (lf 14698569875) (lf 14698569875)) (lf 991349) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 14630469696) (lf 13221666949) (lf 13221666949)) (node (lf 105015642742935) (lf 1035945568885194824) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034719) (lf 7010555475006696325162) (lf 53332690034719) (lf 53332690034719)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377247941) (lf 8265123246295321624660) (lf 125908377247941) (lf 125908377247941)) (lf 13208400238163494748198) (lf 3318163)) (node (node (lf 6375612447) (lf 116553870213178) (lf 6375612447) (lf 6375612447)) (node (lf 7449862223) (lf 101166881873968) (lf 7449862223) (lf 7449862223)) (lf 140203907735759) (lf 12214255627)) (node (node (lf 10994520702000933650442) (lf 963882476215304256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 52232641372183) (lf 7010483405318030360596) (lf 52232641372183) (lf 52232641372183)) (lf 16712130743) (lf 1143997876692008984))) (node (node (node (lf 1400971) (lf 16107044936) (lf 1400971) (lf 1400971)) (node (lf 11585104751532957909018) (lf 1035953265466703944) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 140202699612319) (lf 3522871)) (node (node (lf 84023517546408279781031942) (lf 1144014369366425654) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 127008023044291) (lf 9372062998708729348180) (lf 127008023044291) (lf 127008023044291)) (lf 16712081639) (lf 3457383)) (node (node (lf 4362346527) (lf 131948912115770) (lf 4362346527) (lf 4362346527)) (node (lf 62128917192777) (lf 6124985642184786214924) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946257) (lf 15704612970)) (node (node (lf 12819243183) (lf 1080981565829988416) (lf 12819243183) (lf 12819243183)) (node (lf 9076798001593970114710) (lf 7674737328758622568468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007723) (lf 1080947480969412632))) (node (node (node (lf 1433759) (lf 126458065109076) (lf 1433759) (lf 1433759)) (node (lf 139650795946142) (lf 8265096220299510841420) (lf 139650795946142) (lf 139650795946142)) (lf 123710025113761) (lf 3195205)) (node (node (lf 12416393367) (lf 1035927976699035702) (lf 12416393367) (lf 12416393367)) (node (lf 129206375243971) (lf 9150593986731289870426) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962027) (lf 3359091)) (node (node (lf 2886000675) (lf 1117010363385823290) (lf 2886000675) (lf 2886000675)) (node (lf 1080987069898653840) (lf 828747003226963980) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 974947) (lf 1080976068271767563)) (node (node (lf 16107577518) (lf 1117018059967332416) (lf 16107577518) (lf 16107577518)) (node (lf 1794139) (lf 8781587010278994346006) (lf 1794139) (lf 1794139)) (lf 140203773386943) (lf 9372062965723380514840))))) (node (node (node (node (node (lf 286731) (lf 116560447045686) (lf 286731) (lf 286731)) (node (lf 1499315) (lf 1144040757645852736) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357961290) (lf 7674566195271317061658) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1148553160883421374)) (node (node (lf 3288473613) (lf 119861129461846) (lf 3288473613) (lf 3288473613)) (node (lf 1441187619047604256) (lf 9150539935839179931724) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7181475939) (lf 3342663)) (node (node (lf 12416458905) (lf 7822338321638029361206) (lf 12416458905) (lf 12416458905)) (node (lf 8634004080183119200394) (lf 9150621008329054142554) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 129207784521898) (lf 3539315)) (node (node (lf 15235063971) (lf 1144034160575987770) (lf 15235063971) (lf 15235063971)) (node (lf 6107619411) (lf 6493974566855176880140) (lf 6107619411) (lf 6107619411)) (lf 811091) (lf 1080990363735162982))) (node (node (node (lf 4630618117) (lf 15033172026) (lf 4630618117) (lf 4630618117)) (node (lf 11437260579116744491030) (lf 981901273039798344) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761947) (lf 7231979448788838760480) (lf 761947) (lf 761947)) (lf 3293455)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (node (lf 55530236715075) (lf 9150611993433217990732) (lf 55530236715075) (lf 55530236715075)) (lf 13134604257418382426148) (lf 3539285)) (node (node (lf 6241394715) (lf 9150593966940080570422) (lf 6241394715) (lf 6241394715)) (node (lf 114362968260748) (lf 9150666050922397696102) (lf 114362968260748) (lf 114362968260748)) (lf 69826438324327) (lf 3506557)) (node (node (lf 88859811120685952352403462) (lf 116553870278720) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262509879316) (lf 936849886958714892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121147495) (lf 819738698957897752))) (node (node (node (lf 10268844165) (lf 16107044928) (lf 10268844165) (lf 10268844165)) (node (lf 9076626847213796245654) (lf 1026940568519524424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938719) (lf 882809992917844030) (lf 52232909938719) (lf 52232909938719)) (lf 3260711)) (node (node (lf 10268876947) (lf 139654083887216) (lf 10268876947) (lf 10268876947)) (node (lf 954875284410613892) (lf 9371927890719907987540) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040911047) (lf 3490145)) (node (node (lf 10805829787) (lf 128649974513722) (lf 10805829787) (lf 10805829787)) (node (lf 13893198023) (lf 114361558278224) (lf 13893198023) (lf 13893198023)) (lf 140203773485263) (lf 1138752)) (node (node (lf 128654337392778) (lf 1117004865827602496) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430134471) (lf 828753600833699860) (lf 14430134471) (lf 14430134471)) (lf 16577781943) (lf 1053925882802470936))) (node (node (node (lf 79174300680324) (lf 119860458373196) (lf 79174300680324) (lf 79174300680324)) (node (lf 35738356244527) (lf 1053968763756265544) (lf 35738356244527) (lf 35738356244527)) (lf 9371954918371161194654) (lf 3506491)) (node (node (lf 118209782145171) (lf 981884780365217846) (lf 118209782145171) (lf 118209782145171)) (node (lf 126458200178887) (lf 8855446079352376918102) (lf 126458200178887) (lf 126458200178887)) (lf 16644882660) (lf 3506539)) (node (node (lf 6509830161) (lf 1080976068271767610) (lf 6509830161) (lf 6509830161)) (node (lf 123709085573325) (lf 7231790286609372577804) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792527724592) (lf 1144014369366392839)) (node (node (lf 12819226791) (lf 1035947767908483136) (lf 12819226791) (lf 12819226791)) (node (lf 15101255833) (lf 6494019608349008805910) (lf 15101255833) (lf 15101255833)) (lf 958573) (lf 9371864807339775852568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125356540198966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388627) (lf 1144046255204073536) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 936849887898239002) (lf 122610245066955) (lf 122610245066955)) (lf 3326211)) (node (node (lf 5436219409) (lf 128657222615126) (lf 5436219409) (lf 5436219409)) (node (lf 5033746499) (lf 9150548943038434689100) (lf 5033746499) (lf 5033746499)) (lf 15772459235) (lf 3342667)) (node (node (lf 1269787) (lf 9150503894947532996662) (lf 1269787) (lf 1269787)) (node (lf 44535388921925) (lf 9372026973210245202010) (lf 44535388921925) (lf 44535388921925)) (lf 7315742797) (lf 3424633)) (node (node (lf 12013887651) (lf 1117018059967332410) (lf 12013887651) (lf 12013887651)) (node (lf 14698586323) (lf 7305631306099873546252) (lf 14698586323) (lf 14698586323)) (lf 2023651) (lf 1144050654123114616))) (node (node (node (lf 1220741) (lf 16107044922) (lf 1220741) (lf 1220741)) (node (lf 11437512784544503480342) (lf 1053958868151468104) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241820749) (lf 7674737335355692335136) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (node (lf 55531042054213) (lf 9371981929517390020684) (lf 55531042054213) (lf 55531042054213)) (lf 15369789605) (lf 3359067)) (node (node (lf 6241394701) (lf 8855491097756464660534) (lf 6241394701) (lf 6241394701)) (node (lf 5436465223) (lf 9372063014101892137072) (lf 5436465223) (lf 5436465223)) (lf 110621361578709332567638062) (lf 3408255)) (node (node (lf 126456052375714) (lf 125351037042752) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916741) (lf 6493929535256949604372) (lf 14295916741) (lf 14295916741)) (lf 8523800663) (lf 9150404799263056248856))) (node (node (node (lf 1245328) (lf 14227767368) (lf 1245328) (lf 1245328)) (node (lf 16711622839) (lf 1117012562409111624) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 1071964475802632260) (lf 140202833862875) (lf 140202833862875)) (lf 3260715)) (node (node (lf 14295408773) (lf 918834384642457654) (lf 14295408773) (lf 14295408773)) (node (lf 1026937276964839556) (lf 8855473099850629562452) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407143526599) (lf 3391845)) (node (node (lf 10671579287) (lf 116553870278714) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 999913474338046032) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017742) (lf 13690830855)) (node (node (lf 7449485359) (lf 1008922871206674496) (lf 7449485359) (lf 7449485359)) (node (lf 14967038103) (lf 7231916391796985692180) (lf 14967038103) (lf 14967038103)) (lf 206716307161204) (lf 954846689523990552))) (node (node (node (lf 1187979) (lf 128656551526476) (lf 1187979) (lf 1187979)) (node (lf 69823216705567) (lf 1080992560946430024) (lf 69823216705567) (lf 69823216705567)) (lf 53332689952801) (lf 3375425)) (node (node (lf 1253401) (lf 1144014369366474806) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 9371981935014948159574) (lf 1663051) (lf 1663051)) (lf 61030211084331) (lf 3309935)) (node (node (lf 123705863905425) (lf 981901273039798330) (lf 123705863905425) (lf 123705863905425)) (node (lf 132505178579089) (lf 8191020978444014092300) (lf 132505178579089) (lf 132505178579089)) (lf 16174948529) (lf 116553870278663)) (node (node (lf 4362477615) (lf 1144034160575987776) (lf 4362477615) (lf 4362477615)) (node (lf 16711852185) (lf 882806692101259286) (lf 16711852185) (lf 16711852185)) (lf 2089087) (lf 8634058094784834912280)))) (node (node (node (node (lf 1597573) (lf 136351656640566) (lf 1597573) (lf 1597573)) (node (lf 1515685) (lf 981896874993221704) (lf 1515685) (lf 1515685)) (node (lf 122060489244874) (lf 8781415878990712094752) (lf 122060489244874) (lf 122060489244874)) (lf 3514795)) (node (node (lf 14026940557) (lf 123159932829786) (lf 14026940557) (lf 14026940557)) (node (lf 15235326147) (lf 8855419052257054507084) (lf 15235326147) (lf 15235326147)) (lf 15504007363) (lf 3244369)) (node (node (lf 50031738707987) (lf 9371900852629469298742) (lf 50031738707987) (lf 50031738707987)) (node (lf 42336231399437) (lf 9150666047623862812768) (lf 42336231399437) (lf 42336231399437)) (lf 13429734148749317144652) (lf 3539321)) (node (node (lf 6778298403) (lf 1144040757645852730) (lf 6778298403) (lf 6778298403)) (node (lf 14430134467) (lf 6494019602851450667020) (lf 14430134467) (lf 14430134467)) (lf 1859763) (lf 10201137176))) (node (node (node (lf 11074117765) (lf 13690830912) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091735) (lf 981902372551442504) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 8781587015776552484896) (lf 53332690034775) (lf 53332690034775)) (lf 3490073)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (node (lf 117111747289283) (lf 9372062994310682837068) (lf 117111747289283) (lf 117111747289283)) (lf 61029808136231) (lf 3490139)) (node (node (lf 2214846491) (lf 9372062982216054931510) (lf 2214846491) (lf 2214846491)) (node (lf 6375989323) (lf 101165808132128) (lf 6375989323) (lf 6375989323)) (lf 132507192090831) (lf 3539327)) (node (node (lf 1400875) (lf 136347495497792) (lf 1400875) (lf 1400875)) (node (lf 117112082825364) (lf 7305604288900155785236) (lf 117112082825364) (lf 117112082825364)) (lf 7986667575) (lf 1053925882802421784))) (node (node (node (lf 614411) (lf 15301640264) (lf 614411) (lf 614411)) (node (lf 34638576050203) (lf 1080987063388209224) (lf 34638576050203) (lf 34638576050203)) (lf 140202833862815) (lf 3408183)) (node (node (lf 84022336846697872777953286) (lf 1035927976698921014) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98530627489893313900199942) (lf 9150639019429028773972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076870067985174806694) (lf 3359079)) (node (node (lf 14966579351) (lf 125351037042746) (lf 14966579351) (lf 14966579351)) (node (lf 62127843418185) (lf 5682263784414951669772) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762097385646) (lf 14362001419)) (node (node (lf 7449600047) (lf 1117009263874179136) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631495) (lf 936849887495585812) (lf 122609976631495) (lf 122609976631495)) (lf 2040055) (lf 1026904284635660312))) (node (node (node (lf 1302667) (lf 119860995244116) (lf 1302667) (lf 1302667)) (node (lf 105015575691422) (lf 1144046255204073544) (lf 105015575691422) (lf 105015575691422)) (lf 1585320401323032608) (lf 3522881)) (node (node (lf 153933775577108) (lf 981884780365283382) (lf 153933775577108) (lf 153933775577108)) (node (lf 113813212455107) (lf 8412724223781565628506) (lf 113813212455107) (lf 113813212455107)) (lf 109412288176133265261412394) (lf 3441009)) (node (node (lf 123156108132496) (lf 1080980466318344250) (lf 123156108132496) (lf 123156108132496)) (node (lf 1080978823360118928) (lf 7453160222693544607756) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 958547) (lf 136348770959432)) (node (node (lf 7583703057) (lf 1035953265466703936) (lf 7583703057) (lf 7583703057)) (node (lf 136353804877976) (lf 7674728322658879438870) (lf 136353804877976) (lf 136353804877976)) (lf 14093884496544902398014) (lf 9150611964845915668504)))) (node (node (node (node (lf 1335443) (lf 13690830906) (lf 1335443) (lf 1335443)) (node (lf 101167016476820) (lf 1053954470104891464) (lf 101167016476820) (lf 101167016476820)) (node (lf 999919527894007962) (lf 882806692772347936) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162383)) (node (node (lf 11879587985) (lf 131956025983066) (lf 11879587985) (lf 11879587985)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (lf 8634112179769926238370) (lf 3391829)) (node (node (lf 119857170497674) (lf 8412697182392592056374) (lf 119857170497674) (lf 119857170497674)) (node (lf 100344827939109294114947084) (lf 9150639028225121796196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856929871) (lf 3391869)) (node (node (lf 1368103) (lf 1117024657037197370) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 8781442889593360089100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958565) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 15033172032) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322647) (lf 1080981565829988424) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 855785096081817648) (lf 69825498701911) (lf 69825498701911)) (lf 3440925)) (node (node (lf 1220629) (lf 131957099724906) (lf 1220629) (lf 1220629)) (node (lf 117111747289221) (lf 8412697198885266473044) (lf 117111747289221) (lf 117111747289221)) (lf 16040911075) (lf 3342687)) (node (node (lf 2080595991) (lf 117653516058682) (lf 2080595991) (lf 2080595991)) (node (lf 14027448523) (lf 101166881923120) (lf 14027448523) (lf 14027448523)) (lf 140203907735727) (lf 12214951990)) (node (node (lf 10994736874783047434250) (lf 981896874993221696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672326) (lf 7231844334202947633172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17114783975) (lf 83567716073496))) (node (node (node (lf 1663115) (lf 16643981384) (lf 1663115) (lf 1663115)) (node (lf 11585104751532957843482) (lf 1053967664244621384) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 140202699579599) (lf 3359035)) (node (node (lf 100615582834835) (lf 100060390490166) (lf 100615582834835) (lf 100615582834835)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (lf 16712081637) (lf 3359083)) (node (node (lf 6509830175) (lf 136347495497786) (lf 6509830175) (lf 6509830175)) (node (lf 101553310987325458780586000) (lf 6272559594774731063308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 62129856716849) (lf 16107266160)) (node (node (lf 16040468655) (lf 1117010363385823296) (lf 16040468655) (lf 16040468655)) (node (lf 15101255893) (lf 8781541973183208931348) (lf 15101255893) (lf 15101255893)) (lf 1007707) (lf 1116976278525247512))) (node (node (node (lf 1695903) (lf 128657088397396) (lf 1695903) (lf 1695903)) (node (lf 1144019320927797406) (lf 8412670172889455689804) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15101206689) (lf 3162439)) (node (node (lf 1253527) (lf 1053942375476953142) (lf 1253527) (lf 1253527)) (node (lf 129207314784459) (lf 8486529214475047567450) (lf 129207314784459) (lf 129207314784459)) (lf 129207851638955) (lf 3391859)) (node (node (lf 3422904355) (lf 1144031961552699450) (lf 3422904355) (lf 3422904355)) (node (lf 1728595) (lf 7010456379322219577356) (lf 1728595) (lf 1728595)) (lf 974931) (lf 1117004865827602439)) (node (node (lf 131953275027600) (lf 1144039658134208576) (lf 131953275027600) (lf 131953275027600)) (node (lf 51133398278171) (lf 828750302701420570) (lf 51133398278171) (lf 51133398278171)) (lf 140204243271902) (lf 12214288438))))) (node (node (node (node (node (lf 548875) (lf 117659958689846) (lf 548875) (lf 548875)) (node (lf 1466531) (lf 1080992560946430016) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961242) (lf 828753601236353050) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195139)) (node (node (lf 5435957261) (lf 123159664394326) (lf 5435957261) (lf 5435957261)) (node (lf 175926222913568) (lf 9371900864724097204300) (lf 175926222913568) (lf 175926222913568)) (lf 6778806339) (lf 3457353)) (node (node (lf 1319065) (lf 7896125297933001785398) (lf 1319065) (lf 1319065)) (node (lf 8634058124478226456714) (lf 8855491117547673960538) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1071985919098699946) (lf 3252619)) (node (node (lf 11476983971) (lf 1035951066443415610) (lf 11476983971) (lf 11476983971)) (node (lf 6107586627) (lf 828750301761896460) (lf 6107586627) (lf 6107586627)) (lf 811059) (lf 1117019160754192486))) (node (node (node (lf 4630683653) (lf 15301640250) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 1008922871206674504) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 7305766425083811184672) (lf 6510321749) (lf 6510321749)) (lf 3326223)) (node (node (lf 5570256915) (lf 128657893703776) (lf 5570256915) (lf 5570256915)) (node (lf 55530505150531) (lf 9371972922318135263308) (lf 55530505150531) (lf 55530505150531)) (lf 13134604253569890156580) (lf 3359063)) (node (node (lf 1812111373) (lf 9150611981338590085174) (lf 1812111373) (lf 1812111373)) (node (lf 112713499443340) (lf 9372063008604333998182) (lf 112713499443340) (lf 112713499443340)) (lf 61030076833839) (lf 3539325)) (node (node (lf 127005875298467) (lf 117653516124224) (lf 127005875298467) (lf 127005875298467)) (node (lf 12544308434414017740820) (lf 7231979437793722482700) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121147479) (lf 819738699360550936))) (node (node (node (lf 10201727108) (lf 16643981376) (lf 10201727108) (lf 10201727108)) (node (lf 9076653869361651826838) (lf 1035947767908483144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 891817192172601406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424553)) (node (node (lf 14295408787) (lf 139654620758136) (lf 14295408787) (lf 14295408787)) (node (lf 1026932878448541828) (lf 8486511196778003169364) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040911015) (lf 3514795)) (node (node (lf 10805829783) (lf 131948912050234) (lf 10805829783) (lf 10805829783)) (node (lf 14966972619) (lf 936853183950094398) (lf 14966972619) (lf 14966972619)) (lf 140203773485231) (lf 589831)) (node (node (lf 1433647) (lf 1144026463994478656) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 6494019607249497178132) (lf 14430134423) (lf 14430134423)) (lf 16577650871) (lf 1116976278525181976))) (node (node (node (lf 112159850864778) (lf 123158993305676) (lf 112159850864778) (lf 112159850864778)) (node (lf 69823350956091) (lf 1080990361923141704) (lf 69823350956091) (lf 69823350956091)) (lf 9371954918370892693662) (lf 3522875)) (node (node (lf 819742003801809042) (lf 1035927976698970166) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 44535120453701) (lf 9150593984532266614870) (lf 44535120453701) (lf 44535120453701)) (lf 16644964582) (lf 3539307)) (node (node (lf 6510092321) (lf 1117004865827602490) (lf 6510092321) (lf 6510092321)) (node (lf 132505178595533) (lf 7305577262904345001996) (lf 132505178595533) (lf 132505178595533)) (lf 16175194321) (lf 131950724382778)) (node (node (lf 16040452263) (lf 1053962166686400576) (lf 16040452263) (lf 16040452263)) (node (lf 16711868569) (lf 8781415873493153955862) (lf 16711868569) (lf 16711868569)) (lf 958557) (lf 9150539907251877609496)))) (node (node (node (node (lf 1138821) (lf 126456051843126) (lf 1138821) (lf 1138821)) (node (lf 12416606357) (lf 1144050653250650176) (lf 12416606357) (lf 12416606357)) (node (lf 122610245066907) (lf 828752502127362080) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 1187981) (lf 131955757547606) (lf 1187981) (lf 1187981)) (node (lf 13356277955) (lf 9371909871923351961676) (lf 13356277955) (lf 13356277955)) (lf 15369789635) (lf 3391821)) (node (node (lf 3959676955) (lf 9371864823832450269238) (lf 3959676955) (lf 3959676955)) (node (lf 51132727140427) (lf 9150612004428334268512) (lf 51132727140427) (lf 51132727140427)) (lf 7584194661) (lf 3449251)) (node (node (lf 15235113123) (lf 1144039658134208570) (lf 15235113123) (lf 15235113123)) (node (lf 14295916739) (lf 7674566187574735667212) (lf 14295916739) (lf 14295916739)) (lf 2023635) (lf 100065759117336))) (node (node (node (lf 1351813) (lf 16643981370) (lf 1351813) (lf 1351813)) (node (lf 101717107957927) (lf 1080980466318344264) (lf 101717107957927) (lf 101717107957927)) (node (lf 761941) (lf 8191246169420499304480) (lf 761941) (lf 761941)) (lf 3293463)) (node (node (lf 14161191059) (lf 128658162139236) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 8855491109851092566092) (lf 55531042086981) (lf 55531042086981)) (lf 15369543845) (lf 3391835)) (node (node (lf 1279072873855795220) (lf 9150639002936354357302) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 6376005711) (lf 936831193717538838) (lf 6376005711) (lf 6376005711)) (lf 110621361578709332299202606) (lf 3441023)) (node (node (lf 126456052433063) (lf 126450682888256) (lf 126456052433063) (lf 126456052433063)) (node (lf 14295916693) (lf 828747003763834900) (lf 14295916693) (lf 14295916693)) (lf 8523800631) (lf 9371765728147973521432))) (node (node (node (lf 106507) (lf 14362001480) (lf 106507) (lf 106507)) (node (lf 16711622809) (lf 1026943867054456904) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 909835988728627270) (lf 123710025195679) (lf 123710025195679)) (lf 3309867)) (node (node (lf 954846693886673028) (lf 954863182198292534) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 56630151028807) (lf 9150621005030519259220) (lf 56630151028807) (lf 56630151028807)) (lf 131407143526567) (lf 3424613)) (node (node (lf 12819095707) (lf 117653516124218) (lf 12819095707) (lf 12819095707)) (node (lf 16040845519) (lf 1071971068376105040) (lf 16040845519) (lf 16040845519)) (lf 9372026984762366017710) (lf 13690830859)) (node (node (lf 3154468903) (lf 1026937269984591936) (lf 3154468903) (lf 3154468903)) (node (lf 16577650887) (lf 8781442893991406600212) (lf 16577650887) (lf 16577650887)) (lf 206716307161204) (lf 963853888912949272))) (node (node (node (lf 1302673) (lf 131955086458956) (lf 1302673) (lf 1302673)) (node (lf 96111964126363120197550110) (lf 1117021358502264904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1585320401457348688) (lf 3408193)) (node (node (lf 18143619768341) (lf 918834384642572342) (lf 18143619768341) (lf 18143619768341)) (node (lf 58829979623499) (lf 9150639020528540401750) (lf 58829979623499) (lf 58829979623499)) (lf 59930565173291) (lf 3342703)) (node (node (lf 88521290481808) (lf 1008922871206674490) (lf 88521290481808) (lf 88521290481808)) (node (lf 132506252353681) (lf 8781316788803793485836) (lf 132506252353681) (lf 132506252353681)) (lf 132507124760752) (lf 116553870278667)) (node (node (lf 7583703087) (lf 1026943867054456896) (lf 7583703087) (lf 7583703087)) (node (lf 16711950489) (lf 891813891356016662) (lf 16711950489) (lf 16711950489)) (lf 69826438225983) (lf 9150566928849641881624)))) (node (node (node (node (lf 1204363) (lf 139650191573046) (lf 1204363) (lf 1204363)) (node (lf 1515669) (lf 1008918473160097864) (lf 1515669) (lf 1515669)) (node (lf 122060489244826) (lf 828759099197227040) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 1319057) (lf 125358956118106) (lf 1319057) (lf 1319057)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (lf 15504007331) (lf 3342673)) (node (node (lf 86871821664394) (lf 9150548930943806783542) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535388872717) (lf 9372063005305799114848) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 3187075)) (node (node (lf 15369281699) (lf 1080992560946430010) (lf 15369281699) (lf 15369281699)) (node (lf 14430134419) (lf 8781415867995595816972) (lf 14430134419) (lf 14430134419)) (lf 1728691) (lf 112160387203096))) (node (node (node (lf 13221601413) (lf 14227767360) (lf 13221601413) (lf 13221601413)) (node (lf 105015642841255) (lf 1008923970718318664) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034767) (lf 855785095276511268) (lf 53332690034767) (lf 53332690034767)) (lf 3522841)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (node (lf 125907840311491) (lf 9150548947436481200212) (lf 125907840311491) (lf 125907840311491)) (lf 13208400242012121219142) (lf 3539291)) (node (node (lf 2214846487) (lf 4832362554) (lf 2214846487) (lf 2214846487)) (node (lf 6375989319) (lf 101165808181280) (lf 6375989319) (lf 6375989319)) (lf 132507192090799) (lf 10200743947)) (node (node (lf 58827831894059) (lf 139646433034304) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 7674539170375017906196) (lf 1761367) (lf 1761367)) (lf 17114800375) (lf 1080947480969297944))) (node (node (node (lf 1155211) (lf 15435874376) (lf 1155211) (lf 1155211)) (node (lf 32439015923739) (lf 1117015860944044104) (lf 32439015923739) (lf 32439015923739)) (lf 140202699612375) (lf 3424567)) (node (node (lf 84023517438318590189256710) (lf 1080963973643714614) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217785703672605851654) (lf 9371999948313946046548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175128805) (lf 3408231)) (node (node (lf 14966841503) (lf 126450682888250) (lf 14966841503) (lf 14966841503)) (node (lf 62128917192781) (lf 5903624713299868942348) (lf 62128917192781) (lf 62128917192781)) (lf 9372022478413690945710) (lf 15033171979)) (node (node (lf 11879702699) (lf 1144030862041055296) (lf 11879702699) (lf 11879702699)) (node (lf 118211661586583) (lf 7231979442191768993812) (lf 118211661586583) (lf 118211661586583)) (lf 2039993) (lf 1035911484024619032))) (node (node (node (lf 1433739) (lf 123159530176596) (lf 1433739) (lf 1433739)) (node (lf 139650796011694) (lf 1144050653250650184) (lf 139650796011694) (lf 139650796011694)) (lf 15101321425) (lf 3547567)) (node (node (lf 10268893333) (lf 1008906378532159542) (lf 10268893333) (lf 10268893333)) (node (lf 129206509478091) (lf 8486511200076538052698) (lf 129206509478091) (lf 129206509478091)) (lf 109412288167125515646877738) (lf 3457393)) (node (node (lf 123156108083344) (lf 1117009263874179130) (lf 123156108083344) (lf 123156108083344)) (node (lf 8855446076609906966672) (lf 7674521151578461880332) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958515) (lf 954875280517398604)) (node (node (lf 62126769446929) (lf 1053967664244621376) (lf 62126769446929) (lf 62126769446929)) (node (lf 136354475983000) (lf 8781532967083465801750) (lf 136354475983000) (lf 136354475983000)) (lf 140204310388959) (lf 9150620972045170425880)))) (node (node (node (node (lf 1597587) (lf 14227767354) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 1080976068271767624) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 891813892027105312) (lf 6510321755) (lf 6510321755)) (lf 3211535)) (node (node (lf 14027071633) (lf 136354072559706) (lf 14027071633) (lf 14027071633)) (node (lf 15235375299) (lf 9371954907919625748556) (lf 15235375299) (lf 15235375299)) (lf 1876069) (lf 3424597)) (node (node (lf 981871590588432522) (lf 8855419040162426601526) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 114912724082885) (lf 9372063007504822370404) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574823) (lf 3416479)) (node (node (lf 3691307043) (lf 1144046255204073530) (lf 3691307043) (lf 3691307043)) (node (lf 1744981) (lf 855785093665898508) (lf 1744981) (lf 1744981)) (lf 958549) (lf 128653061865496))) (node (node (node (lf 188423) (lf 15301640256) (lf 188423) (lf 188423)) (node (lf 7010591510958326464662) (lf 1117010363385823304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 891813893100847152) (lf 69825498701903) (lf 69825498701903)) (lf 3490077)) (node (node (lf 5704425491) (lf 136355146301546) (lf 5704425491) (lf 5704425491)) (node (lf 125907840311429) (lf 8486484175180238897236) (lf 125907840311429) (lf 125907840311429)) (lf 15504007367) (lf 3375457)) (node (node (lf 4228112407) (lf 119852807749690) (lf 4228112407) (lf 4228112407)) (node (lf 14027448519) (lf 855780694075883568) (lf 14027448519) (lf 14027448519)) (lf 140203773485287) (lf 475143)) (node (node (lf 95668988559498) (lf 1008918473160097856) (lf 95668988559498) (lf 95668988559498)) (node (lf 12618104422856248672278) (lf 7305631310497920057364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114783959) (lf 963853888912883736))) (node (node (node (lf 1155085) (lf 17046683720) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 1080989262411497544) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 140202699579551) (lf 3391803)) (node (node (lf 118207768879251) (lf 918834384642506806) (lf 118207768879251) (lf 118207768879251)) (node (lf 117661570228418) (lf 8634058128869695373398) (lf 117661570228418) (lf 117661570228418)) (lf 136355549855972) (lf 3391851)) (node (node (lf 4362346521) (lf 139646433034298) (lf 4362346521) (lf 4362346521)) (node (lf 101553901283135817486237712) (lf 6493920523659648335884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129722499121) (lf 16643981323)) (node (node (lf 11745452199) (lf 1144031961552699456) (lf 11745452199) (lf 11745452199)) (node (lf 16711868629) (lf 8781587009179482718228) (lf 16711868629) (lf 16711868629)) (lf 1007675) (lf 1143997876692123672))) (node (node (node (lf 1695919) (lf 131955623329876) (lf 1695919) (lf 1695919)) (node (lf 35738356162593) (lf 8486457149184428113996) (lf 35738356162593) (lf 35738356162593)) (lf 123709957996704) (lf 3227975)) (node (node (lf 10805780629) (lf 1080963973643829302) (lf 10805780629) (lf 10805780629)) (node (lf 129207314800843) (lf 8634103167064992415834) (lf 129207314800843) (lf 129207314800843)) (lf 130857656139978) (lf 3424627)) (node (node (lf 11208532131) (lf 1008926169741606970) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 7231817308207136849932) (lf 5839167571) (lf 5839167571)) (lf 974899) (lf 1144026464867303500)) (node (node (lf 16107577488) (lf 1053968763756265536) (lf 16107577488) (lf 16107577488)) (node (lf 52232909905995) (lf 7010483408616565243930) (lf 52232909905995) (lf 52232909905995)) (lf 140204243271870) (lf 12214337590))))) (node (node (node (node (node (lf 286739) (lf 119858981978166) (lf 286739) (lf 286739)) (node (lf 1466515) (lf 1117021358502264896) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357895706) (lf 828759098794573850) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227907)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 8412679180088710447180) (lf 4765294659) (lf 4765294659)) (lf 7181492323) (lf 3195211)) (node (node (lf 12416458905) (lf 8265060179407863906358) (lf 12416458905) (lf 12416458905)) (node (lf 8634058124478159274122) (lf 9150639022727563657306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584194667) (lf 3375481)) (node (node (lf 12013854883) (lf 1117015860944044090) (lf 12013854883) (lf 12013854883)) (node (lf 102157552558725185994768402) (lf 7010483400919983849484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 679987) (lf 1080992562758418538))) (node (node (node (lf 4630814725) (lf 15435874362) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578646) (lf 1026937269984591944) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 7674701306558673305632) (lf 6510321741) (lf 6510321741)) (lf 3211543)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (node (lf 46734412161093) (lf 8855473095452583051340) (lf 46734412161093) (lf 46734412161093)) (lf 13134604257418382180388) (lf 3424599)) (node (node (lf 2214764557) (lf 8855473083357955145782) (lf 2214764557) (lf 2214764557)) (node (lf 114362968211596) (lf 9150666053121420951658) (lf 114362968211596) (lf 114362968211596)) (lf 69826438291535) (lf 3359103)) (node (node (lf 100067236438178) (lf 119852807815232) (lf 100067236438178) (lf 100067236438178)) (node (lf 102762974726246480931749908) (lf 7674737324360576057356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147447) (lf 819738699897421848))) (node (node (node (lf 1179780) (lf 17046683712) (lf 1179780) (lf 1179780)) (node (lf 9076653868811560468630) (lf 1053962166686400584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 936853188446388286) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195179)) (node (node (lf 10268876933) (lf 100059853570102) (lf 10268876933) (lf 10268876933)) (node (lf 1026937276495052932) (lf 9150593983432754987092) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577781959) (lf 3539297)) (node (node (lf 12819112095) (lf 136347495432250) (lf 12819112095) (lf 12819112095)) (node (lf 16040714443) (lf 936857581996605510) (lf 16040714443) (lf 16040714443)) (lf 140203773452495) (lf 589835)) (node (node (lf 3288719403) (lf 963886874261880896) (lf 3288719403) (lf 3288719403)) (node (lf 14967038151) (lf 8781415872393642328084) (lf 14967038151) (lf 14967038151)) (lf 9372063017957162926262) (lf 1143997876692058136))) (node (node (node (lf 112159649513604) (lf 125358016593996) (lf 112159649513604) (lf 112159649513604)) (node (lf 69823350956087) (lf 1117019159478976584) (lf 69823350956087) (lf 69823350956087)) (lf 9371950412022486253726) (lf 3277119)) (node (node (lf 963857191877664914) (lf 1080963973643763766) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 180324806475844) (lf 9150611998930776129622) (lf 180324806475844) (lf 180324806475844)) (lf 16644964580) (lf 3342701)) (node (node (lf 53330676293657) (lf 1144026463994478650) (lf 53330676293657) (lf 53330676293657)) (node (lf 132506252353741) (lf 7453151215494289850380) (lf 132506252353741) (lf 132506252353741)) (lf 16175194289) (lf 128649974513675)) (node (node (lf 16040583343) (lf 1080983764853276736) (lf 16040583343) (lf 16040583343)) (node (lf 16711950549) (lf 8781442895090918227990) (lf 16711950549) (lf 16711950549)) (lf 893021) (lf 9150548914451132366872)))) (node (node (node (node (lf 1204357) (lf 128655075131446) (lf 1204357) (lf 1204357)) (node (lf 1466533) (lf 954875276826345544) (lf 1466533) (lf 1466533)) (node (lf 122610245001371) (lf 828753601639006240) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 10805715085) (lf 136353804124246) (lf 10805715085) (lf 10805715085)) (node (lf 13624713411) (lf 8265123241897275113548) (lf 13624713411) (lf 13624713411)) (lf 15369789603) (lf 3490125)) (node (node (lf 6107389979) (lf 8043735279319965663286) (lf 6107389979) (lf 6107389979)) (node (lf 44535388921869) (lf 8855473106447699329120) (lf 44535388921869) (lf 44535388921869)) (lf 7584194637) (lf 3473785)) (node (node (lf 8338730055520019054755) (lf 1080990361923141690) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916691) (lf 8781370831999322030092) (lf 14295916691) (lf 14295916691)) (lf 2023603) (lf 10201022488))) (node (node (node (lf 1613957) (lf 17046683706) (lf 1613957) (lf 1613957)) (node (lf 101717107957911) (lf 1117009263874179144) (lf 101717107957911) (lf 101717107957911)) (node (lf 761933) (lf 8781541979780278698016) (lf 761933) (lf 761933)) (lf 3326231)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (node (lf 55530505150469) (lf 9150639015030982262860) (lf 55530505150469) (lf 55530505150469)) (lf 125909249589412) (lf 3440987)) (node (node (lf 1279072873855795212) (lf 9150666024534118629430) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 7449747535) (lf 891797396467007514) (lf 7449747535) (lf 7449747535)) (lf 132507192090855) (lf 3473791)) (node (node (lf 3288653861) (lf 128649974579264) (lf 3288653861) (lf 3288653861)) (node (lf 117112149942421) (lf 7010456383720266088468) (lf 117112149942421) (lf 117112149942421)) (lf 7986798679) (lf 83567179153432))) (node (node (node (lf 221195) (lf 14630469704) (lf 221195) (lf 221195)) (node (lf 136351858475160) (lf 1035951066443415624) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862871) (lf 936857586492899398) (lf 140202833862871) (lf 140202833862871)) (lf 3326251)) (node (node (lf 1237015) (lf 963870381587251254) (lf 1237015) (lf 1237015)) (node (lf 56630687899719) (lf 9371981933915436531796) (lf 56630687899719) (lf 56630687899719)) (lf 127008828350631) (lf 3457381)) (node (node (lf 14966579355) (lf 119852807815226) (lf 14966579355) (lf 14966579355)) (node (lf 1712209) (lf 1071978764957499486) (lf 1712209) (lf 1712209)) (lf 8855513644349823500462) (lf 13691347020)) (node (node (lf 7449468971) (lf 1035944469373550656) (lf 7449468971) (lf 7449468971)) (node (lf 14430036119) (lf 882806691967041556) (lf 14430036119) (lf 14430036119)) (lf 206716307161204) (lf 981868287690866712))) (node (node (node (lf 1433745) (lf 136353133035596) (lf 1433745) (lf 1433745)) (node (lf 140200551833775) (lf 1144042956669141064) (lf 140200551833775) (lf 140200551833775)) (lf 1585320401457348640) (lf 3440961)) (node (node (lf 153933305790484) (lf 954863182198407222) (lf 153933305790484) (lf 153933305790484)) (node (lf 99739700883462732043010058) (lf 9372026971011221946454) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 109412288176133265261609034) (lf 3375473)) (node (node (lf 1008894837821472912) (lf 1035944469373550650) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1080987069898670284) (lf 6493929530858903093260) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 974965) (lf 131948912115719)) (node (node (lf 4362477585) (lf 1053965465221333056) (lf 4362477585) (lf 4362477585)) (node (lf 136354475983060) (lf 936849887629803542) (lf 136354475983060) (lf 136354475983060)) (lf 14093884496544902529118) (lf 8412724187497681911832)))) (node (node (node (node (lf 1335435) (lf 524346) (lf 1335435) (lf 1335435)) (node (lf 12416491669) (lf 1026932871938015304) (lf 12416491669) (lf 12416491669)) (node (lf 122060489179290) (lf 7231916398394055458848) (lf 122060489179290) (lf 122060489179290)) (lf 3383707)) (node (node (lf 1450129) (lf 126458467762266) (lf 1450129) (lf 1450129)) (node (lf 14161600707) (lf 9371927886321861476428) (lf 14161600707) (lf 14161600707)) (lf 15772442819) (lf 3342675)) (node (node (lf 981871590588432522) (lf 9371909859828724056118) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 51132458639373) (lf 9150621013826612281444) (lf 51132458639373) (lf 51132458639373)) (lf 62129856929895) (lf 3219847)) (node (node (lf 15369281669) (lf 1117021358502264890) (lf 15369281669) (lf 15369281669)) (node (lf 14698569923) (lf 828759097855049740) (lf 14698569923) (lf 14698569923)) (lf 135255098540210) (lf 119856968712216))) (node (node (node (lf 11074183301) (lf 14362001472) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841239) (lf 1026938369496236104) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 855785095410728998) (lf 69825498701915) (lf 69825498701915)) (lf 3375389)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182403) (lf 9371909876321398472788) (lf 125908377182403) (lf 125908377182403)) (lf 13208400242012121219110) (lf 3277151)) (node (node (lf 4228128799) (lf 112155286831162) (lf 4228128799) (lf 4228128799)) (node (lf 7449731143) (lf 936836691275677728) (lf 7449731143) (lf 7449731143)) (lf 140203907735783) (lf 12214255623)) (node (node (lf 58827831861283) (lf 954875276826345536) (lf 58827831861283) (lf 58827831861283)) (node (lf 52232641470535) (lf 828750302298767380) (lf 52232641470535) (lf 52232641470535)) (lf 16712130791) (lf 1116976278525132824))) (node (node (node (lf 1269899) (lf 15704342600) (lf 1269899) (lf 1269899)) (node (lf 11585104751532957909034) (lf 1144037459110920264) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 140202699612367) (lf 3473719)) (node (node (lf 84023517546408279848181766) (lf 1116992771199549494) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 98531217821735768226848774) (lf 9150666041026793046100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16711999717) (lf 3424615)) (node (node (lf 1318945) (lf 128649974579258) (lf 1318945) (lf 1318945)) (node (lf 62127843418129) (lf 6051198665889813790732) (lf 62127843418129) (lf 62127843418129)) (lf 1974385) (lf 15301959780)) (node (node (lf 11879702695) (lf 981902372551442496) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 7305793440084505690132) (lf 122609976533143) (lf 122609976533143)) (lf 1040507) (lf 1053925882802536472))) (node (node (node (lf 1695883) (lf 125358553464916) (lf 1695883) (lf 1695883)) (node (lf 139650796011678) (lf 8043735291414593568844) (lf 139650796011678) (lf 139650796011678)) (lf 15101321377) (lf 3178821)) (node (node (lf 10805780631) (lf 1026920777310076982) (lf 10805780631) (lf 10805780631)) (node (lf 120410282221763) (lf 8855446081551400173658) (lf 120410282221763) (lf 120410282221763)) (lf 131407411962059) (lf 3482023)) (node (node (lf 1335331) (lf 1144030862041055290) (lf 1335331) (lf 1335331)) (node (lf 1080987069898670224) (lf 8781325796003048243212) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1007735) (lf 981896878281670732)) (node (node (lf 11879694480) (lf 1080989262411497536) (lf 11879694480) (lf 11879694480)) (node (lf 136354475966616) (lf 7674755344256643710998) (lf 136354475966616) (lf 136354475966616)) (lf 140204310388927) (lf 9150666008041444212760)))) (node (node (node (node (lf 1597603) (lf 14362001466) (lf 1597603) (lf 1597603)) (node (lf 30239992635415) (lf 1117004865827602504) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 936849888300892192) (lf 6241869909) (lf 6241869909)) (lf 3244303)) (node (node (lf 1543675923) (lf 139652607492186) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 8634103159368411021388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 59930162520133) (lf 3473749)) (node (node (lf 2214813717) (lf 9150566945342316298294) (lf 2214813717) (lf 2214813717)) (node (lf 114362968260804) (lf 8855491124144743727206) (lf 114362968260804) (lf 114362968260804)) (lf 69826572574799) (lf 3441021)) (node (node (lf 6912598055) (lf 1144050653250650170) (lf 6912598055) (lf 6912598055)) (node (lf 51132995510293) (lf 882806691430170636) (lf 51132995510293) (lf 51132995510293)) (lf 2023543) (lf 131951596797976))) (node (node (node (lf 319495) (lf 15435874368) (lf 319495) (lf 319495)) (node (lf 9076653869361651925158) (lf 1144031961552699464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701855) (lf 936849889374634032) (lf 69825498701855) (lf 69825498701855)) (lf 3522845)) (node (node (lf 5704458261) (lf 139653681234026) (lf 5704458261) (lf 5704458261)) (node (lf 125908377182341) (lf 8855419056655101018196) (lf 125908377182341) (lf 125908377182341)) (lf 15504007335) (lf 3408225)) (node (node (lf 6375596055) (lf 125351036977210) (lf 6375596055) (lf 6375596055)) (node (lf 14966989007) (lf 936845487368699952) (lf 14966989007) (lf 14966989007)) (lf 131407411994831) (lf 475147)) (node (node (lf 1053937981793255562) (lf 1026932871938015296) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104419007622332438) (lf 7674566191972782178324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114783927) (lf 981868287690801176))) (node (node (node (lf 5167521805) (lf 116561923440716) (lf 5167521805) (lf 5167521805)) (node (lf 1564735) (lf 1117018059967332424) (lf 1564735) (lf 1564735)) (lf 9371954918371161194702) (lf 3440955)) (node (node (lf 100615985504407) (lf 954863182198341686) (lf 100615985504407) (lf 100615985504407)) (node (lf 126457663250626) (lf 9150566962934502342742) (lf 126457663250626) (lf 126457663250626)) (lf 136355549855972) (lf 3441003)) (node (node (lf 6509830169) (lf 1008918473160097850) (lf 6509830169) (lf 6509830169)) (node (lf 101553901350691461298487312) (lf 828743704692031500) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1657386792662171728) (lf 16644137080)) (node (node (lf 12819226795) (lf 1008926169741606976) (lf 12819226795) (lf 12819226795)) (node (lf 14430150809) (lf 6493974572352735019030) (lf 14430150809) (lf 14430150809)) (lf 1007725) (lf 8412634115505134338072))) (node (node (node (lf 927837191354318986) (lf 136353669906516) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 175926223028272) (lf 8634031101774372962380) (lf 175926223028272) (lf 175926223028272)) (lf 1859683) (lf 3260743)) (node (node (lf 1253525) (lf 1116992771199664182) (lf 1253525) (lf 1253525)) (node (lf 129207314768067) (lf 9150612001129799385178) (lf 129207314768067) (lf 129207314768067)) (lf 130857656139946) (lf 3473779)) (node (node (lf 11476967587) (lf 1026940568519524410) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 7305604284502109274124) (lf 6107603027) (lf 6107603027)) (lf 1007715) (lf 1008922874092453972)) (node (node (lf 1466419) (lf 1080990361923141696) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 7231844337501482516506) (lf 52232909905947) (lf 52232909905947)) (lf 140204243140798) (lf 12214403126))))))
set_option maxRecDepth 524288 in
private def p23765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d62ec84f489e3176427844ef8bb213ba203c5db080d100e2ed8402894b166c2524061809a01820ddc05103750b5602082d485a7010416942d780820b5a0d1c03f0345036601e80d881ab00f406a40d7807a035a069c03d01a50bbe02982ee86330d5418c43a58b3a0e921d4c59d07510e9e2ce83a6874716741d142f180a60bc22f7c5d70bdd095e2ee82568813176c20444058bb61012370c5db18c909762ee825c84b7177412d42598bba09621d0c59d074117c62eb85f0894f166c25344a18b361282251c59b09451b5e38686fc8d9b1c3436b46a78e1a1a9a32ac70d0ca9191638686448c631c3431846c58e1a1b32346c71d0e0519d638e868c8c731c7431c46078e0a181a30dc7150c3519ce33a86728ccb19d4332463f8cea18fa31ac6750c691b0e36286c28d671b1435946a98d8a1aa2350c6c50d411a3e362868e8c7b1b1431e46db8dee1b8236cc6f70db11a1637b86848d9f1bdc367460b8e52182a369c7290db519a639486d28a2719a428943878cd20e1a374c6690dd91aee33486ba8d731ae437546b78dd21ada33cc7170cf117a639285e88e331c8c2f447038e3617a2380c7190bd11bfe39085e88df31c7c2f445898e061622373c7010b111a5e37f85888c171be42c445138dce144a1c3c697070d002e305800a8c13182400546078c0e002a66ec0a3007a3372014c08d00520112684c5db1a1117ce2eb85f2994701646514c9780b2325a180c05b0601019e02a80668607016c18141bd80b206f20dfc059037d070602c81c098db016463641c380b2070a032c05500c9045e02b8116822b015c08a411b80ae046a644c295191132060168c809a4f02646724d258baa093a691c4970041018e02a80629a4303e40244d1f8066347602a808f00c5346e1c884189a3314c4300468b8cd21a2a076c09f01da034a68bc17d033131be02c8c6e8c430d2426940698c4201a2675cceb00c10d762ad835c9a2b19d433982848d0f1c5c343430580b60c12671c06919c60352183c05b060d344e348835c8c4b18940344217842e090230dc61b00d11bee38e86fb0b113446134893c9a1f0924120436188d60d8266dc26511a1199e37486668c0b002c0348cdb0c09193635c864c9a1b054c1e580e68d0719a43414ceb99d601a230ec61d00d1342e34a82849a1310741c18433080906e602881b89a0316646804d0784ca09fa682c72b0cbb1c7432e4cef80aa024467746958e1619ba306c60d0d2917362e68d038bd21c2438e871a8b9f16641bf841f0b9d184e30986a086f30de42374d018b421732356c71d0d5933160f8827e8c9318a4324465b8cb61ca4662470b8e1a1c2a311c62300d133fe35486c50e611a6e38e869a8c2f09fc30b865a99fb0d9c2b645f38b5610ec2f94cfb840209a412c47278e521c9c65e4ce9811a33a266ac06d00e63352323c1bb00d2336c3234cf9805a0122320c7050c8133de01e806919c6036267ac7290cb531c62c485e918e21be2679c5f319e317a4638872699df00cc0314ced8e2e191a675c61b0e2a1862674c0550052018a306c0690c1a189230fc61f00d119f6382867c99cf028c6704ce5805a011a670cce100d118a6382862899c718a4382861e99c3188464880d299bf015466a4cdd8276034a33dc7150cf5336e38b861c8233015c08c464380da07da315c62b0dd2190a66bc05919ad321e02d8c8699b31cac36ec71d0db9335e0ef81c0823b015c057811c99ab00c4031427b80da01bc13d4cd383c633460be81a88deb1584308c6110de9333e2d085f118bf317c2e54ccd805e31fa630c057023909de2d08c6084eb09dc03c8274999701ec13c46598a6e17f230ac6150cb133260c381890b2d173e1d186a10b9e184e3098710998f10a40af846e998b19ac1404cc381c2090a660c5a30b9532fe087812c997b16846594ca99952196a65dc1f11829185e30b866a997307c44574cb78b5a17ca65ac66b0ca31ca43284cb38bae17ca658c0d1044d1bf637e85888c7718ec34ec70d0d3932be2da85fc8c67184c3194cad8d661b143314cab8d321aae39486aa99531ca43834ca7813607da307c60f0caa089a652c4050b121abc38686fc8d4b1ca4352449b8b2e006c00e849a9947077c0de4ca185f60c7a377c5d70bde157c39387290ddd327e23683798e161c34360436f86de01c41bc4c9d8b5a099c1124c9b8b3a0df41d04c99801e00741614c9782fe06f263ec29518f9325602d8343052a0c1a0b7c07100f605ba649c67f19231ba43154c8f85be323625e84c70b2d322e03b8020830717a4366870d0e3d06060c081830b2d32261a182dc990f0d141834175815a0e6a0b8c17500da05c2642c33f06ed320e03c81729903025c0234c7d80b60d0c180446380b60a3c63e445f88c601ec22f4c7f8132011a63ec31d06760c0263dc33d05b931e62f4827f0e361c743364c77832e06540104c758842176c176850b18e7100c2f486ab18e31ca438c4c6f83c20702636c185037931ae2cc85cd094631a638486cb8e3a1b2a633c5db08420bb42044c65883a1012631c5990b42175c269851518c317342f88c5f8e0e3176394872698b716642d285ce822f02dc08b45d18b32174262cc5990b4e173a62bc38d071e008262ac5dd0402098412b43198a1e109c18c41b1834206c22e5c5990b95314e1a983591535) (q (ReplayFast.packedGroup 6 0x2afc1b4807e957f11f46b1832292570c1c64a8493072634c41ec42379c96350c38681e704be113c2be8dbd0216053412c865d0cda09cc11b847d02ae0a044214927924e14f449546619c96350c12f844f0b46169c2be85790bce0f6c55f83f91b7a042c12c86610cba1b6c33688431c8e08dc6bf8280846f392c2cf8e1b0722113c6de870d1ab60d1c6a1814d03ce08dc1ec8e35052a14f403f8369060508de725870d068e350c0f3859f046e35141b485971ca70d1c27b829d06052afe211842d157d380e2be8579082a104c08582eb04b2380c2774e51892215f42bd8d6109fe0bac0d98403195a095a727c5770af20bb42858e4d8dfe1b6c2774e4b8b4a2232358c6db0d61392608582589c8f1c3428a8927123a14f46ad892b05d613ba722c1a9002e01fa721c7090d961282652c4230bb608040878ca49c8314dc71fc5bb0bf538f61c48e3b8b8a165a719c5111c6538e61558e378906128271ac39108261b7c1ec4e33855212826dbc48b1a5e36dc27e468f85f60c9220ec41d086e100a18cc4270d1e0c62718c517090e13ba717c267050138b601a80669a73016c02c8d389c57166421485cc97e71a6435283bc96eb10b405f8dc296e3097c32cc5bb0cb10c4e1898b7506162dc2189c30f06262fca714c07700d615941bb4e2786aa1c12712c2a71c0d388e6ed846e8dcf1b9c5dbc6a107412eb65db8bad02422d7a3acc05b00b2144428587571a5e1d623bbc42f08461dda13bc59904d209da710c05b00aa0d9c1914e1f8b32173270ec4830945386e02d80570896105a70cc37f0745385e02d80571c2d32c62d98cb09c2f0e2c20c44bb8976165a70ac6ff0c22157a701c6db0cc11bd637a86fe99e31bfc36784a0977333c42f84b8780b6016469f4b7b96f6380c5dc8125170d2ff632e86528c1f183c3964b7b96f62ff2709ce0f044d384611385cb1c1f18543894d13821e344c12c4e0d86ee0c8a705c4370809346e02d80571a35382630983a29703049c08f8b809b1f363c37c4e079b660e82702c5310ad92ebe2cc85cb0e121b2c346857f09452dee5d7812716f5380e08f812116c138060ee8185035137fe0eb8cd09bfb1c0467a82569bf7062c0c685969bf301440e386229bef119403683749beb028c6714df38b5217c26f8c14700fd37be1a582e29bdb075464b4deb828e375a6f4c01d1ba2315c0664dc58a1a3712393c7270e0d379e63485ca9bcb00ec6994de3861e0c2c5b14d038b32340c62c4de18ac2377e308870e84570d2c2fd4223844615f411544cb878e0a642fd84cb05bd193e374864e9bbb078c1394ddb8d861c626ecc1e3034d375e0ec82729bab051c1394ce3807a338a6e9c44f04e937462498dcf8b86165a6e6c07d00e206a400880469b970f1c6e4c34905c51b7e1a186de83fb05340ef827283f307f403781f89b8f31742f74dc58902128a6e1c37d0745370636187309b7f16842e74dbd872210526ddc5190be136e631c86be9b6f078464b46df852a0b7a165c6c50dbd0b061608013059536d637f86110ac536ce35087189b6310742374d6b8a1235aa6d7c69b0d9612842c183a09b5b0e2c1d94dab84ca096a6d0c5a109160bec2098da109f936a61c58da785720eca6d2c5c507b1368e2e282409b43145421885ee89eb1bfc36d84f49b3f080c10d4d9d857212ba6cdc0a9022936662e280e10481365e34e865e9b2b122c27e4d9385f6104a6c8c6af1b1f1a741d14d8d83be09e26c5c7090b953626247848d004135ce2148d729b0f0e2c2094d858b1a104a279c05300a2141c2794d67883e359a6c1c53b00fd360634a82809aff055c23e4d7b9af6105a6bec2a1063d35ee2c685ff029a02da6bcccf50c6d35de2f485770b950c6e029804d063535ae02980511ad535d638586de86370d5418d4d73809e01346b8c165025d35be6848d6d8d5e1c2c2e54d6b890613d26b4c3470a9d359e1bf84089acb16f43014d6380aa023c03f4697896e1b6434b4479860a0c1c1478326813b027423c4d61892213f2381c0230e0510360a580af0229045e2068116816b02d408a4d5f812e357601780469ab70e4422484129ab302a46abc143022902de08a8119016e104a691c0970095126624c8d228137026c0b64d5580f205b26a9c5bf0bf5354604d816d00f207da6a7c299052e165a6a6c7150585352e36b86af0805352629c85fa8c8701e43214d4781f2012a66fc09119bd35160a8807e9a8716f422785fe9a83150c2fd4d3f8a62140269ec02b008d34ee0aa82729a7312442814d378a6601fa69ac1d903ed34ce38a82c6847708ec698c2370b2d34be24585029a5b12ac2cb4d2b80560122694c02d02120122304c0d519221822689ccf50e0133ee14683c705b906060c0819899e7186c6894ceb8cca1622295c6b90a55333e1da84608e531ca41394cb7885e1c6a12ac25518e1319613a82730b7a1ca60f385fa8e4b0a1c16a447988f205ca391c5bd0bf51c8633985e88e3f1434346471d8d56100a38dc5e90e2f19cc140471585260a442cb470d8b7a113c2fd47058e321b0c2364245848a039a347c68f0e31199e0498062848b171411f423d847a163c122464b811e05b2136c64b0cce09b2381c04d19d51bf62eb8cf286c30cb41b042778bae09da076c13501d91bde2ee8cfa8ddb175c66746eb8bae32da279c5d909e5) (ReplayFast.packedGroup 6 0x3d1e03e84609e8b1c043558c669c4f109c7134f43851e0c0a7a0c8bf0a1621c2795cf2b0a16141c4364ce7807a339a79fc35110b13cf645e850711813cee45e850b10dd3ce628388109e6f258c2f84de19bc2340279ac51d0abd3cce753826712c53cc621d830a9df7176c77d4f2f8d1a19b41424f2d8876331a795c8bb0a1e21aa794c6a70d5d22b645d850d115939ee2148e7a9e4f0e0c2014f258b8612542cb4f238122018a572c441086e2b92790c42908462be278fc70b19813c6e2c8858d1e353c761a8846c9e3706942694f19885227c278bc5a10b462aaa78ac5c10b2d3c4e36e84ee9e23142441e4a9b885e10a454d4f0f88523c3a4dec429085e26f2787c42f15312a76214842f153937ce1c5803b006e0eca66cc5231dc233646f94ab9884610a455c4f0d8a2a07a42b64c9f993e3402785c5091bce38da5dbcbb71c6d3c261558e39176f2edc3684f0786fe3c161be8ade9e070ab41558a1a9e0314441568e069dff00ec1634efd8a4616a42f74efb86fe381a77cc2ad1b5d3bde0d78b589deb10ec2f74ef38902168c6354e91890e148c7484ef192c63a9a777c5c304853bb6337863101e53a3621d8e8c9c0f16747034eeb86ce11f231ac6a30c6a03ca774c5b50bf5393628a8e4c9dcf16c42cd85cc9db73b6c1814ee58066019a3adc29b0eb53b8e08584149dbb142476e4edb80fa01c476d4ee1890e148c2774edf915a14444354edd8a16219a76dc1f71d993b6616184ae94f310b4214842f14f13b5e2178a829dab10bc4db4ed382ca1c6a768c2670e353b3e0858dbc9d9b0cec1a3856c9d970cec18144f58a1613d2764c43b1c451c5e38b87329d8f0dfc3054ec58bb2120c28484a38306128a761c5d9090614247264ec18aca17ea75fc5bd0b2d3af62db84d28fdf05940ae87ee9d7717042694eb98b56110437e4eb79b8211b275ac15d1d593ace0b28eb184c23602757c1651d5b099c6c04eab8b4a1732754c50d1d3d342e68585ca9d4f16b413385f08c17176424385a30c153a962dd848909a53a8e2dd84d29aeb168c6ba8e309d431474376411d8296047274fc68d1d3b1c242e847658eca0c1a74dc4810a1a33c274cc6f10abd13d624384f4940b16a428e85ee93fb281428e89fc883b0dfc20e4e97872a165a655c37f1ace32ac1d04e95811633ca749c6ab0d79173e05f85ce8e431c84141455d8d8619cc239855d05093a4616784b49d1f09944c54e8d8be637044c74e8b8556326a744c2dd09a53a1e35087111a013a1628c86ec9d0705946c0cd8118b13a0628e8df29cff050c03f44f58bb213d26edc1651bb539f62eb868d0e1234023e0c15f0f8139de2cd8e769cf705940964e798b6a17fa4c4c165141126164c28523131139de2ec8509090613d2265c3cd099537de19f8df6877f16941df4e398a1238e218dc50f06350d860448360845b061c116428986520a2273ac1051cb539ce0a78b7e9c63141c7184e7184ce1baa737c4251b8502760a4809c81db00f40764e59897e396208bc14f022d31b60ee8c6c9cdb0d340f0807e99f70d2467d4e6b86aa11b2734c61318b5377e0eb81ac845b08b40d54d759aea172a58ccddf0ba12ab62ca8242954311546de4a9f95422ab4287850d153d2ab65508b190a222ab2550c5070a16142455043bf86fa0efa733c5af0b4a16ac5924e658b8a170c1704e63811a0192730c17f0331397e1c584149cbb053c6cd4cbf884632fa62fc49500410c2e2d08c5e85130a2418582ee8697130c1a54e5b812a012a6a9c2791aa609ca2a6c49705f213f22a5c54b00fa153272cc58b0b2233240eb81a89caf00d40314e55805e0112727c04b009201c400982dc9c9714442504e438b46120472185ca9c8f107c1bf83a098bf317c2f74ddb9bb611ca712c135010e338a70cc21d03f937d61cd85969b8f0994393460d8b220eca1afc60d06bd35fe30985d09a8b06cc62a47278e4e3402698c41f1c3132f621683a897672ecc5de812116c9182e2e5860b0e0d325633f867d1922187c00080d498c3139c2728b8b891212ba5bfc40f18c12c7e24084a0960b12b40cc4b01960230040928b8a9603049c08f8b7e95a30e246d34acb85f613f255fc42908dd2a9e1328cbc932b04ec6fa498f884a11ba315c50d1c4503660d1862b01b125ce6e386bc92c709fc4a2c6730e6524ae65a8280924f00bc024434b86960b7a3dac4910a091e1e14783008f0716fc2fe4623807a04fc311476587261d6e14e85968cc3059c2a1cd810ba108de2d185a70af616647258d430e1a113c12f81e7046e0f6c4c7876511aa25144b985470a7a09c403f899512b219844b1836908fa055c0b587b5085a150a330c57b0aee10ac2858e248a8702fc14083a30d3a19ba11bce4b1a861c340f385a30f0e1e0c2d3875b124e09c458f854300fe08dc580866104be113c2be857b0aee166408782590cbe198c332869d0d6617a420482eb07b62b2c4958abf154d1e1e7258d430b4e168c386875b124e09c411b866104be15f42bd85770b32151c29e8b05021e096432f86630cca1a7435985e908120bac6a1870d03ce1e1c03f844f0af60f6c568892b155a2afe1b48abe92570c441d0475b8b4e2044725870d0b461d6c2a388b48eb71d6c2cf8e4b1a86113c38681e7046e13a4138854f125616643308515192a226c727886c992b))) (q (ReplayFast.packedGroup 6 0x128a278c5a10bae387a1fec591082a106414e8f6486670894114813d01a90c3631a83a885df16f42fd845504db0d1418042518a2a1bb20f9cecd0a6613f20f6c2ff082506e6211868c82f714642d08599090e3404376830b1bc21c24387814103e207b40f986dd0db218442798e3109e212d425b8f350666010414581a10c4a05ec345860b1cfa0ff418682ee82f709440bd826d03713a7e2cc842f1d3d32b61249002880b32b42024f718d1a388c33684311ee20a0282ad0551a01183e2d6860f0dd50d76045835c866333240d541c186620a2c169418d838206f40c684fca0c7122c27f50618a6213fa7afc25f1ebd0c662878318a0bf25147fd505d85d613f2735c4271cd534260878d08a0b708041125059885a387a704ce090b95415e10082610449415638490538d36326a828c60d095d3f0e2848fc2957310b455c4e378a1238da18dc4270635407e2eb901e9333175c4cc4de9803e37a2315c59b0c55338601e8ce0992b00f464a4995809e2652827c46d1b8232ca826c03919320332825c15d207941262da85fb03ce39e2823c67302ba0a02822c5bb0a9217f2821c1f118f13d8e2158f62a08300e4161503f828e1ca26eac5fb0bfe079c6ea4d838a72360a81ec42306fe02fc1d1863b197d40ee225847c957f059455f5039a0722c9c2878aaea073141c2858ab0a06f01e403d8550a06b13fc63684d2a067015402d8324a063015c02d84189fdf0f447f740db81b6090a817c58d0b1e02e2811d023137610ac4e44efb883e3bea268c4d10b2d1e8e13287a2a05b055413c4f559eaa10942158a149fc32b947f08af89fff3ffc506502b891e40227bdc1a11381399e2e28f7a95d7399c57550299fd615b2382c43b0e091abe357841ca04f05f46614dd1840637420eac53503aa15b2812c4491b79408e20f8421136d40861678af084b706cc085825a933317742ec8998a03f176c2ee8982a03b0adc1c683b2a03714bc27f50058afa32ca74bc5c11d2d312e0d990049893310c62485ed1895403602d900ca033099c13287faa02f099412c5015884a11ca808c06b00ea07da71dc3911c75076e03e901083ab07540ed84fea02707540de414b8296039a808c07103ed403e0a580af01c90dc61b8856ca01b0a3c010500b851e3b3418050098022007c76c429b85360c02803c243047e05440734f839e0a3fbc7c14fb180da3ec2802c51509fd0ffe32e86fb07fe0962801c0e11986368c800c1e303513ffe4cf826112653ff62cc8e9e9ff709941404fe389163654281817f1fd93c161018e3a848b091411e436986d23c145604e138b42384c6804fd59faa3f8a7fccfe70b2d3fde13288c89feb274c13289749fe7090c059c0b30b2d3fc6037806d04f13fbe2e28e969d8f16647634fed8a0614d40de4fe7840a081c01043d184123f9a1e2c3d1078a165a7f5c06f00e215527f4c5990c153f9e10580209fcb07940d44351884e0d427f1c94704d223a21a8c35108e53f8621d8ade9fbf17141ca820b0b2d3f76218830a998717146614fdb8b2a08fa467c26504ce233a7ecc98118aa247a7ebc26504ad1ee613087b891bf24e413488de9fab099c13288d69fa7244c4bb8c5513a93f464b4844112d53f3e32a872c815702ac05685969f6b16847da4fcd8292119259fcb3f1b692bae2d18aea88f30e5c18142f3864611e41798c869f970dfc20f8f769f93269446d80d10f753f1e2418e3295df16842d28aee9f8b0a341704fc3890613ba7e0cf4f0b953efe133827e9f7b0dfc1be89d69f77166c7544fb98542390a7d6c2ad1f593ede2278e409eef3ddc3804cff8b5633fc2f74fb58b5616b448a4fb3928a17c238bc2670e2e3a9a7d8c07108cd3ebe218847c9f5b0aac50f4fab855a0aac509436986fe0e0c55a436386d20d8c03f4fa98b323aaa7a2c5d908423d127d3c5c10b2e317e2498c5e9f4b3c940104fa3803e066267fccff07793d862188f6098d314246344fa185d6100a7cfc39309263c527cec50911793d6e7ad86c89c3b142443d4c698b9631a470e4f9b855a0aac50e4f2987063ca27ccc2ad1f313ca679484049f330aac50a471d8e3a1b22778c2670a323bc26e2c6c51b893e5e1568f509f2b16cc36b48ad915a141c28488ae92e716ac28c897308dd060e2ec81831c6d19c633885629f27176c2ec88989f2319c413f4f8f8a2e21527c6c4870b62145c7c5c1a1096d3ca679483bc9f130d1c3ad83068d631ac42774edf803e0e6a76ecedd1dbd3b162cd8ec4976f0ab45db4f8780e21192338c6110ce135be2d28d6e9f0b14542188ee89f070e4c63b4f818b7617f27bfc1f110613df61c98ebe860b0d141824f7b8726165a7bcc2eb1af93dde35584049eb71aac7ad4f3f86aa3cfa357c6af0d3a391a7bac43b14093dce2188f7184be39e27b7c2ed18ce101c2c1843109de14547744f6d8a323a9a7b5c1f10ac13da6346872b0bdd3d9e2eb85d916513d961a283029ec70a9c64d4f618a2a17ea7afc4310bfd3d7642f850b10f51b861bf86e09eb70dfc6334f598022007c1614f578af6381a6e7c4891b9d3d5650784271449382e1bf8e0a9ea7229428588649aff21ec283887c874b35fc1d24e0d80aa016c03580771c193d461be8e069957107c6554f4f8b42169c2d189289e9b0d141a38ee89e9701c42304f49891e063a6bbc7131aed) (q (ReplayFast.packedGroup 6 0x2d6c5b38b5319121b7c1da84b10002000c70c8b608267052c5ae813303922daa099c2d716d20a24197809716a200f40a58b5d030a040c5aa81350c4a1aec5af855b08d60d7c184813316ce32242228c7c82670b5c5b48de30212249a072c4c9038a3734116818705320b8c73381aa812f025c5b480991d1d025e0e0810316aa13441ad8097027204cc5b58b5307ae2d940348b7f16cd025e0728096838313441ad847701cd0396268835b03822d945af80f91a8e393c072804900e20f541178013191d07060e08b63005e34845af41c1850e0b94195818505122d7c02084d106b603e407383b505a619f430f804f03810d76864835c8d270cac172872486bb040c5aa806916ce0cac691804b124e012416a8b5d00de01c45b1801100261a0433e81cb0ab60b940d486b90d260d74258901885ab0cac0258927009201bc5b1801105ca0a1c0d484b105a91a462ea86878212093a320c48b095d1876146834a8bef432c5ac44d1801e433a04bc09716b9133626684d089f317dc27c8596830f18740c381891ffd187600f82e0888f082478d8f24888b0ed41fc84448803045c83d4361992a0b4a0e4c1c91a510a26044828886b701b485a8b5e85af430c5af428982062d5206bcc9301ad068e1dc82d681b305f458240b3802206a2003c1050095000e09e803d0442000430f8cf70c82001c0d140018002000c06c40b1816202ca0e2c4c91b9a0b7a0e0c11516a502be6a78c7a80d3434404480410652014c0a58b5d030a01a430f8139026a04cc5b58b5116a602bc07d8d0c829742dc5af406986520a2c33e82d5096207041da80890082014c0c281c516d604e423583b90c3601a45a886910d6e03ec1b08e550296155c2ad806f00e22d4c5b68553080217ac22341c58cfa07041da81c5026a04cc5a88b5308ee052a0e2c1850082014c19480890c3a1a1c30d867d219233e45ab81c916ca0714234892700962d8c036807105ca0a240e083f9199d07266e584c91ded07161948691124e2d8c6f182e506b506160e281c70392072c5ad8b59030a2db2868c2e516c600bc867d0c900913956195835b0382378c1dc8e5501f62d42081c0950096040c5af464f839e06ec3278528a19b037c12050cb835e34a65ab8d2916bd43260848b5e9e6b0c7479a50198a520c242748302812f025c747c04b08ef03e45af43d988ee0f6225dc4c109750cfe03f8d831a920cfc2b64bad8a2221c2501c5110f29264e5018bac92533a3c4fc48e591ca264c130892891a7239413388d29fff0f341e185968f8f1ee43fe881704d2211a3dcd019102a098441747ad8f461ee43e347a38f461eb27eacfd51ffd402600f818920120b22863c01305bd338e04f8ce08f4b11446a4400999c6325400482d28f471e8c3d24d9186fe364420150c58b523eca861c1091cf93fde1338ff693ab244c4bb826113a943064bd891704c2277285fc42d109542f6214842f142942ee2888848a1730e8434f86cf1c95234e13288d2a16f025c85ac109009529f6216842f14f942ce13290829e8b142c7a250b182ca32fa78ac3891e2932a61248d9e8f030dfc05f83a28eff31646548c548eef1ddc70b8775885a10bc21487751c421dfa3bbc42908461ddc71087809d870ae481946b185da142c35884028f6b166c761405b80b601643da4f2f80ee01cc70b83e707ba11825d9c4290bba05947974b0196022eca6edc4291bb542be035800d008d42b620c8460a1570ec416350a980ea01cc13950a780ea01cc13c50a5857218346ce50a38bb2142c217868c92db10a4216896ca14300741cb909f88323a0420949cb8852272a4b5c423085a25aa4bec423085225f284ec4290846277a84dc05900b634ba84cc5d90a0e387a84bc4550e453ece1328fb31ff51bd62cc86f4a12b10a4346467b855a38da1c3c2eb1f85002e1c3800a8cef19ec33b5093890233c2848c5090305423e22d8d48a11b170c123508b8b5a175c1348bb8a113124427f4f8b8b623e2a843c4910a7a13fa842c15508c1420e2ee8c78a1030f1c644507f84e2039a83ec4191cba104a6d7cdaf1b1541ee2cb84d320ef332483b50798a2a157a83bc1e3046a069a83ac03100cd3fbe7f78020a0e714f477450718b7a11742ff506f84d2169c82d8e0f1a01416e0d0905a8e3b107c1bf8483055a392c176871c9bcf379c71c506784d2406e100825696f3124480d4a039406419c5bc40ad815202b420a506d86ce0c7a7edc52f1ac1280e0938b78928316347ed48e59406250413488e49bb305f411c8dd8a0d7152c2a7834d0bfd41a62d881a120ad2ec619e82e28c2f31541308616928b25147174b898b3a10b43464b7d96fa049408f8b8896fb2df40938bfe970b2ec40908bba96f32e1408f8b78a0cf04945fd40d581460352832cdfb0379409e1a28786830b061426281a8858b0a4c16250039bf6328a7a1c50d10a50dce036807b06e53cd619d8f429d9b0bac2094e8784020962740c14f02291f863f08a8b01a2242a73ec0990095396604c837719d20dbc19d832483bb06140ee81a6829702bc0a549639d0207c44b147bd887605940af87bc9bff39646ff84ae9c630ce4197846c9bc300f401f82289b630bec20c4baf889610520f2c1e5035918d62198db08c1710a4711453386fa3a1c1d144f38492080c8138cac8947166c5d785790aee) (ReplayFast.packedGroup 6 0x12dc718813108e60434141808503d633ca018c84b01d60574066903d0062213c193839106ce0fc20d5c2150ae206c43ff855f109a0f841f284d90f2621540d08b6302e220c40ae81ab181d157e0d885710ffe16cc425837d103208042ee855f1062098426d84d910a621542c4861520b506c631a81b107ca1e4a0d8c83101d618d40d8824b07c221440b8816710b21b1e0fc8cba8363216431a8571109607e410a81f10ffe157c1f0881910a209842128c3b210606c413a463590b215c405d884d106218d442590bf02ba370c35181f11a2918d607f87928ae30f9c2b845e5821e05741308cbf1af23a1a2b8c57110a603243c980bb0abe21440af842907ba0eb442688190bba179442786350c7e04b40858e5f0862388c284851110ae36c442446358852157c36385e9198e1424288843110ae364c42445e5997e36e431a4571818a032c3a4849d1b1212bc26d82b7075e21647f385970b6a16e464a88308abf15c42cd88530abe1674425859910b61d242f28641056e0afc7f385d5043517962ce884b0b36214c0cb8749032a315c2cc885b07660fac49345718b36214c2af859d109608641d886408abf1d242cd88530b3a212c67b88490bc615cc2b888571a521b8c42b8d290b3a212c2cc885b07163484085855f05d6361c36688190bca1b9412f87ff0b72092c101840d04811b962f28261106117962188d290e92166c429859d109633dc42485750ade096433287330bde21742f2844b0bf221441b78f3f16891b362cd88530b32136c42d455f8b36214c2cc885b0abe136c42c455f90ae34a42cd88530b32216c2ce884b0716348408586cd10ba157c26b88548d9b178c2b88d2909de1b9433285751032405c418455f90ae155c2f284b10b3a212c2cc885b0abe1ac66c390491ad1157e42b85570b32216c69487490b36214c2ce884b19ee21242f18571089621441b78f3f0abe1bcc3668f8b0ffe092c5a145e59a521d242cd88530b32216c2ce884b19ee21242f285730ae23ba421886b1109e112c428836f1e7e2d32694c59b10a6166442d84db09ae3e3c42c4d2190ae1d242cd88530b3a212c67b88490bc615cc2b88d210dc7213c17684ef0dc61acc6948c669a43215c3a4859b10a6166442d859d109633dc2f185711a42106435f82eb1e2534a608788189a430e2c72f841908623d9480e80c907ce1e4c663885099ef238406580c51b1208646ce4645821e3a1a0d8c16704be141c287850d1e86215c4248cb7091631ec42a884f03e20a0c336866f0d3619140d886411b3a0a84723884a83631d240c881b10ffe333e1018f828e4310942ce85dd0e423dcc7114cc3996a089265bc4d710a5325642e88530ffe099c26b896310a9324e12f86028df7177410086fa98f71154635c3911b252fc60df85911b612dfe13285f296db3e6c51682a915011a3e2138f1c8b1312042d7858882ff0e2c17d907d0765024e24581bf0c821a3c0bf803301252dae26281e496d316ec22885470bf52d9e1898bf096cb353c16e4b638022006c0664b6183c634ea5afc06f1aa92d7601c8d3296b7023c0324b59806a34ca5abc5dd0d192d562dd85fe8e531ca42ff4b5382a237725a8c26104d226d258cc06b00e605ca582c6f90afe128256ec203158f37447d249e59a9e0b82470c2b9214a1fae1d98195032e315a3dfc399072e31da3d7c5310b7a17f23d6c8cf11c11e8e00f81bd038607842a647258b7616d427146df85f634fa35dc01b001e066235bc5dd1c3d157e1aa855e8cfb14c42fe466784c217de0ae8d808a6b14d469b4561855a392a15dc2bb076513462bf8c6a86c3080c12480c704350d2e10182491b310b5e1a582d70e1a0d8223bc15d196d11ae2bd8577085a363a1aec2030492330a16bc2d70697168444f42f59f22158216bc2f5069614dc16b835d112511161938323051e0c1a1aec5a506ba2b746a1825f13ca0f8c3f583d782ba150a1aec50706ba0f5c1ed857b0aee16644e483e30f7e0c96216832487af0d742d289d686bb141c28a835d069e2c642af435d86ba113c1b0c5a511050d762cf85ff08fa097c1adc1570a850d2e2d18896864b02fc6c742f58b4614f444b42d7846e2bda16ac8c111520d54437416f82de1192169c58d0b2a0902162cfe509fd0a2603c81a8845f365416284fc845b0df4156842b074107260aa8464837f0bec281409380c601bc0498ca1037d07062168429158d061e18f8667064906162ce8fca8297164c2c5823e8267079c6f841038f461eb413382690f5d039617a8d60812f01bc0d3406981ee039a004ccc9035100160238dcd218d00060008b6d000a2d941a58013219d00160008b6d02962d740c282d716d20a240818b55012e2d4409a803d065600140758cf916ae002430f867d05aa3bda004c05116b606bc5ac84c51c01001616b8b6902062d540348b67012e2d44268800507722dac004804f1ce62d4a004c10316aa025c5a882d716d20a240a58b5d030a0cac09a803d0c3e19f486482d519f22d640d78b56800b040c5aa809716a20b5c5b4828902962d740c2832b026a00148688008800b052c5ae8185012e2d4416b8b690656040c5aa81350512001486883608003052c5ae800116ca0b5c5b4835d0bed000616b8b69065e052c5ae81850512040c5aa809716a204d45af80e516b204cc0288053009e)))) (q (q (ReplayFast.packedGroup 6 0x3ac10e808119023dbc674823500460a1c172869301ae19fc3408c910d7203fc25880eb043a066400084d709aa027c07680d3171e04f42ad852d0e4e29c2143c02319d233e40848b9e804705f4016809719f23dbc023808100de334425881a3038e0cac25f85c301d60874026802301fe04241438bbb013e338409d813d027e2ffc611840118510a1e195813519c2027c5e740238046127468b4235805a03fc075821d0332127411a800117062e641dc80ec846b0cac0268023182e2f2c09a8ce2838f33e46408f6f19d2071c11a8bdf16de03fc0938baa846b00b4023806f19a205f431781c7096202646748199093a12b411a8bf916ee2fd4011c31500460b9414386930cee0ac211ac02d008e33e408481c701322fbc3178337005a011c0378cd119f205f404b81c70ab6432c016804700de3344035817d012e066425684d509ae068c31781c7008212fc2e18099010201c4674823520f63084733837b18ae0fbc234832705360c4c5588a1d15022a4c3bc835f151216941728e4708862fca317ccf9038e04245f641c781f633e20d1c1c718da33e407d81a2838f00b40be804700de334467c809719023dbc06790cb0c5e33a40e3462f82fa328a1dcc6830c5d073e6198ba901fe049c5ee41c7838e073c0e58c111726049c07f8bc4838f0ee40e38b95182603fc0938bc687732e6c60c80ff024e2f320d1cc8103462f940e38be6834732040e981cf03962f8c6ec8c3881af04fc1dc80d70345309e09a813d184d339e0278ce6a1a7102c1a2829a8a5b0cbc0e5855b0a5919e63138679056143460f888c0a19f166c2ce8ac8926716944994fef98ae0eca733ce671fdd432e2e18d0f8406343a739c3831391314600e8e729843165c5fbc399072e00825b9cc2118292d9e4978a0904c2266a189c31316ce2dcc18a8bf686530cac197832918a1158e2878562a19301ec18050c786da15b24cfc5d70bba267a861c2cf160139b64d8816514a506ee0bc81cd037507166368cd7047d00160e284c9003e001403781a880b3016473650bf80da01ec1bb4097812e011a76bc42f142d302e2168ed68c3f33a45d18bd30c3e04946058143012a04140b6461f97a6307c67481271745185602881c70c3d145e30a8516a16b05747d94e578646395c18f50ab916214444374f9d9f3a22c2850c56720c5423e2878700a1071204719507f8b7e413e22585fea07b10c463a501985f6358280bcb6509a50e1e36e83869987330c140500582be40f27f9c1651f97043c32d4fa58b3614345ab4f9b84c224ac8344bfd9df22ff48344f918b36424232dc2610cb63be22b1c3550ac53e3e2118a409f073fdc4ae4e9388622afa72ccccd1cb11b863708e93157d3dbe04a8ce49e4b017416b46b58d6a1acc33287311e491a5634a82809ec3164c2c880e301713cfe211893c8a8315046b04dd3885a043c1bf8405880a3a1a632cdd318c936fe05f8dbe9da710a47694f25a00a405a78ec42912bd3c6e21489869e2705947174ef984c23a1a77bc455154216f42ff840d1c613bd60b28ffa893702d424d8114939710b44e54ed189d606ea755c029124e39f41934e8f939e148c4e84e0b82ca3eca6d2c4af0c820ff2206c39108aa425c5508e0b08260d1c20684cb1b49395622a8aa10b7a392e2ff8e31829a1ca24c4c9891625386672984129c170e4422a8aa10b7a17fc75f8df1829a02d26f4cde31c69355e81284491aae11f26f1c3cb081a36f222dc531212d08ae22d822a9b2309a437549338b4e168448b45b39f6a16cc49949458a2225123c0c41f0f010cd60b38d5483470cd40d14d718b563bd25a9c41f1b210bde17b90a085af10a46b8423988d20b5a0a2c23916a501a60a2806895d717245754dd18b7a423a6e6c0191bd10ffe2ee83fe9b97175c7684db98b3a3aaa373c59d0dcd36be2108f6e9b33082c7f94bb78a122eda6bbc5991aed35e62db8e8895d716845754aad883e382a104c2091e490d0e1a18c890786323a06ac13b01a9078e2c68aac835b078c0d64427884e0ab46d74d559ff61a5634a8d009a93161c12c4d47884a34de7ab8e1e84bb066c12e4d298a2a3592690c43b209d34561308b289a2716cc1678481034212e2686c68d06b21afc70a8f6108d933de1348ea0998f16c482d430d817e0c3265fc43b04d21bf21bcc37918b5115e22b8d489843156c6104cbb8baa307a0b7c14902dd1a0e3418692992b0594372498f82ce263a5a1c1a5031d2ca61008cb0964f16746c74b238846043c7bb4b0b82ba3fea4a2c42b1df10c962ce83248e8f02fc70447458402344a399c42d017e39a46e146f382ba316c34a8ffa8dcb251473846e3871637cc0c046cd88963ba2323c2c1058e00d41914635821e2c2a30ac6151646148c59346158a3214745904517964a2cac28b8b288b131424420457180fe115c2afc0b7082d12de29e8d60850716fc11f907f048506c62cd859d144d06ae28184fd03c2154a0cdc0510c8d04c601c90aa806315c442581b1035616e4125820309b6214c26c8831103221545ae80310b22043405380f5081a1e4c686815d082a40f4427410d8482090c0f180088063120485f85b90aae212c05d87450e8e02ac2cb837b07461a7c351869b0d9e1b64339863f0d7e158442480310f260f941f680f5109a214412082430b5e059473d825f0336) (q (ReplayFast.packedGroup 6 0x77c0c6829b2005033e12a81110362060c5118a27084214440678a2b04a6136451442539296268c152838314420bb428884210d060f943e5829d089e28940b386ff0e0213d438d86db0d56094c6d742a5a07a0bb4210829d86323ba2067c94b144616d429882a50cfa3ba40aa83850366077c70082730a623ba421885b50cfa097c14e81ff0afa092c12180cf0796101c510429d8d0637f20c1c255022206c414e818306ae2e7c5234357855a1444215860483070ab4288842b0b6a14c4152867d1dd2097c0aa83850366077c13984dd03061b243688cf50d42095c2c383a08307158423f818309f90a76521837f053a3904152843118ea296a14eca4306fe10ac52c829d14b6121c1ab903d1dd10d5e176850b0d06393214eca5912a626ac52185b50a6219f4774825f08620e140d98e01053a15f42d78257146e198c1f2870d0d861f4c4c78a4c853b14c477484310b6a19f40aa825f12a60dfc34183570a360a7412b847f0cc613f43598fa08a3710c40ff824b0486033c1e58a37080f043c79443859a7e1c0c830435784be254c34188f704e608040ef829d08fe418212ac111036209545078a1306fe285c4a4868309c6390421882a51436142459142a58cb214dc2dd8491054a3f6a14ec6d71a96197c1758257036634fa12ac11103621a0c12a8a431446292c7d5851108561be434e822d14660a748488a46853b3eac34185310e1a351c520425584aa0a7442543198a2a1ed2188c6831e3e1be2152cc7d053641ea12ac421054a04440d88683144e297c4d5837f0622296c28582ed1e8a31d42188e4114b2168c243825509e90c4652f837f084214c41888a591c823f6c32c843105d6097c2018e511ad90c4621085a3063214c41bf842119821c2432e869b0d5a391c1888403086217ec2c585bf20c2351447b43198d061732152c953129e252c14ec2ad0a223bea0c1c2030536165a088c29d153e060c0888a131292268450e81b10d06283c1bf82a5055f10c459142a5941e107c34186ff0c223ba40fac5151ed5044e05f87c882230a740d884070222288c7d58b9b148d0446203829d153e060c1ab81b10e3a0a9451689a3054a1dac3b682ed08421a0c84786ff0f6a39dc35586d30c22145428d81b71b5e3ba408881130862100c793838514421c3451283190ac60abc0fa86070c291c762108407053a2a7c5158f030c0b0dfc3418e06880f0a740c1835703622e54513435792ae254c4a5894f054b0ab4176871d1f0a034a0c1c29d153e060c5098a1f141e06d6341841f1ff9060e14e8a9f03621a0c5c98a2312961db45158a2d0ed6289c51782ed174628a42dd89a305da108484781831cee1ed43558cf5054a0abc0db81b50a2a146c1ab86051e8a101c2c3843119260962302c111022618121abc35703ea36d25d1cd7514592e7e1568b9b885642425c9c1b1053a2e4c5ca8a9f085606c434186ff0df21b3c38582ad1c6e158453685790b952e662188e3e972b296c521837f021e3d125c9c42b12ae254c4a7837f176d2e3e0c284310dcd0a7614e829b096e13825c6c26111f12e0e00d8ede8a0b251474e429b8b1a0a6c8698d4089bb253c5c18954853b137463e84e71e9a0c0414e8b8d0a0a21225c6c5b50b2e14f475e9077195d2e0e58f86d10d42391a26ec4dd109213e4282c683170606c4429884b08422dbc15686831b66391a27cc4910a7a141226ec4f909ba16d46578dfb0a8b15140de4b839486288c5248a451f5610ac0d144dd896e13725bbc5a31c3d13e60ef81bd031a062c27c4b6f8a1e144452e406780ce38b40198640956328bc7d68a5e83db2fdc0f6802089ef112c2c8858b082613dc2b84a938b6a0e2c7748e791cbe361c27b8df10b2d2a2624c85968ef305ac81d4571889617ea17ec2fd0ae11c0e24b826c8dcf14f471f46938ce635da341c5dd10311a0634582f08cff108c7bb46778bb631ca317c0a701cd02c605880e68bdb15dc2c08e088ab70df4593452d8a1a2e22221c5ed0449109e1bf832488030df437343fb8b2a0eca1dcc4491c69002e1fd800a866f099c74643159ebe3602189c511084d0b2e7348286856309841404287885a326a110c22117c108d62118b56839f124429e8ea2838f2b2c2c88d928347166c74d413d9dba04d627e850303c2419206cc27120e1035e130905b1c1e3302069ce3705963f0a04fc1551c7e09d204bc0231b3d0216042812502422efa042c001023e2e32041c0571cfd02060408ba301162e5a040c083010a30fa011c005005a011c0378cd1098a008a01ec10f134d008e67c80ff004633a467c803d02122e8201ec0d30046071c0d1802d008e01bc6688cf902fa025c25f85c301d608740408f6f009a00f45de8c2f013e0cbc670813b027a04fc6008c25080230b201ec0d30046071c01e802d008e03640d18081026a049c5ed8bd7065e0c5438140d3804600b40238cf901323dbc6748ba7185603fc0938bd8804700b40be809719f20924016804719d2026406c8023174600b4023806f19a233e40be80971ede020404c821d0b8612fc0d180d9038e008c07f80eb009a034c5df8c33013e0cdc670813b027e309c60184011861034e0268cf91ede03ac0be802d012e08740238099010233a40698337039d034e09a8ce1013e2f4a011c1c7034600b4023806f19a233e40be80970962) (ReplayFast.packedGroup 6 0x33c40c81131e8621440b281f10e41044e08980cf00ba112c366851507c20fb414d831913621f6451d842d02ba02fc6e1869f0d461b6c31f812d0216105c17582fb1f8629aa192c2fb082d0c66067805d053606c4216850d0b6a112c2ff825f07da0f843418319134a1f340ae871a863316d422585ff04be1b3428a837d0d0638541a7903b02ae1c6c19287ba85370fb41f0868314ba28dc3e98f430631044e067805d03620a6c0898a2d143a2db45b7842b06ae26c452986831cda3dc21abca1d08960f8451d837d045a1a7c367842b176e2c7c1ab411382260a96216842f141d044e14d850d00ba06c4341811308961a3437882a50d0606c402e81130536143422a86f90d3a0d6c1bfc9a1045a26921adc29b00ba044c2258455086206c4341850d0df21a7434686bf06b62afc50a435b845a39ac51a411385361434067881900ba06c434181130d1a1bc41ad82a5941e268c1528a2486b7017440c80cf053606c4424850d0d061c0467a8e7904be0ab4703837b0b0e3b8c12c411387c20fb44258e7904be1434341870119ea0abc70382ad02262842157c37b0b0e39245d741138d061be434e837d045a044c6c7429b819e06c451389ab0d06285c2158b6f14ba1a34378829b149a0a960f885628537285c5b7868307c20fb451b83190fa5033e067885a836b16941be8e1f0b961c2434d86fb093e326a067c0cf10b1068e4d882611cda3602067c1a3036a143402e8683019e115414d8a251442169471540cf8346017440c81b510961434067859f0b4616942fd85ff0a2a097c1528425149e28d437383911c062942152c50d055d033e28680ce834701740da850d034620640d8837f13460a941ad844b0b3e168c2d285710bfe28a4510851504be14f41c88e0314550d6e70d844b0b961c24389865d0ce6181c47785bf0ae217fc12f81e704e20d8c1ad903a8c0f3be4130812305010dfe0da829b8d0610b47dd41a3836a06c40d18a2d141e28bc21782a4834706d434181a31eaa0a6c1bf8a1d14e22db45b78d3686ff06c4341850d06fe287c3318a5486ff06c47aa82a4853726844d982531351068e34181a3143a29c411b8b6f0856387a0d1c1b503620a6c286805d089606c43418a1f156210ac0d186f914ce1b143738e3714d906d602e860714ba289c1bf8a4d1e8629742128a5f0d06387c0da85a514b631ec51b437f80ba289c0d8842d14ba3d0c4d58a5f0d061bfc308837e8c0f06c402e8a271356285c52e842b16de1a0c37f86110c0e2934331c3551bb5181e2158b6f14be29741bfc6831a0623dc2df81f50ae10c661be83248627080c5b2425388560ab418985790af642e20c1c9451b15033e2e587090d062e2202ec84b0c0e017406781830362206418c884f0362094c41884d906fe293c802810f0faa1b841f2843314710dfe1018ab90b6a1a0c08788510dc210c477485310aca13747c48d7d21250c6626c8319134e290452288f302ca3e6a18cc68306fe094c18c89ad11b6197e24082010b6206846528f850d2d0c6618c8615949e3fcc47c431986fe1a0c240810f0c2a23d480287a707ca0c643704615840216c46758ef88c0f206402e884f07da20c482587928c0b16d473c903f1dd517360878bfc8b0b163c2c982050cfa328c830405d80ba212a20fc4230e0233d40878e410cb210c412f8d490cfd0c8634186f91c461c2c21882d799823904514405d8306033c40c841f1572213c0d888531062017426e88510a62043c3708431086617ec2de884c830b390442a405d86fe1a0c0c289b314aa043c6ed8efb0e0217a41a782a10d5618fc204805d05ad06163418321021e061437c84310e16390466089ac86430dfc3418efb0df20a843858cc106420d3c5918ddb0862390452743218d0617a431f87010d56043c591840908620bac72083211e4a293a20fc8190306033c0d884510d06214c26e841f149608e482c451b8026321a26ec50910ad107e341810f083d11461b385310a9a1c342b684dd08a20b74271872509eb124481a44dd8a6211f468c85fb0b7e37aa20fc41f06fe1c0470386ab05421024175906c8843043c3c084079b2e3a1a1c2c1b309fd0c6621988f08307212c0c180cf036220644278853063221621abca6b20e6299218cc50d083e0dfc34186ff0e021b3c3558cf5021e2c8c6b3843105d63ba473c851504be385412c834f0b0a35f4250431184c23b4a14ec2612085094e4d58a4d021e40143e983e50dc210cc51b4035806a34720c1c84b0306213a02ec05d05d60c820c1c85b03060a7420f868304a629ac2848ffc84a706c40c18253053b107c52e8a5b036b1a0c2838ffd14bd060e0d88183036a2924525829b885a0a920dac183036a09562868858836b06c40c1825505360a740da8a670a7a0c42157c6831ff90a963418ea884a71a0c129429d84aa0a6c1bf829d14e226cc15285bf055d0c462df837f055f1a0c15785fa854b1a0c20f86ff0c2207d214ec41f06210a6e20f837f0d060a6c34685e90e12199414e82a518b226ca152c68318aa06cc681908714cd0a7647c84b70a7a0bac5cc86768537107c1bf868309020a6c10085b118e10a6e3418b7711fd0956341894f12b2256c129c41f1d51060e521895314ba060c52c8f430d06043c5c741839486297452f841f0d06168c7a18e1e819f033c4244111870a))) (q (q (ReplayFast.packedGroup 6 0xd9c1c5844b20762ebc7208d5914723ee41d9441b82ba108c2f380eb0b4a316c68587090e2607a436e86730502097c32c845106ce15b428a860505420c9c83682eb1f86255c5238eb10896106c47d4451885e2122067c06903fa1144067443982ba0e1c211805d00d23b5c52189531d620d9c228838b089640ec47b8baf1c82050c2df849a886b166c341815d0d1a1c6c384825f18b6330432c8a38870f0e1c42d441b8b7e17fc77582710c950e1e02e83db10a60e1c034859b0d061a343848c5b1982253451c841f0b7614dc2b88a32870f01a485d845109b9044633e81110bf50dfe83585fc84c7108c70f41b9821e319a067c423085e284a034c05d0d06139c1ee83eb07ce01a44d589b1134a1eec4d4859b0a1a057c305843108663ba473c89a707162a4c72f86971be212ea034c05d09ce01a435980cf0b360f9c34181b91cda294c12a837e83730f9c1f5868303721f440ae86c68373059421481b883eb07e460a41b98a1a166c3158f730e35033e52e8f4300ba139c1f38a4d02ca1acc0348b330852033c52e41a3819232a2034c1a3049601a2067c6830d1a1b84378825f03ea32ba034c1a3049201a41fa8683070e166c20d80cf136226cc4d484291d51033e1c3859b019e29c452a850d03e22eca067c05d0ba21c4438986c30ce606e42f38b6f0166033c2868c7b0ee21dbc7368a53149211bc2a1828508e610e421a82631d2906e62e887090dba166c3418ffd037242f42148a410fa231ec22a8d8707ae2944175825f090634a4277441b8b361a0c4ac895b0ed63aa21c3c68314be29744d58a4d0ba2059421487110e2615747fe4069834616fc359805d0d060fa403489ab136226cc2cd850d1d521744211870f134e184481d8571069e41e2034c05d07b616fc36d876d04aa166c1ed85bf0f6a108c217841b0fb61f243e785d108960e2c03485710e12361c3eb8515070d106e20d825f0bfe112c427441b82ba106a3e6c7130ce633123dac6831ffa1a343ed8a3d0cda0574140825f0bfe10c42258a4b07062c8a3b6c59b0d0625644ad87b11d520f5c38e825f209d1b6e52f8a5d146e1f4c2d286d382ba07c468541a38baa1b6c34185630b36068c3698ffd0ed61db43da85d10e121974392456392a626ac52688f704c205942b147b5885226a23b6c42911e91dae21489508e4b098477c81230a851b6e02e83e90db51c8621188f28e3b108c4a7470392a6297c4d587d30cce23da370c6830d1a19b41408c7903e239b236fc1551e8e09ca369c683136629543698ed2893f115424f46d78d061b5a36dc8191062216c3ff86670f251b5e0dc89a68da7256c4d9826111fd1b46059850714b51b360378c828d67017435984e68d8b18040a38d528d670fac1f381708c0716ec29e86028d6301c403d816c8d472dbc0678a168d3f114c2ff46978d623ba233fc8510ffe213433187928cef09bc822466384c2059c4958b288c0b390c7858a62834714344ac8a71034623f22b1ca5f1356360447b44798b22165480b441b8a86216a1bfc60b1ee63b4a032c09100c90de6230807103b60cfa1abc6831a050b5e0f881e382ba0a120c2c43306f1033e288850d143902ce284850d14d501a62258d9280bb06142da80cf00ba02cc5138069072211541f0845b212e39e47208a25145614541bf84290f6a0bac20d40698166268c5138185019e01740d8868303c628ac0348509144a0a6e21481651ee1078e4d185b50d0607f4190867d144a283c12f83568167033c02e863f10a62064067818503620b5c21684d9109a137442b88550d06120c37c837d1b1e02ec2d78c711d8a07fc0c8821b04960a6a034c5b508ae112c2ff90491c820dfc5d78319072e0e641b38eeb0c0a01a40a38d630baa0c9c0f180b3058d0dfe0a681150732126a18cc44b175e11e420b42d790a6033c02e818503fa0c8426c82d706310d5e2888ed2863328d450a8f99149e144458f86d10d4208b216bd0bb084a1a0c4248f97109906160c28a2700ba033c16b83211456142451781b113460d5c51284290631061602e80cf0c7e017406782d706420d5c0d8885310b610b434184dd0df21a3438586bf10a20dfc4d28e9303090dfe34184dd1f510d5e2258e4109c50c8629882fb0dbe2b2c0c6858b05fb077c33e42d7819e206402e81b105fa289c5078511145e268c2178b570e120b5c512831982ca0c8216bc44b05ad0c4e64484d285fb033c02e81b1085a0c6442982fd062611547208356830b33040c243578d0606c42b186f90e160d5c0d88ab1212229b21abccc11432094c52743138ac610b4341868d0d7e1be434e870b06ae33043318e4108620dfc33b8abf1f310bf60d8805d019e214c2168b8705fa0c4a33bc6830df2381c34e857b1c3e0d5a189c45b0a621a0c85d83130df10bf603e807100f60bf2189c69d06260d5e50f822d14790c4e34e870b18b233041ab85bf062613d4331ca19045a28e231fc4551c82127a18cc42d019e017422581fd1c82127c76e831910a5158e28885091435127e2de8de88633112c7208e1b063216fc22b85710bfe14ec1f9827100fe0db43bc435b9b0a15c21abc8ed045a23c218cc68310b6215477387fe83fb14c4225857109ee34642c685bf20c207f45d740cf819e212a14dc68310ae21343ff848306fa08047ca411382162a82067c8591062) (ReplayFast.packedGroup 6 0x38642b8465f84e24332055c0ab019919362ee85d91285192e22a8e348a7709bc29d87828c933b842188ecc8c17123430541fb80da07ea323c3cf1b450dd6037807d06e9191612480db18ed18ae358847c889b113423e461589163f7a162ce01058918460b283508c1f31dc2468cce8c17123c0e6417380e201ec0b946058b7e09c434f45f786fa3c022b1c01f002606622aec42f14f514b672f834509df0e2c83e44dd80da3e1a25dc3af0b2d126e1d5859688d70e2c2cb4459a0a61caa07cc23f01f2091a228c0131b99073606581cc887311940a78418886b0c7c5ac832287270d9c323906c823702fc23540a98152046a11bc23715dd082e0b58132839b031401040db8416036a0dacbf715b9066e2eb8bb8814f029c121418598da421a0c1cea71e1a3efa0bcc3931f4d02ce01e885a81473b3c37b403d80ba0c4c05180b302f200f4680849b0e121c1c389865d083619cc743810f134e3bd4520403d816601741898d010e121c1c32e818308363a1c01e8d010e121974743870708363ab40ae810f07d21f3a0c1c3e9087105e602e845907d210d2059c05d1202232446d8d5502ba05943d383e911e9028e02e8313016606142d381830b961c2438387130cba1a6c328867308a203ac22c87270dda0ce424d82010dee419c7098de1044a013c09d80a302f207340cd81b51d5a09fc77a811f024638946e18a24836b169c2cc86831396268c35b81b51da2192406a449b926a3abc4a84459936a3a0c52b445181660fdc0c1c1850b4e0174189845108b2340439386ed0e121c1c38984310672197432886730306080437b90671c263784112813b02f207340cd849b1d5a09fc0b081231bf21adc3268ed08937042c2cc86831346043c21689a7036a40944d2419b9a021c9c37683390e121a0c51389ab17123ab427581610335060e3418953129624d45c48ead0a22055c0c144598b320174341895d14c228c421681b507c628fa228c5a7062610d468087270dda1c2438387130672197434d86510ce610e410086f720ce089c112804f014607342288ead1a0e3ad43e58e250246047c6e1445182163f240879025134d10e649a8eb50f6110d64da85f70fb9061602e8313120223dc46488db11de1684393842d1aaa10c435b815702ca144447a8eeb11d9060e77589488167017434180b3030629d452f8a7111fe256c2cd850d0642292c20d81850e01107e068820104d2107c658418591fe26cc2148a5506f205740c2441b84d2317467a841b0dd5107e329860f0cba106e21883571d0d0de6372865b08620d5e0858e5e8643043c21183568307017418981830b4e0c8405985cb0e121c4c32e86731d0e042c1bc841b0e4e10c472f841f021e292220fc5990a1a1b5c0f88fbe883719747438a73136a3e940918d8086f31c0c1f485628307017447b831311fa143448085a10d060de470f842f03050c86059805d12a62564286895d11921a0c1898d030dda1c9c217871d0a3210c44a4838b1b26255a0c1ce851d421bb428a841a8167216c19081b1083e10d42d08d010e121c1c32e8c5d08a202cc4778a2d04d2419c2868cf71b762d5c0d98a29145610bc24881bf141d02ce68087090cba1684341818308721bdc833810b0366116450e8b8917e202ca22ccd010e121a0c29644518cba1a0c5138a5d11ee1bdc8338b89021606cc3518bf10da110e6341852d11f910d602e868314c224045398a310b4e143482c441f80ba254c4a5895912ba143421684f0883723ec47c901911d90d5e3808cf50ded0c8602e831308360c8402e831303621a0c1ab87090cba1a34429850d083e25643228a48883f23f446487211f49106e0d88683145e297c53888ff12b6292c216850d0e890de648088fd0e42143427843578b9634042d3890084ab09547a18a5c864310b42118a2286270c4c46d831316a224d2189cf8304c23fdc480429b86263582067c59b19e101a66a78c8e80bb017403480cf0b6a0c8414d838b06ae1b8c1f5824b04060f746cf84d9018a039c086429b819e01740348321083e214c1ee8379106213742cd8683053621421bcc5b50a622e1c33e8ee904e209bc1bc43219062017406783211caa107c21a432180ba033c20f885300d2206421c841b086a269c19088da8873033c1ee805c886b20641f5867e883f033c1f3805c8837390436f865886af116473c814d1cbd0c861908356870f118439443578c2a26b2190c10f0b361a0c5fe865f07062692067c0cf10b506161f487da81a70d245b240cf9062033c069885300ba01a40c290bb09ba214440c832107be213c426810f1add06160c2842910a1061602e806901921664341868d0e1233040c28ca907be0d5c7d48ed316e228e21abc5bf00d201743418951149e107c3718a40830b01a42cc86830d1a1c2466081851da6097c32c8b8d12a906161ab88f481a701741f480cf8f26216c07580cf01a610a42118a411dee0fd2069c0cf00d2214c418815d030a10d406984dd064242ea0c2c5bd030a137442887af04be19820c2c5990d061a3438d870904be330432c85ff149e10c471140d382ba21444268185109d033e1c3842f084601740758069019e297c5258a1f03fa0e2c2258a6d175e361c77582eb16be356436283b30a2a0a8406940cf90620e1c067842f0846179c02e83db00d210e420d8a111466)) (q (ReplayFast.packedGroup 6 0xecc4be837b0df503be2858e9e804f169c0778027025a17642e58709036e236a013c229004e135441b85a70b961c1c352870f0db204ac41f821f1061009e1a88229139a169c2e587090bb2009a1a8c509045217642d385cb1e161c2441a87b306a20e7c70f43518d3610b46e142d79f7a1e9a114c0ef025b0fa40054129889638fa077c5d90b4e172c38787070db21a9409480ef139620dc70f81b7106a20c410f88ec8257268c30089ce81df002c064812d025603ba096d09d1b5226f2095c0a50e862382094c5a70252272c2ec812a8253169c00580c90bb204a4095c5891c3d04a684e8dad05423c2c3e74113856a3f9a078c5a701df176470f400b8016203c005879d001603bc1eb8261105103be420800b80161e3400580ef0ba21c4c33980f105ae2042078c00b01de03c42e887110c661c2434d86390bb216640ae83d72146200409485e70256200c3e380bf0e6604b43258113100904ae39d82b90c16065c0ca8fef017603ca094c5d10e123ff43d884230572182c1e5880681e31b5c2ec8ffd0ba21c2436585990f76202c3d883d72146108c71b8801100e0a84424838b1b5a1f1c66a8d9b175d03be3fe800b8bb2172412785990b4e172c389870b0ce6002c07781f90f221e7c28386f903e20a14091812b0252301c5cb8bc919aa366a077c66701de169c36940ef8cce141c11485a70b961c2407785ed106903be2d385cb0e2218cc1a885a707b620dc06880ef01e204a484c46678f36002c333882a9193122478a479b8016210a3c7c15704c240ec4b54781885a20d228dc5c909cd08a62e4800b09cd08864e58e1e8017169c2e587070ca2002c11482210a361e3c83484d50f35146e2d385cb0e0e194438786d907ae097c3dc84d51a86146a1e5c2191b59088611485c900160fdc2d385cb0e1216648518171044223243ca42218b92093c0ae83d709aa0fd41c487c704be16f42ff83310796088460742298f22169c2e587090d361c44319800b11a608a44188835085a02fc3c08b75075203cc41c8837054e055c2248eeb106508a63c8800b11a6169c2e587070ca2205c10083db106e034411481a111db135441f48d38b920fdc3c883518b4e172c38886c3107620c40af83511066232667c860a911308641d947ef856e3f9a300c48703420b3c25c451b873a1e6c4138d1511110e7624381a120d212e440c82cf103d002e00587ef1079040e2c685fe81370684607400b8b4e176428488c918b23c2c63487090e260a8436e86731a06002c1ce87d510920d9c83682eb1f8614542b681e90c86024469a81030136018c28d86008fab2e2474f885e873b23b44b6400b8b4e3c2c150800b11a6232462c87090cba17642848d030e4a1b2c01e8fc71035002e1ce85d90a1223242e485a718d2340c78582a10eee23b44be88e51b5a0bdc06280cb05760fd43ea800a91db316438986730e0e19442d3826120ae06bc13f48e5885e206a464c5090b4e17642e587091192236e5c488348a3740ec28d48d380522122464c5a70b961c243658e3705421764284884f10761b742cc8ffd2146108c41c8dad09de032c1758fc30a2a20cc42483671e4615b23e0c7c11df1213e2148ffc8c97200c69888068bdb02fc21685ed17110a8e3268e1e836f141c42140a58a1620ca013c5891711002e1c485d90b4e0ed42848f0b1a060a841d980a50b4e31a478580270bb214246818c590e121b746b584830d9600f4151800b12fa13bc1758fc308522612052c5a71e1631a40138c590e121b746b584830a121b2c1da805d0c960a8c4be800b98b21c1c32887090cba169c2cc82011df21dfc0db86fb1bc20294005464b8b7a192c8078aa0843f0df42d3821e9097142c400421f890e3fa416784b9043e0efa305cd9d1d86182c85247ef8f32199c41247c1823e3ac2265c7ef0f8227b2115c22b09950aee2ca82ba81af168c06b45b38b4a16ca268c57709a107460be81d082f7141c0bd46b38b1e1aca424c367064d08ae2de822a868716648674295852a0d0a3eec59b160913462ef84d083a30044804400383a2000a3edc203195912162158bb685470a8c24284a08faf17042c987d71fcd14b6277830300f6366c29645518aa23ff2359c5950d662eba164c71500720b221d7c5970e2a0ebc8204103850a09fc0ae81028fb30a8471b449389263df23ebc2d909a51f5668d83911f4d1f4e21189828f6b1b2c4cc88b30f6a1f4c71c89128fa7169c4cc88811166379c3da47d1885a108c48747cf885227b23e5c38b0896392c5d747c9884620823ddc42910110aee10281cd05763f9a3dacb8915a91ece5c489c68f632e2440147a79ce6271a3c1c44b1baa40ea3a3c42d10ed15462ee85770b0217644b887470f650dd61ba85508237166408d90588ee316ec610476f884624721c1c38308822c8a351c42f0d451db6216842f0ed7108c53b4745885a10bc53f4721885a1c82391c42f12111c862178a808aa30d042a8471d9a62370c570470388ba1c8a378c8d311c91576216855c8dc310a421789068dbf10b42178a848db710b476a46d79016142440745898b123c444fa46d19c3a21da363c42d085e240a330c58b0cc11ade424850b10ad00f62e4803c8d67112c35946358c6a2672359cdf10bfd1a8e2118a908d3f0e5463b46978b020e8233fc5dd0bb220a2330c5910896) (ReplayFast.packedGroup 6 0x220a442c42d08462b02096c42d0259220e4ea887991be099413388cc8bef2b4c55785f715d921b62eb88678bba20ba3a7c7590e9d078628181e109f9213e15382ab1545212e15482ab15051d1e6298746901f19048068134900b057c0ae89f08fe31fc40b287c48f9f3f9c3d187ce8ff73fb427e422fa01a3fb411747f5898a13fa3f5cf07164d186630c8ac88fbb176c2ee89808fab14343cc882510ee225480288a08f3f1e7c415887d114e401444d47cf8b261ed47f347bb8bb617744bf47b985fe427a3dac2f90a05109e3fa8acd084e2c0a3d9c5dd13191ec63d8850f0a1a219a3d8c8af0a2221b23c8c79116391e9e56b8b0913361fdc8028b128f3734e43b8479195fe262c19089248f1f12b427147818b82317c26943c98792165a1d8c3b120991de625e8ffe8ccf00ec333469f9d7e3df434f4771892205e674b817900411dae00e82c68e8f29c450f835514a90d460ca84ad06a11d0e29784f48d031a04312473b9cc22de239cc1dd16d6418a220caff08822b9a36bc641201a34ba369cb790da3418c27146a59912130c6ca41e183c206f233fc039015519de25686679f460b1a326cdc91bde3ba2319cab501a2244230dc6690d3118664c589251ba62bfa303d037069a11922c4c59d0dfe1b3c15584a10b06381a276cd8907a238f224fd06d060e321c3588eea87f710bc2f3884f08462a3a1e5d0a30ed50efe2118ac2873b10bc42f432d885e108c4314239884608e218ac42f084626ea158c42f12c10abe30285bf089615c42af834706060c64151c01d022908862df8570825b108c4e440ef8d961b7471b8f791f85018621684231575009e3028b690cee0d8c3bc807e8017009c407800b00c20f8c077812d004e10b440140ef8bb2009c0778f391c3e169440240ef804e018409680ef1006201416582a1036f33a442440ef8bb2212c0778db91d3e2412077c5d901de240a0a0c42f11b904b60968061804e1eec013800b036e088410f83090bb203ac2e88ffd0e121c1c38887130a0e18e434d86a50d8619cc40187fd0e6e1ce44048165157e4054142828108620cb40a0808b03d6186c679861905460184402810b1b7a1fec087880680c3059473d8061025d0a8e6e18c9b017a0b9467083be8443009c2ec86d71ff906de01386e1004e17644258ffc83070fec10d40278016009c0c181b70546087c15741b78016060c151821f036e088401383e30b4e172c384869b0cba21ec41486d311150a8e110800b004e0fa42d385cb0e121a6c1f1886b10f6222c7b188568443009c11081b6843f3b0c06488e0836f009c4204183804e0a8c0db800b0306087c1f482af885a21ea0c1c5a70b961c4c339870718ba1c2432e8edd115a20a41b382611df2060c140810f117e055c81d8898854706dc0138221914a3acc414421f8b4e19fc70f41b7804e16242d3800b036e0fa44e8842d054506de01389ef0b12169c2cc85cb0e12193484a412b8b961c2438586cb0fb9009e005802707c6002c01383df036e169c09585cb0e2619cc38485d90562087c2838b88843f20ac15788a680c3030403041b78b4e04ac2e587130ce61c1c62e87090cba009c2ec800b043e0f7c1f182b104421ee46c081651156208c0db8b888443169c2e587070ca216f426a8221104641a445142218b4e172c38886c304410ac643a881d055f0594158421f8256009c2ec85a700160f8c1ef82af1c3e142410f42af8b4e172c384865d0ccd06de0db8c548443059418a8abe836f13ac753412b804e176400583df025606dc1f185a7044104ae2d3800b004e0f7c1f1883513960abc2ec85cb1c3e1c2432e881704020e7426a849f02550e7640b87c7108e1bb42758256855f002c01383df0b1217642d387811c3d04ae41f8ec7107103c64db8e471375009e078842d01e204ac2d38607004d03c609585a7004e172c384869b0cba0abc07885071afe22346e187c110550abe36886330256169c01385cb0e2619cc383865118ba1c2434d865d0bb213b41b381831a061cec157882f0da62242157c5a70b961c1c328870f0db21c2432e84d5073a098477c83cb021e0df415788828e77207426a906910f113b62ec84ed1a051b4636888ad01e210b4013812b0da222b407885a70c0f172c38986730e121974303881c8da318cc09585a7004e172c38986730e0e317438486dd0da2179c39d836703061d1c78582a120da00f417587b51f8614542b681e91a161e3c13f473b82561b442f385a70e4b172c38485d90fa91b4609585a7004e172c384869b0cba176468185090da2221c41286d38f82370a319c12b0b4e009c2e587090cba18cc333c72512d918ce2d385cb0e12176470f90990c66199c0b28eb11056059475885a70b961c4c3398e2f105e1c443618abf08621c1c328870f0db239041cec39d104d199e442882306fa0f2a319c81d1d6621d21e5c5a70b320f2a300c4890ee117b62c98207040a12bc15a82bd004113b62d385cb0e1216642858f5d10c2206c1be83cb8efe13b437d412b80160fa409542298a16206a095c00b019204ac114860b1d860ae43f54351832e3fba114c0270452009c2ec8d030b4e172c38986730e1219742cc884f2146181c4af42298a163d4c759881a8257002c06480270256087e4508eb3104904ae2d385cb0e1217642cc850909063c2c68182a11b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a62718055126a031c06480c3060e086434e812d01520d9c71083651b120bcc1808cdf0bea15b2054c12d0016015449a830704321a740648f3d01523182096c055060e24d410c869d0186032406380bb213605d4320859f05421ce4272818f06ce14c427e81b30ada0d9417581e9086204b43d3888506a20ea45a9869919ea3f62096c2610bce178409642618806172c38487130d3619cc1d4864b04fe098440e440385ae362c34d86ad0752100c4e4430780aa24d406180c9018e0c1c48886610432256449583ae926b015449a82190c160fca49ac05501760c1c2f2844b07e602b40658219076225622f2c00b0bc90c1e02a848b09ca07f427e9061126a346481382190c810ace41685dd062106de586816513f104260e0887f12a23cf44a1405589c601541f784e50212086c0cb8195036e253448841b7970e12b47f7405589c6042410d8055032a13944c08367130a06dc159898320750ace1598306836f0a3c0db4985895a41b24c0c9811c36112c3df81fd082a104c76d801d022a01b46724981930224424c1cd1f095a0c9a159c48b056526061f4853120c625f40378ce48b17002c7ce89510623204c4168845062222a227ec5311a7e13f42c582fc8213042402a497d992e40ac0de49438b3a1a3436a87d7001623a45008a091f1a281a3ebc00b12a23cf44a1898902ca1f5c821496d95f2248c2e68b109223002c4884953932e2c1c2e68b209223211440988b7105a173444e43519582244456685cd12e9015602a8350929b12b46d6405580ae0154035807302da093c4c948d390de143c46047ed9a4e0c9a3f2d01d0ac51c6e59c871a86a30fcc1a884e285670acc83081d5192d0d46127835104351f766a19025029a3192013ce1b0442009c29e82ae8477124429e823b1d460a5c1cd46f996d216ec22583191c622d52068cadf01a21fb2319c6330fc91b168108a748cbf16fc32f4307990e0c1c775807d0a721b12180c301095d18664fc89530c311a7606180c70896386c07e8d8908fa12bc18e8d7b20f902a605480bb110a0a847e288d30fba1be434e887f1e0e0e9a469c59d12ea2b3455a8ac1145e0b3c0878b2e880f2214409882d108a21fc447889d04c2326c08784068f4f274c5a989e8884f0d0c3ea87dd110a1e9c46984271b8a1be2315c307190e18aa3d5c5931fce0af425746638cc6211217ec94d05fa19f238dc9430f561c6a4afc423113919263248efc8a9f41242a7495da0fa0c0c7b2807b1b361052425c84b156124a64948b1c92b3369425780571b1124ae2c6858b095e41f47ac900c8cfb14c4495867c92a7262c1308924929321fc7b1888e8a5b14b43ad84ee8dff00bc806400196fa2e1400046639026198c45446cf93f2132c4a444838b363cec37f86cf10de38cc8418483164125462ee85d9132d253e760847c929b31bc66b85fc92932bfc4c58fcb12490dfe139837e8faf261c13089228e371f5c38d47ab82ba1eaa4a1c71b105a098440945e5908a20b43d088130bca227249dc5971ca6427a49bc119029a053c2ff49359946077c139801f21911eae3db82610f551f5e0ae87a08f371f5c3cd492b9a7617ea1e5c5991c3e172c3a2842d07961c22180c7151be904d62ca858f026a0a3c3598301204e01ec39447a58c0a360a31ec063012216c218fce2106ce16fc29d86050f4a34cc18f807f0eb605ac81d83068abf0d1c2af457b8b321c6470f863d0d4215ec2d1891c8297429c0a5429f97ee0a7a3d1cbad116519a600c82c72065151624c87a300410d9607e847c856714c41b38365056641842c5867d210a17ea159cc97194601e42308d1882eb12641598597003e05d2281c6690e010ace24c80210eb613f42a28502830f0acc3ad818691df385c47747bb89461eec7fe447f88fe0782482c9050ba1247655c83a3157a273c4b790b115890efe21683be921310b440e4905920a241e216842310e52416385845b0df1233683f8605089608841378d690abd102648788cd021e1022415c8250a1a20aa22dc5db0bba2082088c5310b7a116c08849038a62044246dc98b12ca144446d4901883e223a47dc5e711f5198e41687a10cc6223a47fc51110c923f60d9810b17e123ee70f851111ea0f5c3ca45b19fd6431a23cc34300163e747b38b1b15462b2458b8925163a11e4291842b0b622ee23f9caa30fe62c744fc84790bae11da47bcbad0a2223d47df880091eb144441948f394da148c53348f18b36424a477c49908d51b5e40287c4831f122c0c786d691db3fec7d9866d0a2a19746a2906291c3387c28688c28bef302c2fb48df8016211246dc7b7128e11dc4b247719a721f3c3b842cb91061eb41658fd48d630d34233447993f224941338b1c867b16442c6847909a60d24358833d08f91f4e21188db13d61f4c130892091b71fdc13382691e7d1fde66d88e28843266c49787f715ae108458448d38fe62b2457f898b209627e23eac8c10a1a22c23cfc7d50f3d1fbe26e855e8eff0afc3f7412d9c3e04b43e8877f12d5233e2488541192e140a465c41b126d22fe45f826904ce24da45fc8cb04ca2372089c2bd02251ed618987ad21861bc224bc4970f471e8c3da455380de01c42a947ada1821eb413488cf127521de2eb8f6885ff21dc288885e853f0bfc14f484f95ae146456c484b9096213c56448a5885a) (q (ReplayFast.packedGroup 6 0x1542df80d901e204440c8817d19a2334c7f2807500f214ec6a18d6508aa046415982030c1e333c07182171ec1044602a80f101b2061c272853b03522d8c6cf82311a860fda078c0d9030e01542df82031c7a0e240c482ef05d9036669584e305060fdc0c38055081a03640c384e50e1a14c402a828304e23e4c710877505b10366271818700aa3bdc2728dd10a76036414180f107ee1c3422783670a623bac6b1844481e30a0c1fb8055030e3bdc272828301b2367c2df8d430466044407881b9908a2274416887f20961e82088c44f02da253a078cd4304be113c08885bf06da11f40ab8543037203c474e41b98b2208ac1ec40f19e0a12bc1bd82a120461a6c35683a101e2272449c81b913a10ace3cf842715721eea138c2030c1e09c4667409b81363a62138c5bf1ec2038c08c8271048d0a0e0c380550712080c71e83b30952138a0c3c2b304320fcc02a84030566080c06280cb08a2182c10a828307ea015410185bf030e388401081a509c5114615980cb018a0154201853b0b7e080c22e852d096e390432c853708a209c424181a5039a322c035846103ee133623a856c896f0acc02a85bf080614ec24181a9075a3322241c055040616fc15980c5042a401a22ec0cb018a23bc481440388060fca0efc343120a22140ef445ba13631dc320440387ea015410182b3075a100c6e784e688070acc06280550c0a039c1d685bf04060854086433d802a00641cd40d38a6e39040698ea2856733e41fa82b300aa100c6cf83f300aa0eac63086590a6e08c419e44219f261ddc7fe875e8567100c15984e287fb0ff484f811500f60c0a205c33108c207dc03b833e88070bf41f9433180da3d2a17ec92707650bbe2668fe485db40042fe42d98ebe1d3c7fe42bb8dce102c25b42b38b2212bc1d583f2842317dc58d41df917a211446085d920850616868884482e3030c0638020826b270c50382ed13d1026e203868c80b721f4287885e80ab01542de805b08aa17fc394814d1b79016e04d805b00aa0f8c09a8f9300163c840b88e4109aa10c41ef8619016621fc7ce8588826b016c02a85bd0cfa1ebc09a81df16f1026e02a8ef700aa016c0b88fb701360fda0b8c911026b016c02a85bd0cfa1ebc29881df0da1026e02d80550c7e016c02a83db0136390432c84d508ba09cc0ef8b7900161b3c7ce82b28213251c7698986813701541c485bd0662016c49b83db049e05c417e81850016042404d8171026a2fec087889c8137251c4c888d702ca026a0c2c5310da505d62d382011c21016e27382d902ea139402a821100b624bc4cd8a0905762d9c3ee83e30841016e02a84e505b212242de800b0a7a0614831805b09a50b6616c84e685772c4c15d810b021e2a8458442d982ea015427282d90016230216cc4890b7a14f40c28d9505de134a0bac4e70806211420182d909ca01540f8848308b605d4108c4891b3a2b441088f1488b701546a183db0fba097c4428f3d08b5120e0f8840305b2120c0f881f9153640e44a884fc890740e402a8d4307b6097c605845b92a231e4203c59d10fd0b66272848900aa16f429e818520c6365416c84d28807139402a85bd0016124429e818509a6139c8318d9505b30bbc02dc05b03be1c0c139405b85b214f402d84910b7a180c1e98ebf1ff2065c3d542ef85b214f4177429d8a1e14344df4261961a249457f810f057627e20e0c42f08462a5202ac48300aa16ec13082fd16f21354005829d10fe070400588b11f3a25442c480b2853b39042dd82fd16f2002c26a843108961864059887f0556101a130c48300aa0a7422d84031e7a098222dc5bb001614f40c2800b09220a6a229c45b1ff90a7624180550b76114c00589511e7a0a7470d844b0f061be45aa872904be05345d78417063a12141a1884510fe23042169042890b16443df84ae853b114c00588c1001621fc2ce88851e7a25444228813053a20b2241c48300aa1964720815504e601bc03e848508c20fd40648d5d1b5912161f4848300aa390432c815504e601bc025448389ea121402a85bb0906198c0648dad09ce161670b84890efe11aa241c4f50906121479e858511620ace2cd82b28b0b3cf433181f912a2087c42288c103e23c8427ec36f0e8e2cfa27ac3e9090a120c02a85bb0f9607e412788c11e7a25444af884503e21c6a242c00b090701542dd840305fa2de2201c0550a7a16ec20184e688a71b9c229853d1f0209cc0ef90888807365464484f486230c4446b890b123e043c7ad867a862312144b28aa91386173454a41098212261a15dc1650cb504d60b286d6821325b44f84055821201542ca8483026a100c18882f720620aec1a1858a8907100c09a800b1536254408488b109060172201c0550d660c464888135821201542c284de82130154084820f040e08142c9858f0b2a12bc15e82b5201a3f9c64584e500ae01cc7108419070d042602a820f026a015410385930b2a0c4408484af1222427c1a8c28f1db504261a8800b02110d460058593095e1d7c3bf43118b0a139209ac135041e015209ac0550d6624442c981350c810c1e84d877f0c8102a617f85cb0e121a6c6e18887128a218202ac05501510bce44782cf10b50986005895110fe16741884175838221fc2ce87d6815302a41f7412d801624b44a98a0680ab015405480c907e9) (ReplayFast.packedGroup 6 0x8142c9858f0b2a002c32082a10e7203a426a829b0a2a172c16587090dda1a6c36f809b00b60a1c44840e9854203a4150800b05961bb439385150862418c069897d00f2041e08a841481d324cc2e587090e0e197434d86510dbe03a4080c3a9050e25ec4ee87c1122d03a641a8acf12ee41a448940d7860e002a066cc890e8501160058045006e033410285930ff6163c644874309c503362738045806e002c18383f2807307e40c288d3167a041a01bc0370072030c022403980720fca063c5cb0a661c2436588870ac22182054c24f043500e601b80c5008900de0068037008a05ec0548039018e317c0668fd504ea0b044258101188503360068fd504ea267c60584d5030e07e40c288d3167a31e446f4039801a03a4066803901ae42ac1a18275049e3f543f98c4317d21f84156863281af003426a812c815305ec02280bb006e12c4006893307e6031c0058c5f09d2061c0be80a9114a1b1c36d876d0b961bb439387090e2610c419c865d0ce607b413f817703e22424327901a81530fcc005800d0176031c0c389330152035a0bec6df0f4624cc0be41878c821ce47ac83af031e40342608541031905f62cc85cb0e121a6c34685dd0b020e8c4bb412d84ea093c0fc812c82f704440224145885e3c72096c1851faa30ea088c0c91a5503460e08fb5203e04442cd87010ca2034448a8383123d03461008269064203441134111a03e1e444928aff088215cc134810f0809041e63c884481af24cc04d40d3a0c636540de807d0f0d026e70f84f110cd0116343821a806f026c00685c7006e034c02282c901ae00347ea8275042a212c62140d7801a24cc13a85c7059241d405d87c710da08546218b9d020e387c53e86c70db60c5c06b881a820f179c05440d994fa1b7c390817b0e89011600685c7006e026c06980d9205601140098039090a257206cc00d0b8e026c24583af0c81034e065846b093214b204dc4e3006e026c00682750b8e034c0058f3b18163f5406c902b008a004c76d909f06f61214150800b01c32664703887e81b307e42a581850a2e3102069c00d0436171c033848b0b2e139481587fb13ca104413a824f020e1ed45bd409b801a171c6d6846b07161c5484f83fd127613ec24586d309bd00de0698037001a171c07084df07e6031c06c84990135038601b80c9019602ec00685c70bca12641d6859681a700dc00685c701a6032c6c484bb095d00de271800d0b8e034c01b901d20a20afc0108f490e72244201bc4e3001a171c01b800d0b8e407482882bf00420eac6fd40d9801611e443f8369062204b2069c0271221026e2cb839b17061d6c3fd4037804e40ac0e1402789160c02006c055006e0034013809b06ba390425f83c11e09026e01b8055004e00346e880e106ba09241ef853b0406197c2df87db09e63804722810d03120e4483087650136034c1b5843481a7015401b8249001a009c1ef835d1ba21f6c279853b0406197c72280e10b7e04346548e01031241841c883e3013602ec1bd8edd15723e4c0698b2710fd034e55c8f930af5026e1c8902b06d633a4222402781b200dc02a85bf004e026c006803701b2390402a853b0406092432f85bf0816003406c803709aa009c2b180550d7616fc1f4839b005a0602013c00d01b214dc01b84d500aa16fc1018ca906c2032406180d308ae009c5b28447036a01ac808866906e1034e006803701b2135402a82030b7e09240698ca901920d8432f853b1c82102c18f8edd1f2602ec088884b110a08443f58f911591044676e8f93079608e47fe40d389221d0c26480d281e303f477540d989c6015400680d90a76334402a85bf040600dc12480fb0485036e775831881b3015401b8ca901920fbc01b805519520324006853b01b606a406c869d2055036e02a80370492080c65485bf01ea090a006c4e700aa139401b800d06ba008c244835d034a080c24983df0b7e32a41b08171098a12bc3868e0d1a99003602a85bf006e1394088800d0137026c01383ee8137032437185851b5900360888023001a0864088400d8222139402a8203028a026c00b800d067a373c0cc409b89ce139402a8203006e092477785bf047e036c0a2823b022209bc32f8c771a9e3a942a383ef0bf21454105847d069e0d8c3b68f2b1f2603c404d88c081e316640784145a15e015401b81110fca16fc32284e681e303c41e5411180aa080c01b824909ca0d8465480c90186139c2df8dcf09120c0425782bb1a9a009c0e28e0d16861802078ce15046d036665480c90b7e03640a285fd1fca2e0c66440d98492080c687810d17064002055c1891b1201d40d440459b12308201bc055030e036401b80451f6e080c25f8e3d07ed01160c38055081a01540c380d9006e03c40558c6d210e01140dc818701b20154078804502fa02ae2df820309122324055867f032e12ba078c111006e03640c383f7098a1c3201bc0f1030e015406c85bf03be3edc7208537039a16442448181006e00ec30683f683bf139c02a80f101b2061c244820304260f1477741b9957222b422981b881e3011406c818701e23edc1fb41cd9e0a0f4c75d40f1830e036402280f107ee05f677b870d1a8614f412f88ad03bd011602a818701b2080c71e84950926044406581cd00d60112088c18707120bf2078c0d90912249c25740d9830e))) (q (q (ReplayFast.packedGroup 6 0x4060ed856c81b3172408080d918c21904257848d0146003409e83f710920d9c24f863d001e355a06cc1250142028c08086410b9212bc08480d91a021c2434d85a1091a00344cc83f71db6356c1e5814b0d6e3d74153812d017634c4431412d8c8200346cf8e7d216e40a402541018142028c08081450b4204b40928d010e121a6c0bb82b50b920034101814082ef17240068999054232641a881750722427a0bac3cb02973d7472388630a16226206cc5c9001a036479584f0828b02840518101025a17240068203027a171438a810902830fdc15e83670c7a12a41918e3b0c5504262e4800d13321b7c084413d8b920fca083c6df1e82387a080c1070916172427282a1014602841018d010e121a6c08080a903aa049471d8f0506f604f448383a0827b028478280a30b920fdc1e0847d194e15b428a86ed106a099440e41258b92028c1f9410189ca122c08041078916028405182030b92003408383f31c76407c1df8ffc820f172405085e709160a84051800d0ba21c2434d83f31e0a0dec1d0888082033d643fd80d72016031671d83f28157123c246824919520d8406181710156052a054c31d0aca3652051c0a31716028c82880cb018a190430585c9095e36243a78e1708421392051c0a10406041c09680a90146028415b82a10c16080c08084f1065a3b6c6c384310e4e04942548e3a824b13c4680870f0d0a049413288e4820302a405180a103460a843058203018e04042548e3c82031adc680870718ba1c3c3428101154e355421881570f7a3d4c23e834f05d104b62e484e481470284101848b1c7a02a430580a2824b10bc09e40a39a021c3c34285c909ca0a840808125025a099437685150145040641b883f020220c209ec9c1137204044d0412d9a021c1c62e870f0d0a1c2432e82a1024a099455386ed0862145472f825b20c5049640f882702022062051cd95014615b40ed8786820f170c244849a815302840d180a90c16172400689991e82041c7fe41099e823ff2083c42f10e1040616782e6814715942318d948143172401c803700161904150860b001a02840518d0110061c1c62e87090d36002c2458e4702021bb428a8acb100d0406723800b114a0e841bd8da10fed028e2e48039006e182c005864105420284006800b0916028c680870718ba1c2434d865d1c8e0404376851509fe2b2c0d9906710410406723800b114a09a413383a1127a0dec6d040a39a021c2432e800b11061bb428a84ff0366419c40e40a18b92003440a85c9007200dc305800b0c820a8405184970f56122c27485a70b961c2438787070d361b64328800d0c1622041da842d07420ea41bd85830b0e028405f85970b8213942ab8101044a068445c41018de20c4c0d08f8b09720ccc0e982cd0a5618b2051c00b0916172400689330596172c384865d0d361ab405186ed0e4e145427f8acb1b2a06cc175810104ae419c2c387d107421022080cfd112d6415440f40a38b920034440842d020100e684d800a806f00dc01c80a281d31ec476e851110362004833906f03662de443440d59a021c1c2d085d70212387c3d88edd104a202c13480e881a720bc2ee80d28147003408380d51a021f1c38487270cba10c409286c7065a028c4844125801a1f1c680870707be0cb4472841b02820f5c3c641098d460ac42ae841b0e45041e06a84f1076a1f1c2d085d71a021bb439387090e260ce432e8673020e23ec47a851111ee03ac40d880103d607bc0ba89950ded041e3d8800b104a202c074cd010e0e1944384865d0dda1c9c19c85570b4213a4837820120ce08940ce864e81ab035454e83db0dbd035641785dd0f46034e70f80d18b4e2052063c229105100e60638037001a00e400587c70dda1c9c28a843120c61904815897d01a6326403c8391020d031e01b83b5001a031c075882f102a002c27485a70402172c38487070cba19443e3817504ae096411280d50c4e33b40dd40c7801602a64938640808b04544c94039806e0f7c00583070c820ec40544037808a00e40688037018e302c0068fd52156267c1a18fb51772145437e843104ea302c1a190ab001a267c2f4866503fe0b044258c49041a2f544168259024a047c5d28b5b1845034601c80c7008a00dc0ff800d01d22a6c1f480d081d300347ea90ab1f6a267c06883e901d2166c492898b13f209840db837881d317a437e81090cca10c47f0835704b103467ea82752156267c1278b4111b6034440989010f41035e80990a08073011406b80c7006e081c10285930b1e1654096800d1faa302c01c840709aa3ed44cf871917721a84074886f129223ca074c593095e081c102858f0b2a03a201ccfd504ea267c01c412d9e7612bc074c02f101d035e01b85930efe12ba063c00d008a231204dcd010e121a6c2f382ff018e14cc2c18861074e0ab44434045801a00dc2c9809b01d216540ff858f008a04b406b800b04ea081c1028d0109e21c243838713114a1b1c36d855d0eda1b2c32886730f7232747df8171035e0e74253839f1781035e36f893301ad04b6005812d09c503a604d8045001a00dc2c9858f0b2a002c1f480b309c604b449980e90bae172c70f87070dc2051420d83fa825b1ec4066813c81d31e8c54e85cb1c3e1c242bf85dd0d962634719896681af219c70f409b806e035c0068933040e) (ReplayFast.packedGroup 6 0x238c47388c70a1a08d2074c14101d105ee0a0849d0b92137a0a0c17b0aae172402a800b006e05fc5bc81b303ba061c0c781b30016124425885c900aa050406885cb0e12197440a8c55105d050600584e91a021c1c388871318ba1b0c33981411f7e02841338e711d4e072c1408339027214a404386e90e7a1cfc312418f8b9201544238d010e121c4432e86c30282419c40b418796f23f6c248852f1a720d9c0ea856d037a329c0fb80110036081423e82950f023ec20bfc49d0b92138a0bdc00b006e0bec24e85c91fb6138a0a2d01f11aa2364468850d0b42098a0a0c8090ffa201c095c437157d04962ef85e711c103be28a80ee821b0e2c17d817f213e0a8400d847f094103a6278850d102103565658d930a2a3f72050cd010e12197413b8c4b20cd026e0b28694806f127428d809b006e0644268800b0b92003405080d5121a340c36f84231de62a5c5558df30e75035601b81911a0213c438486cb094e0864150817b1b5a0cb2050c5c9001a2eb468087090cba03a204dc0370322144421784a2806f172402d80a101aa26fc01b8a9902ca00345528d5512c100de02d80a101aa26fc2e4800d154a00dc68087130ce6026c2ae81a30fbe05747fd82b08137016c05080d50b92003455284f11dba035402d80a10b9200345528037137e13c40868a7b07b6026a086c0d500b602842e4800d154a00dc68087090d3604345438dc30e6602ec65487de821b00dc06a805b014217240068aa50b420f8c09287df0b9e2a4206ac42f00b602842e4800d021a03542788ae90b4a04ac70f410d806e172400680d50142016c41e87a301371684050805b110e2094379810d034632a405d809a81ab03540a0805b0142061a0a0c0a100b615740a080d5831e028402d80d5028a061e0a083db1e1d0516050805b0aba05062e4800d09e222ca01bc5c900b602843ab803681ab0354050805b028a05040d183db09961724006805b030e22ca0a2c1450b92003406a80a100b622844598165030f355441241458b920034050805b02820f8c09282ff116622546df8798824b080c71d8491024905062e48759006d04ae2eb87b2823741bc49f40d580b620f4050c5c9001a0354438812b023602840d180d509e220cc40d8d5502ba061a095c5c9001a035402d87a30a1a1424095411b823629e42e4800d028a13c40a041458b92003402d87a31a021c4c339811b01aa23d440d8ef511fd046e06a81450236063e02d8edc828b03540a2811b8b9200340bd8a850dbe259c2ee8db902362a341f187e282f705ec278414589d203542e4800d00b61e8c286812b91ea340438986730e0e317402d85c910361d343a582651aaa2a9c68386ed02c205640f583390c4a1ba429481238962138a06ac42f0a2204ac15486831d3d02860c7814501aa06942d385cb0e121c4c32e86730b9201540ce82670502048c05041a58b92015448686e10d8e34041f48713117e411c3d440d58b9200340c780d5033b1df42e4803681ab13c468087090cba016c06a4145831e23740a289c51a02067438386db11960c520cec8f509e1063e21785110b9213c402a80d2831b06cc7eb412b8b3204ac2bc857719e106263ec8dac830f10bc3ca417d859e22d20bdc42d073905de1da85b282eb0fb400641718a1e389a0b5c5ab197d04ee09d8ce682d316ac690414b85463b2a0a2c5c900190506455887104a6220206ac0e901a904365018798814710ac15380a281b3036443840e381c6043209ec50f106504b628a905c820f426c3208615020d029605288408147166405187090b9615dc7ab40a38d36028a092c5c51bc60ee2084c07d1995041e15f82b709d903c61e0847c81bf333409640d98a1e230a062cc35186e06bc61d40ab82d205ac29a40a985f62b2c0d585530682395a051c6970d19028640088710dee206a02dc5c9001a028410180a90b86122402d8249195212bc6e78715014605c485380f52195028e0d28b431dde250406f8d8c80b7172405484d518c202842e480a909aa1744384869b0146016c15084890406373c1bd80ab018a241a055c551074235fa02dc2a1014202a426a85c9001a12242e180a30406373c1bd85d10e121a6c1f98e3b120e016c1d082bd0ee206943bc83c5211a097c631888080b71744384869b203e241c7fe83a100b502a62e4800d0142036405584af0542139465480bb01860d840518203020e02a40848d010e1218e434d80f1069638ec78283e304be2ae41bd86ed07522474291887a81e3172415084e50176049421880f107dd04b66af90291ab9049668087090d3632f41858d010e1e1b642d08e8f1b8e25c44b4894b1d2225ba084c5c9001a028406c8ca9015612bc15080bb014604b415080bb15d60492054c0a101b232a41b080c30b92003405584af09ca041c05481d5021204f40a0835d0696380412f825120c505062e480a307dd04f612485c9001a0d94218902d01ea0c2c11e85151c02418a084c0a101b2172400680ab09ca12bc65483610186041c05481d5054202ec0518109025b3c141bd83a5110104962e587090d3632f444041098b92003457580bb049203d41f7836508623974816823d05a638046d88d2f077e0bac6c5869b0d5a1c7455b8f271585041e15080a10146080c2e4800d1eb20ebc117859f125626640838d010c2605d2083c999020d)) (q (ReplayFast.packedGroup 6 0x30e06188b6806b136c08280348187027c53a89b3218a256a055c5a90b5e2bc2048cecb1e6a123425740359aa200d2031c07500ee155201ac03508f615b201ac4d5001a00cc2d880a102d900ce061836700c615b40198091006a0c8c17d84ad09aa0ae484d80ab09b61454702815700b622dc06b8845113a20b4825887e81af1fe42d4823a812300cc061848b095e347c42440638066030c245836703aa329a019c0330916030c06b8cef012212bc15e806281af00cc0618367091607540fb80c306ce0c8c17d8eeb1092035c0f68fb081af030c15a848b06ce426c06b4033818600cc1f18eaa8067030c1b3803319d20c8c17d848b095e38147758fb11ab900ce06183671c0a3bac245909b095a3284424906d0066018c17c8fb101af094c07840c38186065c061848b005e12ba061c0d70092011c63f83e9031e12b4137848b1cc6135412e81f305c63f8c04a82710186000411b847c84e30254036811501fe0002137c4db10b6035c63f8e05008e025424581ef0a2a21747d7830a84db1bcc40c426380b6216a06bc2630022035a131c56720c6098c2458ded095e0a3c16183e9124d098e2b38d9484c3112423e40f188fa03c41e4425d84ba097e0cb83e30091097624584af07c6249a12dc2650b421bb400585cb1aaa1c9c38481570862016c34d84d51dd61adc12d886b0a4621a212dc50b02ba1e741f484f310f63d8c4454259905a2314132884484af122c2ca858f040e203a129c20718ee1eaa128c4910709074e21d8972826f16ac21d837d0bae1674764855b024a1c6443b86fd026e0224354832f03a6338c1de423798a208da120c1a1000d079e0068b2a83a3099c79b4127889615c40f385fe82430d7401c875e811b10e422f4007811a001c60781211786049c6748b90824334f4046c08d03a22f0c04a8121181d074604a8127181d073e07f8d2a80d30f341e18068811b02345c8412180da04846cd8c04838f16d47748d3b0bf9062e17d8269031614540e38501086206cc3758d0520cd062e2d682690be21cac32e906711fa1bda096c437083a04b443b40cb8b6a17ec2fe81551bba138424881cf03a2032c5b2818b194508fe25682c084771edc3fc8fb30f8908e621d8eb71ae108de207826c846b0eac16342258b5a08947e786ea8467417c5bf423184ca2062117c04706c2012a115c21300b5085e1258216845309a46634217849a3492108ccb9107907fe2e58d0103fd083653a89b304ca256a0ffc5a314d107ee3df8ff883df07bc2578ccd1abe15b20f7cd27190215b20f6c4db0019027e5338a750a4629b2014c00d0baa086c2c98595001a073401481ed195e3a8c774809f1be20d2484083c7215900a60068e750436135c2da817507c21acc73e802883db151c29e800d1cea33a410d8205040e165426c8e5903da427c0f786ff064d07be674821b0606004c023806d03cb02d44c941cd96d60732014c9370052079402e41ed8b6a24dc0f5cce9132507964938e4f0001060e4938182821b092c6cf40ed8b42387a012c37d0b52109421d8d71021a33fc395872d0e621a6c35386c31cde0eec237802501da0b4433c40ef86ce03bc2b641df80de01b41394149898637ba0a3c147029239e20ecc87d03e220d20dacdd703b207ea057cb65015e06d20ddc1bb106d074627c8c89039d07366578b611dd107162da87288387377c5b5856c837f190c2b38dd7195d06f6007876a837707c444641ad835a079465741b982be05744d441b79b9237bc2fd40cb869a188205cc0b9151100860db85c504060e2471e80cb199200820dbc203043606540cb80211ccd06d61a4847c82032ec41718def020102162a78ee88003000458082e5010a300c0428b811769038e8008fe5195d00862c8848d0b8a0f4407180208357175c7d48f310ab2327a0d2c2a71ea104f609e8842833b190c0ed8466832337fc0e881a8831f122c8158ed9095e0074117418789162b2a0bfc43b08da370450240e78a3a1bba013c48b02fe16e480380e71c020b140138641037e3d620bfc5b900360b146cc417b892231b43fa403d84ca10dc01e810f0d69034610180d11a1d033e7038583019d0586214842d10e9039e8038cd319a2090403c80e6814f2d8c0b09001014e401a0b0c241047e0a243174145809639f481440e98b36143407441418a1a1622092c5d70e09043622c8d7081d316bc28e843b10ed01666c98acb037e36c426e814f00b103563628b24819b03347ed40d399d21fb2068ccd30485028603c807b0aa9015603e81e71d1100f60878aac806f172402a803d0142034401b40a18b92015401e81410b36407c05080d30b4e172c38487130cba19cc06a850d031e1a3206ac99d0c6a3be2069c03d0b92015480f80a10282002c274859b12621d8c46c89210a1a07c408784230bd21a4c37a828504fe36d470f84a30cca074c0b08137065e15f40c9825c814305042e4805511d6169c0c340378b9201540a085cb0e1219743658037001605ec24881bf036600f4092810d1fa610b4069403d807a002c0bd84910282127406a80a110561f2427840d5807a340438986730e120504074817f028a33143b7403d801605ec24885c900aa00dc24e8acb01aa14541c583910dda21e416582ab0079063e3e98cc4830f282c4f5850d04c505162e48055028209940a2417f8b36) (ReplayFast.packedGroup 6 0x31741a2834901d60c6c6598d9116922d1c135804105160bc4344868b0c52189402f8cdd07790166012830906aa11a421d855706de2d2a01ac43b0b561bba019c5570bd613a428c8877006637dc3038b4c80672d3c1ba8b4a804b00cc05b8429087616ac2eb80250b36143405586fd10ee1afc13285191e5a00d450383eb0f8500d62148033004a14342cd816b087616ac37e826510ee14642eb80ab0d7e3cb43b3813713a1009601980250852214c1ac803502d209944fa4033815a01cc214843b0b560ed402c803309220294054859b0a1a025443b40a9815a01640198073014a12441da80250852214c1ac8239012b14542a6817b1af100ce019802501521cac5bf89f30b36143404a89e2815300cc01284290bae1ab40558d0915f501660568073004a155c2f583b508d20bec02c80a90b22364c26e8c851cad016617d8491014a16dc02c8595071610d41bb90bf0fdd02b60398033004a02dc21485eb076a11a445b8491015a0bec80c80590a2a16342ca838b086a0d3c11c40ad816e10a421d85ab0bd602bc35f872b196624a42cd850d012a02b452540af816e10a42eb86ad0156342457f4033804a10a4074803310a5009603980af04ca02dc2ab8429087600941ac8033006a08e423686bf0d5a342428a80c713d2061c50340c78a2a031c26b89fc818f061c26b89e2804b02bc13280b70bd611a4012872b1eea01d426b89ac804b1ab46848073015e099405b8429087616ac01287931e5a057c0e986bd18ba17bc28a89a7030e26ba012c26504d212742f5846900ea135c1f589ad1346147401240af885210ec2f987310d862afc0b48359106101ce057842900e626fc4d0829d0b360d6409240af818e135c05740c7816e10a42ab846905aa05a413289c2816f10a421d81aa815f16ac0578a190a3a382c4d040af88520d64019816904ca2702056c35908d902ae2cd871e80bf017c0b1812e80670d642d5843b0065029e1488234814b14fc07240a1803e0a7a04fc5ad11d902562ed8382812300ec33b408f9ff632d468a40898bda086a041c4db00b901fe0fc8c3a80ef19740c6407594aa29d44ad89b300e7059411940658ade3cda031c2fb119d015e67c8d2b0219009e59582651411005e0068027025215245b48e1b00ae01fc04a8e1b004e2da4094854900ae112c373903b06c6005c18c4057828e11341f68e7c804f386c2258057207601cc031800d0b6a39e482480270ad20db419f814d00c9009e00683e700ae112c81d8e7900e6021403a83e109c20fb42da87290baa080c0134075829a0c941b9407388960cec1a0835a80cb112c0fe80da80af015c359844b00ca02b430285bf00e6366c23d8d571cbe08540534073a0fe088422586051c36157c1054065801a015c2df812707da0f8403284f70d66165c1cc85d5200e334410d406580ae233470d83e107da0f9c11085bf002a1e9435982af011e21242ea8d33037a401c00880e280c7112c03140578896015c20b84130286163439440578896015c031cee90019015e225834700ae018c03681c50019018e70d844b010604cc0818bae80af112c824800c806b146411c403382fe179c073402183e242ca00bc14b016d005626d800d002a035c01a8033002e09846ad825f0121005e0108057002e136c26a82f3116d015e26d80d7002e302c01984d5116e02ac7b380571e7621bc462806315a606945764063890e02ac7b38523096a21fc36a859d0d19015e26d80d7002e302c0198f6709aa22dc5368a1f145e027c243850b0b3a140c25a4021802e136c42d8033002e136c26a88b70156008416786c515da148c1f489db0fce42d44bc4021802e136c4628033002e136c45e84d5002e136c45b80ab090e148c25a86d90e5e1b5436e80150042035c0198f3b0c91008600a801709b616441c580d7004212bc0198f3b0542302c1bd80e08043035c10c8ee5002a005c26d8021095a0e5c0328595006a0e442c680af00c6015c3df4063882e11d400040218ee61efa00bc0d709aa018c01085d90066005400582af002e1c9474f8f16802f005406b803300160abc00b406581ae00d40198f651d9611f2031c05b002a08644a64021802a00841c5805b095a2222010c01501ae00cc01082af0015008606b80330e8a26647fe80178066035c7a080a504b6031a00ac015006a005c693847c802f005c010856518fe07bc015859306c21a4410d4021802a00d423e40178066136c26a8d23001a051200ac4db001a00cc00a819d09aa11d42b680a10d61005606b801709aa0f8400a802101e222dc0e0803301ae0f8479d83db089e10c4462887f0b52167443b40218066135422785b107c6012a00bc033002e113c80884d500c6133200bc07700e607b4233401589b6008403b807302da008403a8073002a005c01983e1089e13540d4806500b604841078213214e091401c40658f0a1e2c29187888043035c06f818f03b6022403284d50386075c010819080cb037c06b808901e2136c0ed818f09aa22dc0198305006a155c23483c70a2a001c2598c4f183a313419480650269022626d800d03e50196029808900ca2e841878aaf0ef614940ac835e83e7067406f41dba16e037a0c7c56b01bd05b6006846681e3016c01985c903b6002c32184ab001a333c23340df8a2a133206bc1ed19d2212401984d501bd)))) (q (q (ReplayFast.packedGroup 6 0x19bc3858d0110b5002600c80050026092c000800d09aa2164004805b136629d41068a6d03e2141c28c82f4801300642448001001100660028001002609243c9824b001a138c00c81b90186016c00080130496138c25580098e92333a002c0130426004c1258001001a0024426801d000a138a00ec0090002004c12585c3019a0072004c0010026092c004801d84c6139a004c00904063e7c2e2874305b60152004c0130492092c2718019020e0fda002c01900b601d2000c013049200240028ce9009a01640248e5b1a5601b400780008033138c00a84e480270034026801319f2008c7f880fb0479004e0e78d9e801300244938013124e006401d81990cce0fac053820909c500660048927095a004e07a8ca88013249c00485c30b72171427184e50f1e00540d183ee8013343c0068ff100990016004828d1cca080c0068927009a00147f880f88013002414c80130406006400f8e67003a0a5c5638d4f0202015a004c00d00120424101805580d20b72004c00905ba01ec02a824b049239941f9805f016218bc306405f80120b8473282030992091a004ce6504060f3c1e1824700be0b7c03e800880bf080c1e78fff099e423202ec1790912066202cc09900990156101800d00aa0b8416f807d00f609e432340559cca080c0068c8d097a13244a08eef02a20f5402a827880af16e426384e480a7422445b40519a26186c745404f83e220e2020cb3b00810136672822e808710f4293830a806710a40ad843f08dd00c60188e9d001a1cfc32e8741009e01446d5876080631d043ae804f00a200343b0803307da00c43aa40338e6a05743ae804f009a00cc3aa83e707c21d443a9842d017e0df41d1863b025d00ce0068761009e0144018cd730c6e33d46d5873e805f20143f8402d987a311413e8c1c80533ed40bb8af0801b003401681750052092c6924029805a05d4041802d02ea34ac0168175006600bc014821b012a1382017c02d02ea33e2016c00d0b6a015c12680ff008600cc01680290436014c27082051aba00bc037806d04ae0dfa016c00d00ae09342da80ff008633a4018815707ca0fac6728d27005a0244035806f00da01c40e3872908c2052402c805d0d76000608a80008087025c02f4041967231e2018c00d00ae0934021805d008212b401880071cea357c60681af182900c6006804300ba010425684d7035a00c40864041801a015c126804300ba135c01983e50b6a07e40398c15028e03f40b98b190d9a02b40298041032e016600683e5038e052401985b509ae12ac0fd80a106fd014e006824d0066086c0148593095e1382021c00d00ae016402981050085014e30e8cfb1dd1010e02c8053001a015c1f285b507d600cc04484e100860b04042809d0526134c2a382f7008201b46ae4089849a12b46668cbb01fe35741ac8353043601ac089886480b3003402b824d07ca00cc2da80a909c206dc0828c1b183a03fc02c82e500be307c057836f1a4e38a404440af80a6003402b824d006632bc77481df036a32145b98cba8153003402b824d09ae014c2da83eb02c200cc0828b3518362ccc054850d0556343443a40a983f2084460a4053801a015c12685b507d600cc42c80a900a6135c02180af020a306c05b82ab13ee07e465c8c14816f07640fa40af806602bc019884280a7015c054800d049a00cc42c83e50b6a13840db81f9015a014c4ec876913fe0b3c60e80ff040609340868bd1032a065c25580d1023e308408e8c0880a7014c05b8165182a05f40dd40b7961e0b3c57140af82ca229a029cc3d183a059402940ad849a03dc07e80d1021902a6019800d00ae093404e80a909ae204412088b48153003402b803310b20f941f581610152223443e837d115e3c2445d40a98066003427083e50a7a032a039cf7f10b1015e02b8d2500e5021677f8131005101ce02b808500e502760e6800c810b33e4695802880e701cc04280958b26249c67c84ae810b02541f8809d006600342da84ad032a065c2558597071a0e3c62b8c8b08b63cbc042409580ae025404ecd2b0435025600685b50956165c34f83c1215239e202bc0570019020e67c8d2b1b3d01ce01984e080a707c44534033801a175401940418b6a0e1a019c00d0b6a020c26c84db00820d3c73a8ce900b2017c0198cf9005a33941f583e501fe01b4029864d0e52060408b8000806700342da84d900b2017c6748e7500820d3c26d8083037e381403983eb07ca05d407f864d04361654103856d0a72025404e803305821054222409d99d20d3c00040959d0237c473c407380820d3c00684d919d239d404189271a560124025821b002601b403880b505be000202fc203048603ec02b4059801a038c0d680230022367c07f804880a7003426d86668087080c5ae8de50219010600680350aca32bc0208ee902aa027407f8d2719d2079410d40419cfa00d60e7861e80670b046ae804306620bdc16340258876175c0128171004a0c242878355006a148428f8469076a16ac21d84290066155c2f5805908be37dc1fc805f02be058c0ad8041039211945a2814f02a609a4598813b165901061a2834916922d1c029804105161a0202fc3b50bd611a402c845f07f2009418485571bee15cc2878355006a148428f85ab087610a40198471166e1afc36086bd1f9a05bc31c86750d4e) (q (ReplayFast.packedGroup 6 0x2b5a011c003118222f428c88c4803b0e2c004401998d60022003c413001100160f886711989000e000800500b600e400184ad032e06540888fee800700642e484e5000a016c0cb8c7f000a008c01c805b032e0654021801d006e019c001801903f200cc029800d003e3dbc0238cf904f600b402083e31266172c384869b006a0b9444182870f59000e002801903f200dc019805300b606540cb8039004600342e4801f06de020439c84ad09ca001c258801d1ede011c67c827b005a01041f7803501f60ed419582e500062faa00ec6a509861e6a00cc03300a6008c002800d093a007c2ab84d5002a1ce47a78007003a00dc00c401d8bae007201bc033000a016c0ca8197004600e400687cf00a2172c38487070e221a6c3568c5d0d86013c00a8059006e21d402a812b0011013e00280230072016c0cb87cf006600340ca80510b961c2434d804f0b961c4c339888303b209fa027c5c90046016c27280630012017c7234033800a016c01c8023001a172402788350b961c2434d86ad00ae01640cb87cf032a139402e80630066017e15080d280b3001401c802300b6065c3e781950b92135400a878f0126002469880bb1b6e15141758d6707ee0fbc08580dd072a40bc05c4057801a013c00f8005106a014c011805909aa005436d8739108e1ff400380571ef5016600f813d014620ca02bcd010e221b0c38386510e1e1b64384869b054e0e842c18587107e20ec0d08f8b08861a3a02ac05b0f7e3682029c22b000901467a7805d12650066002800d003e014406c84d5002a006438886c3108e21c430888aa80a3003400f8037014621c201bc00d1101001601b8004809f16842d388ea800b0014405404396d6010a01fc0011a49009628a851d00a5004e1a9801e80170aac00f4009801222740278873003e002c02a80eb001a227c216803f00ae004c1f289d700a2278c26c893d07da279c01289de802716b421682ab04ce1b94717866d0cde1b2c34d86551d160ea41d080bd0182160c2c38381094a089c6f081930025015e0008806807f0154000803f11c605941f68918807f007c00582ab00aa013c006889f007e0f94019869918ba34444eb800d113e0fb42f989de807f10b400f800d113e175c0b2814107ca007c1f68adb15ee014426c8af480170154027800b13c2018401f816507da2bca01fc00d113e2784000891b04ce16746e58e2f0cda19bc335865d0caa3174753897f20ce331c01f8afa80ab013c000800b001a227c02a87971072007c027800100ae1f44487815d05560c3202bc15d009e003444f8267050219bc31880f3017e21ca02ac91b13c21fa455d826702ba02fc7768280809f085c1f5804d99f234ac0c1400b9072003444f80010016099c66d400b801a227c004800b113a226c4b184d7112d002e00484db1139002600080370012001448d40098016155c004400b8016226a01fc1b30a2a13ac8448afc80170004403804f001a227c2d085cb0e2619cc7df88388013000444d8015100e003444f883904ce3a0c44940058a36001410e80370016169c00689fb001227cc5bc81b30b961c2432e9067127d0026002821d006e003408d89fa800b087401b8005001a22ca002c04d04ce087400585a70b961bb439387070e261944339827f03960ce413384e91c5e04e40438005198a14a2002c6e90d720014004803f044501362e48122808707748444041988a007c11f8c4305ca349c623403181fe04140f5401f803e00c41f68031003e01041f0884d0f260004006804d0086136453489ad12aa23e40ae808e808700040068275062601cc03f4041842e007a018c0011062003442e80310ffe16b4133805500ae21640f88cc51de207443368a510a2a197484481b320ce208a018c7ff00821e4c0b3826700aa0a043358c5d00b219b4372843b109a00c442c8f6d1d4e145442b8d6100be010c17d90bc80bf099c140866d003e1a0c0558cb68063007c34184db07ba06c401840418ffe099c02c8055003e0fac126816109b221640f881f90081016602a801f00ae135c12a405789b2007a02ac855009b007c02684db10b220c4006885d0462258a026c00d003e214c2cd885d00021ffc02a879307ca2134026881880ab20c400087ff001a21740d085a900021ffc133815d1986080440c404d890209a410085a9034208a411286530cae1bec36c83b70971010e2148f8e80470004005401f808620c442d800d0002007c42c801509aa07fc38986730045007e00f8d0104621f32021c001016500ee28a8cfc806720d421682d7074100c60b0868c803b172c38886c3001613a40188809101a00cc021819f003900c613381a10136228a011c7ff10ba3c4c428401d88520594715861108e6342c289808b0e6e001200cc0011f81004e09f80310c1100260188622800b00c43124001802600140048001109a09243c9800d106209b442e40098026092c000885a800b00140008830800b004c125800909ce0004429800504921e4c006801914de29b44ab833504ca29446aa872702ae10c41ed8eeb1456141450d401980022064009824b0002216c000801304921e4c01180191ff600740f4800910a614243418d0101da1c2401d83db037100ee00088530026092c273816101de0a92011c001003f003442e401d8002004c124879303c60066009824b0002) (ReplayFast.packedGroup 5 0xe6000806a805f175c00a80170b3a1a3433680411dea018a012c00d00b9006600c800d013a022c041801500ba010401280330082018c2458061017200f404f802f1e0a00d2012c0150132018a00cc0a10082009400680930006142402f85e70bbe01a402e80630016028c7ed80ab090216a401c8401006601742d48001015a006401a4039840200e2051c2eb0d5e0162050c041004a024c001850900be01a424b839305d60164001800b021e32aa04cc061017208ca00cc2010bc6068466382250ca610c41ff801881270094028c00100a100f60348041007a018a028c00d01120054020806100c6017401a80b90b5a080426a805119850096012806681030034000803500d200cc031805d00c202e419b4039800200d2013c0270071001e0178006804b155c006805d011e0184283805f000200d479980250366185c020405380b23f6a026c3dd00020f7c127804c80a30684055401b8a3a02aa004c08100a210cc029400780b20784004800700363a0203fc5d70e021aac096841d0b520bac7ed80aa80fb10ec55f4073803a001a037c3f908cd016e1fc811880131064004405985f60022021c399001100be1c88008802f01f402d842f00de00bc0518059002e0fa400080b100e6107c021407d80b200bc1f48eaa80b701641ed802e802f00bc0518017085e0152021c42f008501662168068805f00bc02c805a805f00bc03f807d02c20ae4049805f0716369c05e85e709aa028427780ab05d63364132809880b300bc0b0807d00fe02f415c809300be146405e80010176026438b8058805f000c05e807d02c201fc0508001013201641bc818b083600bc02f86c90192062205ec00d0852014202cc42900b1016e214805a8177018c05cc16500c1007e167801e816f00340288ed300ad02ce13a8c3a8007000c458402580060092058c0030f4100a60018028804f000c013402f800600ba057c00303cd02b600182588157000c45b40a980060352053c00321a1028e00181c08143000c78d409d8006234a04dc003109d02660018f18812f000c3ea409580063e72048c003133d023e00181848117000c855408980063f52043c0031fe902160018f668107000c79d408180062b9203fc0031e4101f60018a9a80f7000c4a3407580062822039c003121501c6001886e80df000c545406b800623a2034c00310fd019e00188c080c7000c45440618006211202fc0031179017600188c480b7000c58940598006248a02bc003141901560018ab280a7000c578405180062c52027c00315b1010e00189648083000c41640398006266a01bc00312e900d600188128067000c447402d8006))) (q (q (ReplayFast.packedGroup 4 0x3f6c0108cb300120162013c007009a0184019805d003e01f4055806300430d9c003804d0a5e3f6c24880a503aa33f402c8643194e01bc23e401d800e01342eb85db010a014c054401b801a02b200cc0a5009a007402c808d002b0164039400b80c610ec01940078032001c00b800b005a01d42ce80a7001a02bc2eb802718f1002e00d80170032002c41a800d009e07c401b80150042341c28a8575068619b403b90628017005c00c802f0b3a003402b807b00020224005806a805f003400c8091005d006e006805f007a015c00d859d0032146400b807b211600e201ec0190036017c2ec802f8b3a005c05690428037001c02f804f0136005641a8017003200dc04381f100ca0082005c5ad0016006c0cd400b8b5a1774380819b19ea145428c906704a2017a003c00d000e024400a8003003201a40058017019d001e030800d00320584003808500d2018c2ce868d0cda003402e8ef50081001e006805d00d2058401780190b3a001c7ed849100b201fc03140078bae058400c802f0b3a1c0435580ab0b52018c01e8003091602040968006807b175c24e8003001623c2017c0610032005c01285d7005e0d0c38c86a10d1a19b40018069001a01c401e8063010608b4019408380822c2c1f180b0807b02b4769402f80d2009400c802f00c1) (ReplayFast.packedGroup 3 0x166c05b851100a9002e0038015001a013400080ad04ea006c01f8e4f188900260068007009a000400f800b001201740308063192a00d2005c0030b36005c0068091003e006402f8509000e02b40268001016e00a400586fc80330034003801f0032138a00fceab00370fa400340158036003402e8015003b175c04580030b36001c03080711da611dc03183e90161005600b801b003a025c00680030b36001c026803300ba16ac75c86fd033610c400a8022803b006c00b800d0006166c003804d003a007c04a80610066017463c85ab1da607a40cd803b00c5007e0068007009a00cc02e8027003e16ac35e80ab18ba)) (q (ReplayFast.packedGroup 2 0x146728047002200ac10d8031016a01e432181a70f8e0312002c00300da174c07f8005043600c402d8115008634b435d4005816a00c2001c00300a2003400380030002023c0fc8005043e093c05680b2800b000404e802500c201c4033803504ce004c0024003801600240068091015a0074004800d0006) (ReplayFast.packedGroup 1 0x2085c001400199d2000469580490096396c007806d00890006000800d04ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23765 : (runProg 6 (evenMask 217) (s23765,get4 s23765 0) p23765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h52 h64 h68 h84 h90 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s23765 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5211 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1248 57),(R Z5645 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z7300,Z2310,Z2310⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z334,(R (R Z5276 u22 22) u86 86),Z334,Z334⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5714,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2509 57),Z3649⟩,⟨⟨(R u108 Z588 108),(R Z5453 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1919,Z5829,Z1919,Z1919⟩,(R (R Z2769 u118 118) u125 125),Z3840⟩,⟨⟨(R u65 Z845 65),(R Z5564 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2091 57),Z6927,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2943 57),Z4624⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5227 u22 22) u86 86) u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1358,(R Z5663 u100 100),Z1358,Z1358⟩,⟨(R u62 Z2356 62),(R Z7452 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3386⟩,⟨⟨(R u1 Z396 1),(R (R Z5292 u22 22) u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,(R Z2581 u52 52),Z3713⟩,⟨⟨(R u14 Z654 14),Z5487,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1973 u118 118),Z5864,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2834,Z3877⟩,⟨⟨(R u20 Z926 20),(R (R Z5587 u96 96) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2157 u44 44),(R Z6994 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u57 Z3019 57),(R (R Z4782 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5243 u22 22) u86 86) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1390,(R Z5680 u100 100),Z1390,Z1390⟩,⟨Z2413,Z7704,Z2413,Z2413⟩,Z3501⟩,⟨⟨(R u14 Z458 14),(R (R Z5310 u22 22) u86 86),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R Z1759 u100 100),Z5766,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u116 Z2644 116),Z3760⟩,⟨⟨(R u7 Z725 7),(R (R Z5516 u93 93) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2013 71),(R Z6533 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2864,(R (R (R Z4203 u22 22) u86 86) u96 96)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z5603 u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u108 Z2216 108),Z7086,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u121 Z3058 121),(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5259 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1554,(R Z5697 u100 100),Z1554,Z1554⟩,Z2449,Z3594⟩,⟨⟨Z529,(R Z5434 u96 96),Z529,Z529⟩,⟨(R (R Z1815 u67 67) u100 100),Z5795,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),Z3806⟩,⟨⟨(R u14 Z772 14),(R Z5536 u93 93),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z2055,Z6892,Z2055,Z2055⟩,(R (R Z2900 u52 52) u64 64),(R (R Z4251 u22 22) u86 86)⟩,⟨⟨(R u71 Z1171 71),(R Z5626 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2274 108),(R Z7192 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u62 Z3182 62),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5215 u22 22) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1276 121),(R Z5650 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,(R Z7355 u28 28),Z2320,Z2320⟩,Z3323⟩,⟨⟨(R u7 Z343 7),(R (R Z5280 u22 22) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1666 1),Z5722,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2535 121),Z3665⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z5458,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1924,Z5835,Z1924,Z1924⟩,(R u62 Z2777 62),Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5571 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2112 121),Z6938,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2948 57),Z4716⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1365 u28 28),(R Z5667 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7465,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3425⟩,⟨⟨(R u65 Z418 65),(R (R Z5296 u22 22) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1724,Z5745,Z1724,Z1724⟩,(R u116 Z2589 116),Z3722⟩,⟨⟨(R u14 Z665 14),Z5502,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u7 Z1981 7),Z5871,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2848,Z3881⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5591 u96 96) u100 100),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2162 u44 44),Z7030,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u57 Z3029 57),Z4802⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R Z5247 u22 22) u86 86) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨(R u90 Z1423 90),(R Z5684 u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2428,(R Z7745 u28 28),Z2428,Z2428⟩,Z3521⟩,⟨⟨(R u90 Z482 90),(R (R Z5419 u93 93) u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,(R u116 Z2649 116),Z3775⟩,⟨⟨(R u71 Z740 71),(R (R Z5521 u93 93) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2021 71),Z6653,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2869,(R (R (R Z4208 u22 22) u86 86) u100 100)⟩,⟨⟨(R u7 Z1135 7),(R Z5609 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2221 108),(R Z7118 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3071,(R Z4838 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5263 u22 22) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1566,(R Z5701 u100 100),Z1566,Z1566⟩,Z2454,Z3613⟩,⟨⟨(R Z543 u67 67),(R Z5441 u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5806,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,Z2719,Z3823⟩,⟨⟨Z791,(R Z5542 u93 93),Z791,Z791⟩,⟨Z2071,Z6896,Z2071,Z2071⟩,Z2914,(R Z4460 u96 96)⟩,⟨⟨Z1182,(R Z5630 u96 96),Z1182,Z1182⟩,⟨(R u108 Z2281 108),(R Z7248 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5219 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1322 90),(R Z5654 u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2339,Z7423,Z2339,Z2339⟩,Z3335⟩,⟨⟨(R u71 Z363 71),(R (R Z5284 u22 22) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1694 65),Z5726,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2544 121),Z3689⟩,⟨⟨Z615,Z5471,Z615,Z615⟩,⟨Z1930,Z5845,Z1930,Z1930⟩,(R u62 Z2789 62),Z3863⟩,⟨⟨Z864,(R Z5579 u93 93),Z864,Z864⟩,⟨(R u121 Z2121 121),(R Z6961 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2961 121),(R (R (R Z4771 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5235 u22 22) u86 86) u96 96) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1372,(R Z5671 u100 100),Z1372,Z1372⟩,⟨Z2401,Z7480,Z2401,Z2401⟩,Z3434⟩,⟨⟨(R u65 Z427 65),(R (R Z5301 u22 22) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1735,Z5750,Z1735,Z1735⟩,Z2613,Z3738⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5507,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u7 Z1990 7),Z6273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2853,Z3885⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5595 u96 96) u100 100),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u108 Z2177 108),Z7060,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u57 Z3033 57),(R (R Z4814 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5251 u22 22) u86 86) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1458,(R Z5689 u100 100),Z1458,Z1458⟩,⟨Z2435,Z7822,Z2435,Z2435⟩,Z3572⟩,⟨⟨Z503,(R Z5423 u93 93),Z503,Z503⟩,⟨Z1779,Z5783,Z1779,Z1779⟩,Z2657,Z3782⟩,⟨⟨(R u71 Z748 71),(R (R Z5525 u93 93) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2041,Z6884,Z2041,Z2041⟩,Z2875,(R (R Z4215 u22 22) u86 86)⟩,⟨⟨(R u7 Z1146 7),(R Z5613 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2225 108),(R Z7130 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4842 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5267 u22 22) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1598,(R Z5705 u100 100),Z1598,Z1598⟩,(R Z2478 u64 64),Z3617⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R Z5445 u100 100),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1897,Z5816,Z1897,Z1897⟩,Z2741,Z3827⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5547 u93 93),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z2078 u100 100),Z6909,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z2935 57),(R Z4503 u100 100)⟩,⟨⟨(R u20 Z1200 20),(R Z5636 u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z7266,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,(R Z3233 u64 64),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5223 u22 22) u86 86) u93 93) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5658 u100 100),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7443,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5288 u22 22) u86 86),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u65 Z1701 65),Z5732,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2551 121),Z3707⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5481,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1945,Z5857,Z1945,Z1945⟩,Z2827,Z3873⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5583 u93 93),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u121 Z2128 121),Z6984,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4778 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5239 u22 22) u86 86) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1384,(R Z5675 u100 100),Z1384,Z1384⟩,⟨Z2405,Z7634,Z2405,Z2405⟩,Z3452⟩,⟨⟨Z436,(R (R Z5306 u22 22) u86 86),Z436,Z436⟩,⟨Z1755,Z5761,Z1755,Z1755⟩,(R Z2637 u52 52),Z3756⟩,⟨⟨(R u7 Z714 7),(R (R Z5511 u93 93) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1997 7),(R Z6493 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2859,(R (R Z4195 u22 22) u86 86)⟩,⟨⟨(R Z1044 u22 22),(R Z5599 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2207,Z7073,Z2207,Z2207⟩,(R u121 Z3048 121),(R Z4825 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5255 u22 22) u86 86) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1470 u30 30),(R Z5693 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2443,Z3579⟩,⟨⟨Z519,(R Z5430 u93 93),Z519,Z519⟩,⟨Z1805,Z5788,Z1805,Z1805⟩,(R u116 Z2697 116),Z3789⟩,⟨⟨(R u14 Z761 14),(R (R Z5529 u93 93) u100 100),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z2047,Z6888,Z2047,Z2047⟩,Z2881,(R (R Z4240 u22 22) u86 86)⟩,⟨⟨(R u71 Z1163 71),(R Z5622 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2241,Z7153,Z2241,Z2241⟩,(R u62 (R u57 Z3129 57) 62),(R Z4846 u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5272 u22 22) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5710,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2489,Z3633⟩,⟨⟨(R u68 Z580 68),(R Z5449 u100 100),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1903,Z5821,Z1903,Z1903⟩,Z2758,Z3833⟩,⟨⟨(R u1 Z823 1),(R Z5557 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2082 u100 100),(R Z6922 u28 28),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2939 57),Z4543⟩,⟨⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5641 u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2295,Z7286,Z2295,Z2295⟩,Z3257,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5212 u22 22) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5646 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2316,Z7302,Z2316,Z2316⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z337 7),(R (R Z5277 u22 22) u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5715,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u57 Z2512 57),Z3651⟩,⟨⟨(R u68 Z589 68),Z5454,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1920,Z5830,Z1920,Z1920⟩,(R (R Z2770 u118 118) u125 125),Z3841⟩,⟨⟨(R u65 Z847 65),(R Z5565 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2095 57),Z6935,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57),Z4700⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1362 u28 28),(R Z5664 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7453,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3388⟩,⟨⟨(R u1 Z398 1),(R (R Z5293 u22 22) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1715,Z5741,Z1715,Z1715⟩,(R Z2582 u52 52),Z3715⟩,⟨⟨(R u14 Z656 14),Z5492,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5866,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2836,Z3878⟩,⟨⟨Z943,(R (R Z5588 u96 96) u100 100),Z943,Z943⟩,⟨(R Z2159 u44 44),(R Z6996 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u57 Z3020 57),(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R (R Z5244 u22 22) u86 86) u96 96),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1391,(R Z5681 u100 100),Z1391,Z1391⟩,⟨Z2414,(R Z7733 u28 28),Z2414,Z2414⟩,Z3503⟩,⟨⟨(R u90 Z469 90),(R (R Z5311 u22 22) u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1760 u100 100),Z5767,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u116 Z2645 116),Z3762⟩,⟨⟨(R u71 Z733 71),(R (R Z5517 u93 93) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2016 71),(R Z6549 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2865,(R (R (R Z4204 u22 22) u86 86) u96 96)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z5606 u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u108 Z2217 108),(R Z7097 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u121 Z3059 121),(R Z4834 u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5260 u22 22) u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1555,(R Z5698 u100 100),Z1555,Z1555⟩,Z2450,Z3595⟩,⟨⟨Z535,(R Z5435 u96 96),Z535,Z535⟩,⟨(R (R Z1816 u67 67) u100 100),Z5799,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3808⟩,⟨⟨(R u14 Z773 14),(R Z5539 u93 93),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z2058,Z6893,Z2058,Z2058⟩,(R (R Z2904 u52 52) u64 64),Z4365⟩,⟨⟨(R u71 Z1172 71),(R Z5627 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2275 108),Z7227,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u62 Z3188 62),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5216 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1277 121),(R Z5651 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z7357 u28 28),Z2332,Z2332⟩,Z3327⟩,⟨⟨(R u7 Z344 7),(R (R Z5281 u22 22) u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1672 1),Z5723,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2538 121),Z3670⟩,⟨⟨Z599,Z5462,Z599,Z599⟩,⟨Z1925,Z5836,Z1925,Z1925⟩,(R u62 Z2780 62),Z3860⟩,⟨⟨(R u65 Z854 65),(R Z5575 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2115 121),Z6939,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121),Z4732⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5232 u22 22) u86 86) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1366 u28 28),(R Z5668 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2365 62),Z7469,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3427⟩,⟨⟨(R u65 Z421 65),(R (R Z5297 u22 22) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1726,Z5746,Z1726,Z1726⟩,(R u116 Z2590 116),Z3733⟩,⟨⟨(R u14 Z667 14),Z5503,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u7 Z1984 7),Z5872,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2849,Z3882⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5592 u96 96) u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 Z2164 108),Z7042,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u57 Z3030 57),Z4811⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R Z5248 u22 22) u86 86) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨(R u90 Z1424 90),(R Z5685 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2430,(R Z7747 u28 28),Z2430,Z2430⟩,Z3522⟩,⟨⟨(R u90 Z486 90),(R Z5420 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1764 u100 100),Z5780,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2651,Z3776⟩,⟨⟨(R u71 Z742 71),(R (R Z5522 u93 93) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2022 71),Z6677,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2872,(R (R Z4209 u22 22) u86 86)⟩,⟨⟨(R u7 Z1139 7),(R Z5610 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2222 108),Z7120,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5264 u22 22) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1569,(R Z5702 u100 100),Z1569,Z1569⟩,Z2463,Z3614⟩,⟨⟨Z546,(R Z5442 u96 96),Z546,Z546⟩,⟨Z1871,Z5810,Z1871,Z1871⟩,Z2723,Z3824⟩,⟨⟨Z802,(R Z5543 u93 93),Z802,Z802⟩,⟨Z2072,Z6898,Z2072,Z2072⟩,(R u116 Z2923 116),(R Z4473 u100 100)⟩,⟨⟨(R u20 Z1187 20),(R Z5631 u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u108 Z2284 108),(R Z7249 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3211,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5220 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5655 u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7433,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3337⟩,⟨⟨(R u71 Z364 71),(R (R Z5285 u22 22) u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1695 65),Z5729,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2547 121),Z3691⟩,⟨⟨Z618,Z5472,Z618,Z618⟩,⟨Z1931,Z5850,Z1931,Z1931⟩,(R Z2795 u22 22),Z3864⟩,⟨⟨(R u20 Z868 20),(R Z5580 u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u121 Z2123 121),Z6971,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2962 121),(R (R (R Z4772 u22 22) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5236 u22 22) u86 86) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1373,(R Z5672 u100 100),Z1373,Z1373⟩,⟨Z2402,Z7482,Z2402,Z2402⟩,Z3437⟩,⟨⟨(R u65 Z428 65),(R (R Z5302 u22 22) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1743,Z5752,Z1743,Z1743⟩,Z2632,Z3739⟩,⟨⟨(R u7 Z707 7),Z5508,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1992 7),(R Z6309 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2854,Z3886⟩,⟨⟨Z1023,(R (R Z5596 u96 96) u100 100),Z1023,Z1023⟩,⟨(R (R Z2187 u110 110) u122 122),Z7061,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3034 57),(R Z4822 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5252 u22 22) u86 86) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,(R Z5690 u100 100),Z1461,Z1461⟩,Z2437,Z3574⟩,⟨⟨Z514,(R Z5426 u93 93),Z514,Z514⟩,⟨Z1787,Z5784,Z1787,Z1787⟩,Z2665,Z3784⟩,⟨⟨(R u71 Z749 71),(R (R Z5526 u93 93) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2042,Z6885,Z2042,Z2042⟩,Z2876,(R (R Z4219 u22 22) u86 86)⟩,⟨⟨(R u7 Z1149 7),(R Z5615 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2226,(R Z7132 u28 28),Z2226,Z2226⟩,(R u116 (R u108 Z3105 108) 116),(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5269 u22 22) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5706 u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R (R Z2480 u44 44) u64 64),Z3619⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z5446 u100 100),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1898,Z5817,Z1898,Z1898⟩,Z2743,Z3828⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5548 u93 93),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z2079 u100 100),Z6911,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2936 57),(R Z4508 u100 100)⟩,⟨⟨(R u20 Z1201 20),(R Z5638 u96 96),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z7267,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R Z3234 u64 64),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5659 u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2347 u125 125),(R Z7445 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3382⟩,⟨⟨(R u71 Z368 71),(R (R Z5289 u22 22) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2556,Z3708⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5482,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1948,Z5858,Z1948,Z1948⟩,Z2828,Z3874⟩,⟨⟨Z917,(R Z5584 u93 93),Z917,Z917⟩,⟨Z2131,Z6991,Z2131,Z2131⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4779 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5240 u22 22) u86 86) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1386,(R Z5677 u100 100),Z1386,Z1386⟩,⟨Z2407,(R Z7688 u28 28),Z2407,Z2407⟩,Z3454⟩,⟨⟨Z440,(R (R Z5307 u22 22) u86 86),Z440,Z440⟩,⟨Z1756,Z5762,Z1756,Z1756⟩,(R u116 Z2640 116),Z3757⟩,⟨⟨(R u7 Z716 7),(R (R Z5512 u93 93) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2007 71),(R Z6495 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2860,(R (R Z4196 u22 22) u86 86)⟩,⟨⟨(R Z1046 u22 22),(R Z5600 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2210 u44 44),Z7074,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u121 Z3055 121),(R (R Z4826 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5256 u22 22) u86 86) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1471 u30 30),(R Z5694 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2444,Z3589⟩,⟨⟨Z522,(R (R Z5431 u96 96) u100 100),Z522,Z522⟩,⟨Z1808,Z5789,Z1808,Z1808⟩,(R u116 Z2703 116),Z3801⟩,⟨⟨(R u14 Z762 14),(R (R Z5530 u93 93) u100 100),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z2052,Z6889,Z2052,Z2052⟩,Z2888,(R (R Z4244 u22 22) u86 86)⟩,⟨⟨(R u71 Z1165 71),(R Z5623 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2269 108),Z7157,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5273 u22 22) u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1605 u93 93),Z5711,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u108 Z2498 108),Z3642⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R Z5450 u100 100),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1905,Z5823,Z1905,Z1905⟩,Z2764,Z3835⟩,⟨⟨(R u1 Z828 1),(R Z5558 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2083,Z6923,Z2083,Z2083⟩,(R u57 Z2940 57),Z4545⟩,⟨⟨(R (R Z1231 u84 84) u86 86),(R Z5642 u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2302,(R Z7297 u28 28),Z2302,Z2302⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z5208 u22 22) u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5213 u22 22) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5647 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2318,(R Z7322 u28 28),Z2318,Z2318⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R (R Z5278 u22 22) u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5716,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2515 57),Z3656⟩,⟨⟨(R u108 (R u68 Z590 68) 108),Z5455,(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1921,Z5832,Z1921,Z1921⟩,(R Z2771 u125 125),Z3854⟩,⟨⟨(R u65 Z849 65),(R Z5567 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2100 57),(R Z6936 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2946 57),Z4704⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),(R Z5665 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2360 62),Z7454,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3390⟩,⟨⟨(R u1 Z405 1),(R (R Z5294 u22 22) u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1718,Z5742,Z1718,Z1718⟩,(R Z2584 u52 52),Z3716⟩,⟨⟨(R u14 Z657 14),Z5497,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5868,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2838,Z3879⟩,⟨⟨Z958,(R (R Z5589 u96 96) u100 100),Z958,Z958⟩,⟨(R Z2160 u44 44),Z7001,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u57 Z3021 57),(R Z4800 u96 96)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R (R Z5245 u22 22) u86 86) u96 96),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1392,(R Z5682 u100 100),Z1392,Z1392⟩,⟨Z2423,(R Z7734 u28 28),Z2423,Z2423⟩,Z3510⟩,⟨⟨(R u90 Z476 90),(R (R Z5312 u22 22) u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1761 u100 100),Z5769,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u116 Z2646 116),Z3763⟩,⟨⟨(R u71 Z736 71),(R (R Z5518 u93 93) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2018 71),Z6581,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2866,(R (R (R Z4205 u22 22) u86 86) u100 100)⟩,⟨⟨Z1129,(R Z5607 u96 96),Z1129,Z1129⟩,⟨(R u108 Z2219 108),Z7107,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u121 Z3060 121),(R Z4836 u96 96)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5261 u22 22) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1557,(R Z5699 u100 100),Z1557,Z1557⟩,Z2452,Z3596⟩,⟨⟨(R Z540 u67 67),(R Z5438 u96 96),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1819,Z5800,Z1819,Z1819⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),Z3809⟩,⟨⟨(R u14 Z774 14),(R Z5540 u93 93),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z2059,Z6894,Z2059,Z2059⟩,(R u116 Z2910 116),(R Z4412 u93 93)⟩,⟨⟨(R u71 Z1174 71),(R Z5628 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2278 108),Z7237,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u62 Z3189 62),Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5217 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1317 90),(R Z5652 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2334,(R Z7401 u28 28),Z2334,Z2334⟩,Z3328⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5282 u22 22) u86 86),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u65 Z1689 65),Z5724,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2541 121),Z3672⟩,⟨⟨(R u14 Z602 14),Z5463,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1926,Z5841,Z1926,Z1926⟩,(R u62 Z2783 62),Z3861⟩,⟨⟨(R u65 Z856 65),(R Z5576 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2117 121),Z6941,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121),(R (R Z4769 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5233 u22 22) u86 86) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1369,(R Z5669 u100 100),Z1369,Z1369⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7471,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3428⟩,⟨⟨(R u65 Z422 65),(R (R Z5299 u22 22) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,Z5747,Z1729,Z1729⟩,(R u116 Z2602 116),Z3735⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5504,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u7 Z1986 7),Z6213,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2850,Z3883⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5593 u96 96) u100 100),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u108 Z2166 108),(R Z7058 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u57 Z3031 57),Z4812⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5249 u22 22) u86 86) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1436 90),(R Z5687 u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2431,(R Z7748 u28 28),Z2431,Z2431⟩,Z3524⟩,⟨⟨(R Z488 u78 78),(R Z5421 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1771,Z5781,Z1771,Z1771⟩,Z2652,Z3778⟩,⟨⟨(R u71 Z745 71),(R (R Z5523 u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2023 71),Z6685,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2873,(R (R Z4211 u22 22) u86 86)⟩,⟨⟨(R u7 Z1141 7),(R Z5611 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2223 108),Z7127,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4840 u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5265 u22 22) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1574,(R Z5703 u100 100),Z1574,Z1574⟩,(R (R Z2475 u44 44) u64 64),Z3615⟩,⟨⟨Z547,(R Z5443 u100 100),Z547,Z547⟩,⟨Z1879,Z5812,Z1879,Z1879⟩,Z2726,Z3825⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5544 u93 93),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2076,Z6900,Z2076,Z2076⟩,(R (R Z2928 u118 118) u128 128),(R Z4475 u100 100)⟩,⟨⟨(R u20 Z1189 20),(R Z5632 u96 96),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 Z2287 108),(R Z7250 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3231,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5221 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5656 u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7434 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3339⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5286 u22 22) u86 86),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2548 121),Z3696⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5479,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1937,Z5852,Z1937,Z1937⟩,Z2825,Z3866⟩,⟨⟨(R u90 Z899 90),(R Z5581 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2125 121),Z6981,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2963 121),(R (R Z4773 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5237 u22 22) u86 86) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1378,(R Z5673 u100 100),Z1378,Z1378⟩,⟨Z2403,(R Z7522 u28 28),Z2403,Z2403⟩,Z3439⟩,⟨⟨(R u65 Z430 65),(R (R Z5304 u22 22) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1744,Z5759,Z1744,Z1744⟩,(R Z2634 u52 52),Z3741⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1995 7),(R Z6311 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2855,(R (R Z3983 u22 22) u86 86)⟩,⟨⟨Z1038,(R (R Z5597 u96 96) u100 100),Z1038,Z1038⟩,⟨Z2189,Z7063,Z2189,Z2189⟩,(R u121 Z3045 121),(R Z4823 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5253 u22 22) u86 86) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1464,(R Z5691 u100 100),Z1464,Z1464⟩,Z2439,Z3575⟩,⟨⟨Z515,(R Z5428 u93 93),Z515,Z515⟩,⟨Z1788,Z5785,Z1788,Z1788⟩,(R u116 Z2693 116),Z3786⟩,⟨⟨(R u71 Z751 71),(R (R Z5527 u93 93) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2044,Z6886,Z2044,Z2044⟩,Z2877,(R (R Z4227 u22 22) u86 86)⟩,⟨⟨(R u71 Z1158 71),(R Z5616 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2230,Z7137,Z2230,Z2230⟩,(R u116 (R u108 Z3117 108) 116),(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5270 u22 22) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5707 u100 100),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,(R u108 Z2485 108),Z3620⟩,⟨⟨(R u108 Z576 108),(R Z5447 u100 100),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1900,Z5818,Z1900,Z1900⟩,Z2744,Z3829⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5549 u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2080,Z6912,Z2080,Z2080⟩,(R u57 Z2937 57),Z4516⟩,⟨⟨Z1202,(R Z5639 u96 96),Z1202,Z1202⟩,⟨(R u108 (R Z2293 u100 100) 108),Z7271,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3254,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5660 u100 100),Z1341,Z1341⟩,⟨(R u62 Z2351 62),(R Z7446 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3384⟩,⟨⟨(R u71 Z369 71),(R (R Z5290 u22 22) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1704 65),Z5737,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2560,Z3710⟩,⟨⟨(R Z651 u93 93),Z5485,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1951,Z5862,Z1951,Z1951⟩,Z2830,Z3875⟩,⟨⟨(R u20 Z919 20),(R Z5585 u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2136,(R Z6992 u28 28),Z2136,Z2136⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4780 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5241 u22 22) u86 86) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1388,(R Z5678 u100 100),Z1388,Z1388⟩,⟨Z2409,(R Z7690 u28 28),Z2409,Z2409⟩,Z3456⟩,⟨⟨(R u14 Z447 14),(R (R Z5308 u22 22) u86 86),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1757,Z5763,Z1757,Z1757⟩,(R u116 Z2642 116),Z3758⟩,⟨⟨(R u7 Z722 7),(R (R Z5513 u93 93) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2010 71),Z6497,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2862,(R (R (R Z4197 u22 22) u86 86) u93 93)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5601 u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2212 u44 44),Z7075,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u121 Z3056 121),(R Z4829 u96 96)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5257 u22 22) u86 86) u100 100),Z247,Z247⟩,⟨(R Z1472 u30 30),(R Z5695 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2446,Z3591⟩,⟨⟨Z523,(R Z5432 u96 96),Z523,Z523⟩,⟨(R (R Z1813 u67 67) u100 100),Z5792,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u116 (R Z2713 u100 100) 116),Z3803⟩,⟨⟨(R u14 Z770 14),(R (R Z5531 u93 93) u100 100),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z2053,Z6890,Z2053,Z2053⟩,Z2894,(R (R Z4247 u22 22) u86 86)⟩,⟨⟨(R u71 Z1167 71),(R Z5624 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2271 108),Z7166,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4848 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5274 u22 22) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1614,Z5712,Z1614,Z1614⟩,(R (R Z2504 u110 110) u128 128),Z3645⟩,⟨⟨(R u108 Z585 108),(R Z5451 u100 100),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1911,Z5824,Z1911,Z1911⟩,(R (R Z2766 u118 118) u125 125),Z3837⟩,⟨⟨(R u65 Z840 65),(R Z5559 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),Z6924,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2941 57),Z4552⟩,⟨⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5643 u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2306,Z7298,Z2306,Z2306⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z5209 u22 22) u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5214 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5648 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2319,(R Z7343 u28 28),Z2319,Z2319⟩,Z3321⟩,⟨⟨(R u7 Z342 7),(R (R Z5279 u22 22) u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1663 1),Z5719,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57),Z3663⟩,⟨⟨(R u108 Z591 108),Z5457,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1923,Z5833,Z1923,Z1923⟩,(R u62 Z2774 62),Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5570 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2105,Z6937,Z2105,Z2105⟩,(R u57 Z2947 57),Z4712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5230 u22 22) u86 86) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1364 u28 28),(R Z5666 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),Z7456,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3424⟩,⟨⟨(R u65 Z415 65),(R (R Z5295 u22 22) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1723,Z5744,Z1723,Z1723⟩,(R Z2586 u52 52),Z3719⟩,⟨⟨(R u14 Z663 14),Z5500,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5869,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2842,Z3880⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5590 u96 96) u100 100),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2161,Z7017,Z2161,Z2161⟩,(R u57 Z3022 57),(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R Z5246 u22 22) u86 86) u96 96),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1393,(R Z5683 u100 100),Z1393,Z1393⟩,⟨Z2425,(R Z7736 u28 28),Z2425,Z2425⟩,Z3519⟩,⟨⟨(R u90 Z480 90),(R (R Z5418 u93 93) u96 96),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1762 u100 100),Z5772,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 Z2647 116),Z3764⟩,⟨⟨(R u71 Z739 71),(R (R Z5519 u93 93) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2019 71),Z6633,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2868,(R (R (R Z4207 u22 22) u86 86) u100 100)⟩,⟨⟨(R u7 Z1132 7),(R Z5608 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2220 108),Z7117,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3069,(R Z4837 u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5262 u22 22) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1560,(R Z5700 u100 100),Z1560,Z1560⟩,Z2453,Z3610⟩,⟨⟨(R Z541 u67 67),(R Z5440 u96 96),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),Z5805,(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),Z3817⟩,⟨⟨Z777,(R Z5541 u93 93),Z777,Z777⟩,⟨Z2070,Z6895,Z2070,Z2070⟩,(R u116 Z2911 116),(R Z4455 u96 96)⟩,⟨⟨(R u71 Z1175 71),(R Z5629 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2280 108),Z7247,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u62 Z3191 62),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5218 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5653 u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2336,(R Z7413 u28 28),Z2336,Z2336⟩,Z3333⟩,⟨⟨(R u71 Z362 71),(R (R Z5283 u22 22) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1692 65),Z5725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2542 121),Z3677⟩,⟨⟨(R u14 Z609 14),Z5465,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1928,Z5844,Z1928,Z1928⟩,(R u62 Z2786 62),Z3862⟩,⟨⟨Z859,(R Z5578 u93 93),Z859,Z859⟩,⟨(R u121 Z2119 121),Z6945,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121),(R (R (R Z4770 u22 22) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5234 u22 22) u86 86) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1370,(R Z5670 u100 100),Z1370,Z1370⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7473,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3430⟩,⟨⟨(R u65 Z424 65),(R (R Z5300 u22 22) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1731,Z5748,Z1731,Z1731⟩,(R (R Z2611 u118 118) u122 122),Z3737⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5506,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u7 Z1987 7),Z6265,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2852,Z3884⟩,⟨⟨(R u20 Z971 20),(R (R Z5594 u96 96) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2171,Z7059,Z2171,Z2171⟩,(R u57 Z3032 57),(R (R Z4813 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5250 u22 22) u86 86) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5688 u100 100),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2433,(R Z7749 u28 28),Z2433,Z2433⟩,Z3525⟩,⟨⟨Z493,(R Z5422 u93 93),Z493,Z493⟩,⟨Z1773,Z5782,Z1773,Z1773⟩,Z2655,Z3780⟩,⟨⟨(R u71 Z746 71),(R (R Z5524 u93 93) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2030,Z6705,Z2030,Z2030⟩,Z2874,(R (R Z4212 u22 22) u86 86)⟩,⟨⟨(R u7 Z1145 7),(R Z5612 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2224 108),(R Z7129 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4841 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5266 u22 22) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1597,(R Z5704 u100 100),Z1597,Z1597⟩,(R (R Z2477 u44 44) u64 64),Z3616⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z5444 u100 100),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1893,Z5815,Z1893,Z1893⟩,Z2740,Z3826⟩,⟨⟨(R Z806 u78 78),(R Z5546 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z2077 u100 100),Z6906,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2933 57),(R Z4501 u100 100)⟩,⟨⟨(R u20 Z1199 20),(R Z5634 u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7252 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R Z3232 u64 64),Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1328 90),(R Z5657 u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7436,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3341⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5287 u22 22) u86 86),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u65 Z1700 65),Z5731,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2550 121),Z3706⟩,⟨⟨(R Z647 u78 78),Z5480,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1942,Z5855,Z1942,Z1942⟩,Z2826,Z3868⟩,⟨⟨(R u90 Z910 90),(R Z5582 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2126 121),(R Z6982 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4776 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5238 u22 22) u86 86) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1379,(R Z5674 u100 100),Z1379,Z1379⟩,⟨Z2404,(R Z7588 u28 28),Z2404,Z2404⟩,Z3451⟩,⟨⟨(R u65 Z431 65),(R (R Z5305 u22 22) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1746,Z5760,Z1746,Z1746⟩,(R Z2635 u52 52),Z3754⟩,⟨⟨(R u7 Z713 7),(R (R Z5510 u93 93) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1996 7),Z6329,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2856,(R (R Z4193 u22 22) u86 86)⟩,⟨⟨Z1041,(R Z5598 u96 96),Z1041,Z1041⟩,⟨Z2200,(R Z7072 u28 28),Z2200,Z2200⟩,(R u121 Z3046 121),(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5254 u22 22) u86 86) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1469 u30 30),(R Z5692 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2441,Z3577⟩,⟨⟨Z518,(R Z5429 u93 93),Z518,Z518⟩,⟨Z1790,Z5786,Z1790,Z1790⟩,(R u116 Z2694 116),Z3787⟩,⟨⟨Z758,(R (R Z5528 u93 93) u100 100),Z758,Z758⟩,⟨Z2046,Z6887,Z2046,Z2046⟩,Z2878,(R (R Z4232 u22 22) u86 86)⟩,⟨⟨(R u71 Z1161 71),(R Z5617 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2233,Z7145,Z2233,Z2233⟩,(R u62 (R u57 Z3125 57) 62),(R Z4845 u100 100)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5271 u22 22) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5709,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,(R u108 Z2487 108),Z3632⟩,⟨⟨(R u108 Z579 108),(R Z5448 u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1902,Z5820,Z1902,Z1902⟩,Z2757,Z3830⟩,⟨⟨Z811,(R Z5550 u93 93),Z811,Z811⟩,⟨(R Z2081 u100 100),Z6916,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2938 57),Z4524⟩,⟨⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5640 u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z7278,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3255,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5226 u22 22) u86 86) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1355,(R Z5661 u100 100),Z1355,Z1355⟩,⟨(R u62 Z2354 62),(R Z7448 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3385⟩,⟨⟨(R u1 Z389 1),(R (R Z5291 u22 22) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,Z5739,Z1706,Z1706⟩,Z2566,Z3712⟩,⟨⟨(R u14 Z653 14),Z5486,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5863,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2833,Z3876⟩,⟨⟨(R u20 Z924 20),(R Z5586 u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2154,(R Z6993 u28 28),Z2154,Z2154⟩,Z3018,(R (R Z4781 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5242 u22 22) u86 86) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1389,(R Z5679 u100 100),Z1389,Z1389⟩,⟨Z2411,(R Z7692 u28 28),Z2411,Z2411⟩,Z3458⟩,⟨⟨(R u14 Z453 14),(R (R Z5309 u22 22) u86 86),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1758,Z5765,Z1758,Z1758⟩,(R u116 Z2643 116),Z3759⟩,⟨⟨(R u7 Z723 7),(R (R Z5515 u93 93) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2012 71),Z6513,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2863,(R (R (R Z4199 u22 22) u86 86) u93 93)⟩,⟨⟨(R Z1072 u86 86),(R Z5602 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2213 u44 44),Z7077,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u121 Z3057 121),(R Z4830 u96 96)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z5258 u22 22) u86 86),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1553,(R Z5696 u100 100),Z1553,Z1553⟩,Z2448,Z3593⟩,⟨⟨Z525,(R Z5433 u96 96),Z525,Z525⟩,⟨(R (R Z1814 u67 67) u100 100),Z5794,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u116 (R Z2714 u84 84) 116),Z3805⟩,⟨⟨(R u14 Z771 14),(R Z5535 u93 93),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z2054,(R Z6891 u28 28),Z2054,Z2054⟩,(R (R Z2899 u52 52) u64 64),(R (R Z4248 u22 22) u86 86)⟩,⟨⟨(R u71 Z1169 71),(R Z5625 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2272 108),Z7191,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u62 Z3181 62),Z4853⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5275 u22 22) u86 86),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5713,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2507,Z3647⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R Z5452 u100 100),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1914,Z5826,Z1914,Z1914⟩,(R (R Z2767 u118 118) u125 125),Z3839⟩,⟨⟨(R u65 Z843 65),(R Z5560 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),Z6925,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2942 57),Z4564⟩,⟨⟨Z1235,(R Z5644 u96 96),Z1235,Z1235⟩,⟨Z2308,Z7299,Z2308,Z2308⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z5210 u22 22) u86 86) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23765 ok23765)
