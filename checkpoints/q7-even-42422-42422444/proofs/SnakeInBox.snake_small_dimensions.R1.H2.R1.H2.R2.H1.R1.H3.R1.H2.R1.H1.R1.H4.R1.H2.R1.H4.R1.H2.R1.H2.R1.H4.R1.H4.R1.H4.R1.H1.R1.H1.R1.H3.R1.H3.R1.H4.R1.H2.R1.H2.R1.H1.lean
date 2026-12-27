import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s33839 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 7453250302382673575962) (lf 90117)) (node (lf 10625473221738958618640) (lf 981883680853491736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 35738356244527) (lf 981883680853770292) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108012517094375590) (lf 7453178234893030866952) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 1026906483658555403) (lf 111061680865316) (lf 1138699)) (node (lf 12282290339) (lf 8043555121041219354652) (lf 12282290339) (lf 12282290339)) (node (lf 125357547602052) (lf 8634103147273783115830) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507124760752) (lf 7674521151578461880332) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879587985) (lf 1026920779659116598) (lf 8191264200311683235902) (lf 11879587985)) (node (lf 3288719399) (lf 1080949679992782876) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1035933474257289280) (lf 14027448519) (lf 14027448519)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 126450682920971) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 169328347856932) (lf 1053936877918847020) (lf 169328347856932) (lf 169328347856932)) (node (lf 1576312102422495262) (lf 1035947767908483158) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3309887) (lf 84672461881366) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3187075) (lf 828753601639006240) (lf 1204359)) (node (lf 6644080675) (lf 125351036928024) (lf 6644080675) (lf 6644080675)) (node (lf 1581121) (lf 8855491096656953032756) (lf 1581121) (lf 1581121)) (node (lf 1071986469458690218) (lf 7231889363602151653384) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 86321394720901) (lf 94567328710700) (lf 7453277332776530870314) (lf 86321394720901)) (node (lf 828759099600830600) (lf 819740897981153308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035941177349128326) (lf 5100863546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147495) (lf 7231844329804901122060) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 9328754746) (lf 130855172161606) (lf 12013723795)) (node (lf 12819226791) (lf 1080949680529866780) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 5771984968) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3277083) (lf 7305649324896429572116) (lf 3277083) (lf 3277083))) (node (node (lf 1946378253) (lf 9329115222) (lf 1946378253) (lf 1946378253)) (node (lf 846776247694688404) (lf 1026915281094344748) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6913040483) (lf 1026940569861783642) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 91269531746326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 100064886702104) (lf 12349341728) (lf 2483134469)) (node (lf 55528894275619) (lf 131948912115736) (lf 55528894275619) (lf 55528894275619)) (node (lf 869299194305118384) (lf 8412580088802280210486) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129856897071) (lf 7453367386077380771848) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187975) (lf 98965375107124) (lf 130853293113386) (lf 1187975)) (node (lf 129204361715875) (lf 1026906483658801180) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829979639883) (lf 125351037157434) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577847487) (lf 891813890684928012) (lf 16577847487) (lf 16577847487))) (node (node (lf 10537312389) (lf 981890281211904064) (lf 10537312389) (lf 10537312389)) (node (lf 12953460911) (lf 8043600165833586163756) (lf 12953460911) (lf 12953460911)) (node (lf 1728661) (lf 1035953265466703944) (lf 1728661) (lf 1728661)) (node (lf 3309863) (lf 7453277320681902964756) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413228684) (lf 1080992560946429963) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 135802102669463) (lf 8855256909476329340980) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772442787) (lf 5903588682303826657288) (lf 15772442787) (lf 15772442787)) (node (lf 3195229) (lf 12349259798) (lf 3195229) (lf 3195229)))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 7231889378995314442276) (lf 73735)) (node (lf 15369347237) (lf 1053967664244621336) (lf 15369347237) (lf 15369347237)) (node (lf 15235326147) (lf 1035927976699068470) (lf 15235326147) (lf 15235326147)) (node (lf 16040943791) (lf 6051198665889813790732) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731789) (lf 1053941277911760948) (lf 936856486981271620) (lf 2214731789)) (node (lf 103915460059301) (lf 981870486714122268) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 105558888218688) (lf 5436448837) (lf 5436448837)) (node (lf 3482023) (lf 130851279847436) (lf 3482023) (lf 3482023))) (node (node (lf 100065692762246) (lf 119856096297032) (lf 100065692762246) (lf 100065692762246)) (node (lf 3959857203) (lf 8043645201829859950636) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1026940568519524428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 8781541973183208931348) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 85769960259608) (lf 12819112095) (lf 12819112095)) (node (lf 34638576050203) (lf 8855301945472603127860) (lf 34638576050203) (lf 34638576050203)) (node (lf 129757741613220) (lf 6272568599774962565128) (lf 129757741613220) (lf 129757741613220)) (node (lf 3408231) (lf 122055857782806) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155655) (lf 3359091) (lf 891813891624452122) (lf 155655)) (node (lf 106113677910173) (lf 1080962874132037656) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576148527) (lf 1080962874132316212) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076604459) (lf 828750301493461000) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 1053928081825431563) (lf 891813892429758502) (lf 614411)) (node (lf 15503646887) (lf 774704905868115996) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 8855473083357955145782) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 6125012663782550487052) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 130854635290686) (lf 1204243)) (node (lf 4228243499) (lf 8634058096983858167836) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8486484164185122619456) (lf 14966972619) (lf 14966972619)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 131950724382796) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973740197) (lf 1026915279752052780) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827035) (lf 1035953265466703958) (lf 1827035) (lf 1827035)) (node (lf 3440961) (lf 7453205264187376533526) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 9059893259) (lf 7453250305681208459296) (lf 1335435)) (node (lf 11476967587) (lf 105558217064472) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 100060390441014) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175177963) (lf 93467615510536) (lf 16175177963) (lf 16175177963))) (node (node (lf 702640716170477700) (lf 1026915279751708683) (lf 12349423658) (lf 702640716170477700)) (node (lf 101166882275464) (lf 819740899860201500) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453701) (lf 126450682888250) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798647) (lf 7453223273088327909388) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 125351036928011) (lf 122059750096976) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 810742496027377708) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 131948912148552) (lf 16174948497) (lf 16174948497)) (node (lf 3244321) (lf 6272640663966070390804) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 1053962168901124186) (lf 1946329101) (lf 1946329101)) (node (lf 34638307581975) (lf 8855491092258906521644) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 1053962167626055770) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7453250300183650320406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 9060319256) (lf 107762877497376) (lf 4630814725)) (node (lf 55528894275589) (lf 125351037075480) (lf 55528894275589) (lf 55528894275589)) (node (lf 869298094524989600) (lf 864791192066850870) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13503521126143666798638) (lf 7453376393276635529224) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1302667) (lf 98965375221812) (lf 999900284157935664) (lf 1302667)) (node (lf 1053936882281627786) (lf 85769960505372) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 129206509461699) (lf 1035947767908483130) (lf 129206509461699) (lf 129206509461699)) (node (lf 16510730430) (lf 7453340366678639755276) (lf 16510730430) (lf 16510730430))) (node (node (lf 1237015) (lf 1053947873035026443) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 8855256905078282829868) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 1053968763756265544) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 909828289731313684) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 810733698323546136) (lf 2214846491) (lf 2214846491)) (node (lf 135802505322647) (lf 981883680853540916) (lf 135802505322647) (lf 135802505322647)) (node (lf 195719848542276) (lf 5534689829625983565832) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277151) (lf 104463671476246) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 819740903416971292) (lf 7453277329477995986980) (lf 1122439)) (node (lf 99517413499013) (lf 1080990361923141656) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161633475) (lf 981884780365398070) (lf 14161633475) (lf 14161633475)) (node (lf 1974385) (lf 7010429357724455305228) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 98965107179572) (lf 13289062470) (lf 3288473609)) (node (lf 103915728511117) (lf 1080949679992668188) (lf 103915728511117) (lf 103915728511117)) (node (lf 12248998395249496195084) (lf 1053947873035092032) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3178761) (lf 6272568606372032331796) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 125353654517832) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405347) (lf 864785694508711980) (lf 3691405347) (lf 3691405347)) (node (lf 122610245001371) (lf 119854821228620) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 8781559987581718446100) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 94563100622872) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371814563866) (lf 1026919677798449204) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65427854647335) (lf 7305586267904576503816) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391851) (lf 828750302701420570) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 8191210137324945391642) (lf 548899)) (node (lf 10805813393) (lf 100060658843672) (lf 10805813393) (lf 10805813393)) (node (lf 11732417495893667069982) (lf 8855419039062914973748) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1630361895557480490) (lf 7231862342004387381256) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 810742494416699403) (lf 12349390886) (lf 1663115)) (node (lf 11208532105) (lf 810733699665920028) (lf 11208532105) (lf 11208532105)) (node (lf 56630151012419) (lf 1080963974181027894) (lf 56630151012419) (lf 56630151012419)) (node (lf 2023651) (lf 7010456379322219577356) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 1080963973643681803) (lf 122058944790596) (lf 1812127763)) (node (lf 7449600047) (lf 8634103132980131954716) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 8486529200181396406336) (lf 16040845519) (lf 16040845519)) (node (lf 3227927) (lf 6051252713483388846100) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 9329115212) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 99517816152213) (lf 94566053756972) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967070927) (lf 1080990361923141718) (lf 14967070927) (lf 14967070927)) (node (lf 3391811) (lf 7305649325995941199894) (lf 3391811) (lf 3391811)))) (node (node (node (lf 1597603) (lf 126452897726475) (lf 96767761055776) (lf 1597603)) (node (lf 12013854883) (lf 1053947873035026456) (lf 12013854883) (lf 12013854883)) (node (lf 106115691421857) (lf 1026920777309962294) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175177901) (lf 882806691161735176) (lf 16175177901) (lf 16175177901))) (node (node (lf 139275) (lf 1053936880133685292) (lf 107763548586026) (lf 139275)) (node (lf 32438747504683) (lf 8633895967397272535068) (lf 32438747504683) (lf 32438747504683)) (node (lf 1477224663142154308) (lf 5771984954) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16577781943) (lf 6494019602851450667020) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 128652189450298) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672337) (lf 8486313016404165951532) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151171) (lf 126450683002952) (lf 5839151171) (lf 5839151171)) (node (lf 3178789) (lf 8781397857995132813332) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186389) (lf 1035953265466703883) (lf 103914386186389) (lf 103914386186389)) (node (lf 11437512780695877238806) (lf 7084369478396991160372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504023779) (lf 8855491123045232099428) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 7453277321781414592534) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 125353386082328) (lf 7674755349754201849888) (lf 13221568645)) (node (lf 11611185315) (lf 8053686296) (lf 11611185315) (lf 11611185315)) (node (lf 5570601027) (lf 1026920777310076982) (lf 5570601027) (lf 5570601027)) (node (lf 16175194347) (lf 8191264170624869285896) (lf 16175194347) (lf 16175194347))) (node (node (lf 1433735) (lf 98961818288135) (lf 7453376415266868084784) (lf 1433735)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053955576127045770) (lf 1035953265466703930) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 3162371) (lf 8781532961585907662860) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 105562445381696) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833297) (lf 94563771826220) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419007622332438) (lf 128650914381896) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3440941) (lf 7305766418486741418004) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 85766739034136) (lf 2080595991) (lf 2080595991)) (node (lf 9076626847213796245654) (lf 1080962874132086836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 130307497681093) (lf 828743704423596040) (lf 130307497681093) (lf 130307497681093)) (node (lf 3309923) (lf 7453376400973216923670) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1122313) (lf 864776899690758172) (lf 12349374500) (lf 1122313)) (node (lf 8412526040113556504708) (lf 131949449314328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336097181763) (lf 1080963973643943990) (lf 42336097181763) (lf 42336097181763)) (node (lf 202317723467824) (lf 8781316788803793485836) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5436219409) (lf 100059450884107) (lf 13960151120) (lf 5436219409)) (node (lf 6936768500368374268044) (lf 1035913683047907356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 981890277923455040) (lf 7449747535) (lf 7449747535)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449))) (node (node (lf 1261021641035644936) (lf 131950455947336) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12282405043) (lf 1026915279751938092) (lf 12282405043) (lf 12282405043)) (node (lf 120410617757850) (lf 125352379449420) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359035) (lf 5903651740395191353366) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843104918) (lf 1053936877918584856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559213) (lf 98964100153396) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526599) (lf 82472499068936) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162479) (lf 6272631660065350516762) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 8191264180520473935898) (lf 1204357)) (node (lf 1335331) (lf 1080963973643681816) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 8855464075059188760628) (lf 12953575583) (lf 12953575583)) (node (lf 131407411962059) (lf 7231871349203642138632) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 819749699509993516) (lf 108862791794726) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 8412526031313100505116) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 981890277923356730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 105562444922938) (lf 111063962566726) (lf 10403094675)) (node (lf 16040468655) (lf 8855473069064303984668) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 8634112159970596012096) (lf 62127843434569) (lf 62127843434569)) (node (lf 3490073) (lf 7453205263087864905748) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 125351037157387) (lf 18143888236557) (lf 18143888236557)) (node (lf 103915996881045) (lf 8855419034664868462636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966988961) (lf 131949449314390) (lf 14966988961) (lf 14966988961)) (node (lf 3211591) (lf 8781388851895389683734) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 94567060045848) (lf 891813892027105312) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 119852807815192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557171377) (lf 864791188845625398) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856929895) (lf 999900281473581064) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 819754091852234759) (lf 8191264189316566958122) (lf 385055)) (node (lf 90068884532267570048622602) (lf 85766739279900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 128649974612026) (lf 1663051) (lf 1663051)) (node (lf 3080313) (lf 93467883945996) (lf 3080313) (lf 3080313))) (node (node (lf 10182836931262867980292) (lf 105562444988480) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124835161333678096) (lf 7084369473998944649260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728659) (lf 1026940568519524424) (lf 1728659) (lf 1728659)) (node (lf 3162407) (lf 7453250299084138692628) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638221) (lf 1053968763756265483) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015777091751) (lf 8043600170231632674868) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772475619) (lf 1053968764695822438) (lf 15772475619) (lf 15772475619)) (node (lf 3391835) (lf 891813891356016662) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 131950455947288) (lf 122056528871456) (lf 11074183301)) (node (lf 125905692565667) (lf 1026940568519524376) (lf 125905692565667) (lf 125905692565667)) (node (lf 97322144410151951708749891) (lf 100063611781174) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16175194319) (lf 122054918258696) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695919) (lf 981883684142137396) (lf 909831590682116158) (lf 1695919)) (node (lf 1351106279510458380) (lf 8855301932278463594524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448843) (lf 1053968763756265530) (lf 5436448843) (lf 5436448843)) (node (lf 3293443) (lf 8191264172823892541452) (lf 3293443) (lf 3293443))) (node (node (lf 84023517438318590189256710) (lf 9060401224) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607889) (lf 94566053527596) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087579) (lf 126450683002956) (lf 6376087579) (lf 6376087579)) (node (lf 3211569) (lf 7453367392674450538516) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 1026906483658555416) (lf 6375596055) (lf 6375596055)) (node (lf 12416639157) (lf 8043645206227906461748) (lf 12416639157) (lf 12416639157)) (node (lf 129757741859012) (lf 7674512142180183867400) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457381) (lf 8191264178321450680342) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205138888510980100) (lf 85771235688476) (lf 7453367401470543560740) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 7084324429206577840156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953832472922519257092) (lf 8634058111277509328950) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132507057660081) (lf 6493929530858903093260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 100064618446902) (lf 107764890763326) (lf 14026940557)) (node (lf 8707709974640019669132) (lf 981870486714236956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1080969471202000960) (lf 6375989319) (lf 6375989319)) (node (lf 3326221) (lf 82473304375316) (lf 3326221) (lf 3326221))) (node (node (lf 32437673631771) (lf 9060401228) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388627) (lf 94563771973676) (lf 12282388627) (lf 12282388627)) (node (lf 191321063653404) (lf 1080992560946430028) (lf 191321063653404) (lf 191321063653404)) (node (lf 3522875) (lf 828747003898052630) (lf 3522875) (lf 3522875))) (node (node (lf 18143888220177) (lf 864790088797028376) (lf 18143888220177) (lf 18143888220177)) (node (lf 12684992669) (lf 1035926877187440692) (lf 12684992669) (lf 12684992669)) (node (lf 135805189808295) (lf 6272586614173472079880) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309935) (lf 7453232287984164061210) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 93468823470106) (lf 155653)) (node (lf 10625612834976808796176) (lf 1026919677798285336) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244511) (lf 1026919677798563892) (lf 35738356244511) (lf 35738356244511)) (node (lf 1108016365720617126) (lf 7674539163777948139528) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 1026906486276390940) (lf 122056797306916) (lf 106507)) (node (lf 15503515811) (lf 8486276978811053899804) (lf 15503515811) (lf 15503515811)) (node (lf 43435608825923) (lf 8855464076158700388406) (lf 43435608825923) (lf 43435608825923)) (node (lf 132506990543024) (lf 82472767504396) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14027071633) (lf 1026920777309929483) (lf 111063425695806) (lf 14027071633)) (node (lf 4228259887) (lf 85769960734748) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1053947873035206720) (lf 14966989007) (lf 14966989007)) (node (lf 3293455) (lf 6493947549655459119124) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 126453166161996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 169328347856916) (lf 1080958476085723180) (lf 169328347856916) (lf 169328347856916)) (node (lf 1576312102422429726) (lf 1053962166686400598) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3350935) (lf 6272613643467817746454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3219847) (lf 7453232291282698944544) (lf 1335431)) (node (lf 2886000675) (lf 126450682773528) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 1053941276905127988) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071986469458493610) (lf 7453250292487068925960) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293082253) (lf 94567328743468) (lf 96768432144426) (lf 95118293082253)) (node (lf 101166882275492) (lf 7084369465202851627036) (lf 101166882275492) (lf 101166882275492)) (node (lf 126457193447558) (lf 5771952186) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147479) (lf 7453205258689818394636) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 5771837451) (lf 8191291228506517274698) (lf 14161207443)) (node (lf 16040452263) (lf 6715425585324827770924) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 119852807848008) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293467) (lf 7453223277486374420500) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 1026940571136852058) (lf 18143888187405) (lf 18143888187405)) (node (lf 846777897163456660) (lf 8634112148975479734316) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7181475939) (lf 8634112174264247173210) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 8781397859094644441110) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 9328607256) (lf 7453340377673756033056) (lf 4630618117)) (node (lf 29140078338053) (lf 8053653528) (lf 29140078338053) (lf 29140078338053)) (node (lf 869299194305118368) (lf 8486367065097252634678) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61030076833871) (lf 8191237149027105013768) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302673) (lf 864790088797028363) (lf 882806693846089776) (lf 1302673)) (node (lf 783720904639398026) (lf 1035913683047759900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99739700883462732043010058) (lf 128649974693946) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577716415) (lf 909828289194442764) (lf 16577716415) (lf 16577716415))) (node (node (lf 12147990677) (lf 1026926274868150283) (lf 12147990677) (lf 12147990677)) (node (lf 16174686383) (lf 8412535047308448284716) (lf 16174686383) (lf 16174686383)) (node (lf 14161584277) (lf 1053967664244621384) (lf 14161584277) (lf 14161584277)) (node (lf 3326247) (lf 96766955749396) (lf 3326247) (lf 3326247))) (node (node (lf 846763051944411276) (lf 128652189565034) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015642841255) (lf 98960878813236) (lf 105015642841255) (lf 105015642841255)) (node (lf 8634112179769926238370) (lf 828739306377019400) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342685) (lf 1071957876451164182) (lf 3342685) (lf 3342685)))) (node (node (node (lf 188423) (lf 810733698323546123) (lf 7453250307880231714852) (lf 188423)) (node (lf 12148056197) (lf 1080989262411497496) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 1053942375476985910) (lf 13624729795) (lf 13624729795)) (node (lf 16040911055) (lf 6272559594774731063308) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 1053941275965161483) (lf 13154844740) (lf 3288473613)) (node (lf 130303739125925) (lf 1026906483658915868) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 981890277923422272) (lf 44535388872717) (lf 44535388872717)) (node (lf 3514795) (lf 5682272796012252938260) (lf 3514795) (lf 3514795))) (node (node (lf 100066162565254) (lf 125351037042695) (lf 100066162565254) (lf 100066162565254)) (node (lf 3557187619) (lf 8486367059599694495788) (lf 3557187619) (lf 3557187619)) (node (lf 12765570287405265141786) (lf 1035947767908483148) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424565) (lf 7674755343157132083220) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 810742494416699416) (lf 14966595743) (lf 14966595743)) (node (lf 32439015923739) (lf 98961147363380) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 6493929528659879837704) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 6051252716781923729434) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 909828290133966874) (lf 286731)) (node (lf 10805829789) (lf 98964099989528) (lf 10805829789) (lf 10805829789)) (node (lf 34638576148511) (lf 8412697181293080428596) (lf 34638576148511) (lf 34638576148511)) (node (lf 1630363545429098570) (lf 7231844327605877866504) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 1053928084040663068) (lf 909828290939273254) (lf 1155211)) (node (lf 8486322024707295297670) (lf 6715425576528734748700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151028807) (lf 1035927977907241014) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1035927976698888203) (lf 108864805060676) (lf 1543675923)) (node (lf 7449468971) (lf 8855419025868775440412) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8634058116775067467840) (lf 16040714443) (lf 16040714443)) (node (lf 3227925) (lf 7674539170375017906196) (lf 3227925) (lf 3227925))) (node (node (lf 711654513434574986) (lf 8053686279) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 101716973740181) (lf 1035922479141011500) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967070879) (lf 1053967664244621398) (lf 14967070879) (lf 14967070879)) (node (lf 3473729) (lf 87970996813846) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 98965106622475) (lf 7674611234566125731872) (lf 1597579)) (node (lf 12013838499) (lf 981890277923356696) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 100060658876470) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906726117) (lf 828759097586614280) (lf 15906726117) (lf 15906726117))) (node (node (lf 774698310208405636) (lf 1035922479140667403) (lf 7453340383171314171946) (lf 774698310208405636)) (node (lf 101166882259080) (lf 8043600157037493141532) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 128649974579258) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986667575) (lf 90169349013516) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 126450682773515) (lf 130856782774366) (lf 1220629)) (node (lf 62126769446959) (lf 810742496698466348) (lf 62126769446959) (lf 62126769446959)) (node (lf 131955422773392) (lf 8053686344) (lf 131955422773392) (lf 131955422773392)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 119854821228551) (lf 88521223397525) (lf 88521223397525)) (node (lf 65424633159703) (lf 1053936878858616876) (lf 65424633159703) (lf 65424633159703)) (node (lf 6913024067) (lf 1080983765390327898) (lf 6913024067) (lf 6913024067)) (node (lf 3375437) (lf 8191120063133374562326) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 9060401176) (lf 7453376406470775062560) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 126450682920984) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1597507) (lf 100060658991158) (lf 1597507) (lf 1597507)) (node (lf 13503521126143398363182) (lf 8191246156226359771144) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433739) (lf 98961147199495) (lf 12349472816) (lf 1433739)) (node (lf 1053937981793255562) (lf 864776895194464284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 1053962166686400570) (lf 129207314800843) (lf 129207314800843)) (node (lf 16510599358) (lf 104463000387596) (lf 16510599358) (lf 16510599358))) (node (node (lf 30238247673875) (lf 1053947875249963072) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686381) (lf 819749698234925100) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 1080990361923141704) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260715) (lf 936849887495585812) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 819740897712504856) (lf 2214846487) (lf 2214846487)) (node (lf 7010591510958326464662) (lf 1026919677798334516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 195719848542244) (lf 5682263782215928414216) (lf 195719848542244) (lf 195719848542244)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 85771235573788) (lf 96768029491236) (lf 1237127)) (node (lf 125906229502117) (lf 126451891093528) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235375299) (lf 1026920777310191670) (lf 15235375299) (lf 15235375299)) (node (lf 62129856716849) (lf 7453151215494289850380) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 98964099989515) (lf 936859785516154954) (lf 5435957257)) (node (lf 130304007577741) (lf 85769960620060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1080969471201968192) (lf 1695823) (lf 1695823)) (node (lf 3211529) (lf 6493929535256949604372) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 126452897726536) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691405331) (lf 94563100852268) (lf 3691405331) (lf 3691405331)) (node (lf 122060489244874) (lf 1035953265466703948) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408183) (lf 114359142055956) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 981879282806915096) (lf 12819095703) (lf 12819095703)) (node (lf 1414162721943142426) (lf 1035926877187407924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012121219142) (lf 7453160220494521352200) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441003) (lf 7010483408616565243930) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 7453376403172240179226) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 1026920777309929496) (lf 12953329821) (lf 12953329821)) (node (lf 11732412989545260630046) (lf 981883682867068980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407546245347) (lf 7453223270889304653832) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1155085) (lf 810742500255236140) (lf 7453340380972290916390) (lf 1155085)) (node (lf 12416589991) (lf 810733699934355484) (lf 12416589991) (lf 12416589991)) (node (lf 56630687883331) (lf 105557948629050) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 7453178237092054122508) (lf 2023635) (lf 2023635))) (node (node (lf 3422740499) (lf 100064618807350) (lf 130855037943876) (lf 3422740499)) (node (lf 11879702699) (lf 8855464061865049227292) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 8634103152771341254720) (lf 1712209) (lf 1712209)) (node (lf 3277079) (lf 6272613642368306118676) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 119855827861590) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916265447589) (lf 8412697176895033917484) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070879) (lf 126451891093590) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 7453223278585886048278) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 9329115143) (lf 8781442900588476366880) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 1080969471201902616) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389105) (lf 1035927976698921014) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676909) (lf 891813890416492552) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 1080958476085461003) (lf 7453376411968333201450) (lf 253969)) (node (lf 58827831877675) (lf 8855256896282189807644) (lf 58827831877675) (lf 58827831877675)) (node (lf 1477220814650114056) (lf 119852807847994) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 25233924214) (lf 828755799320117260) (lf 25233924214) (lf 25233924214))) (node (node (lf 29138736029701) (lf 131948912001035) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446929) (lf 8633886968994110799916) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151123) (lf 128649974693960) (lf 5839151123) (lf 5839151123)) (node (lf 3195173) (lf 6494019607249497178132) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 1053967664244621323) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015777091763) (lf 819754093060210740) (lf 105015777091763) (lf 105015777091763)) (node (lf 15772459235) (lf 1053967665184194660) (lf 15772459235) (lf 15772459235)) (node (lf 3359063) (lf 96767089967126) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 125353654517784) (lf 8191264183819008819232) (lf 10000375941)) (node (lf 12148056227) (lf 119852807929880) (lf 12148056227) (lf 12148056227)) (node (lf 5033746499) (lf 1035927976699035702) (lf 5033746499) (lf 5033746499)) (node (lf 132507192090799) (lf 111059801817096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 98965106901044) (lf 108863462883376) (lf 1695879)) (node (lf 24741897609229) (lf 8412580074508629049372) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398212746) (lf 1053967664244621370) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 3187075) (lf 7453376395475658784780) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 9060319304) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460881) (lf 981879282807029804) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248573974) (lf 131949449314376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3457325) (lf 7453340371076686266388) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 85767007469592) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651826838) (lf 864790089333997620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130307497681061) (lf 7010429355525432049672) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375461) (lf 7674737329858134196246) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13745036271621) (lf 85766739034119) (lf 1071957877390688292) (lf 13745036271621)) (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 100063611895862) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192107217) (lf 5682272791614206427148) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940489) (lf 100064886734902) (lf 14899675230) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 1053928081825824796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 1026926274868248640) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 7453160227091591118868) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685128) (lf 131950724382792) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12148170915) (lf 1035922479140896812) (lf 12148170915) (lf 12148170915)) (node (lf 745549) (lf 1053968763756265548) (lf 745549) (lf 745549)) (node (lf 3391803) (lf 6125012669280108625942) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 1080958476085461016) (lf 1318945) (lf 1318945)) (node (lf 12953559197) (lf 98961818484788) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526567) (lf 8781325793804024987656) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211631) (lf 6493992588950267789338) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 111061009776666) (lf 1335429)) (node (lf 2617548835) (lf 4832313368) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 8634112153373526245428) (lf 12819292335) (lf 12819292335)) (node (lf 131407411962027) (lf 7453232278088559411208) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000833945388945089052676) (lf 94561892663307) (lf 7674755353052736733222) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 8486313007608072929308) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 1035933474257109050) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 6272613637970259607564) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 9060286522) (lf 8191291226307494019142) (lf 12013707411)) (node (lf 11745452199) (lf 1035913684256079900) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1035933475465379904) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162395) (lf 87970862596116) (lf 3162395) (lf 3162395))) (node (node (lf 2214830107) (lf 126450683002891) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 981879284820557868) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1712289) (lf 8486529214475047567450) (lf 1712289) (lf 1712289)) (node (lf 3227975) (lf 828753600967917590) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 94567328481304) (lf 909828290536620064) (lf 2483101701)) (node (lf 1351717) (lf 125351037042712) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 864791189114060854) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856929871) (lf 12349145096) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647215) (lf 819754091852234763) (lf 111062083518506) (lf 647215)) (node (lf 90068884532267569981440010) (lf 85767007715356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081294923) (lf 131948912148538) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941693) (lf 7453277316283856453644) (lf 1941693) (lf 1941693))) (node (node (lf 99516339626131) (lf 105562445021248) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 819749695013699628) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1035947767908483144) (lf 14698569923) (lf 14698569923)) (node (lf 3211559) (lf 7674611227969055965204) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 1080990361923141643) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015777091735) (lf 8412535051706494795828) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 1080990362460094566) (lf 15504007363) (lf 15504007363)) (node (lf 3473755) (lf 909828289865531414) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 9060679704) (lf 7453232293481722200100) (lf 13221666949)) (node (lf 125906229436579) (lf 1053962166686400536) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 100061330112566) (lf 13356277955) (lf 13356277955)) (node (lf 16175194287) (lf 130851011411976) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842271574581133446) (lf 1026919677798285323) (lf 12752191550) (lf 7600842271574581133446)) (node (lf 1351104630041640972) (lf 864776898415689756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 126451891093562) (lf 44535388921869) (lf 44535388921869)) (node (lf 3318163) (lf 111060070252556) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 5771952139) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 864785691287486508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586635) (lf 128649974693964) (lf 6107586635) (lf 6107586635)) (node (lf 3244337) (lf 7453376399873705295892) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 1035913683047514136) (lf 6375858207) (lf 6375858207)) (node (lf 12953526455) (lf 8412580087702768582708) (lf 12953526455) (lf 12953526455)) (node (lf 129757741858980) (lf 8191020976244990836744) (lf 129757741858980) (lf 129757741858980)) (node (lf 3506533) (lf 111060741341206) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205143286557491204) (lf 85771235721244) (lf 7453376408669798318116) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 774704902646890524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940559313576148996) (lf 8855419040162426601526) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507124990160) (lf 828744804203675660) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10805715081) (lf 100064886882358) (lf 7453376422963449479230) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 1026906483659030556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 105561169952832) (lf 7449731143) (lf 7449731143)) (node (lf 3162383) (lf 8781325800401094754324) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 9328836684) (lf 50031738724379) (lf 50031738724379)) (node (lf 819754100241744018) (lf 981879282807177260) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1826911) (lf 128650914381900) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 7010456384819777716246) (lf 3211583) (lf 3211583))) (node (node (lf 35736342732825) (lf 98960878764056) (lf 35736342732825) (lf 35736342732825)) (node (lf 864795044384964764) (lf 1053941275965358132) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1108016365720846534) (lf 828747002958528520) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342703) (lf 6494019610548032061466) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7453277323980437848090) (lf 286725)) (node (lf 10625612834976808763408) (lf 1035926877187244056) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356211759) (lf 1035926877187522612) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870067985174806694) (lf 8191047997842755108872) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 1035913683047514123) (lf 7453250308979743342630) (lf 221195)) (node (lf 12282355879) (lf 8633850931400998748188) (lf 12282355879) (lf 12282355879)) (node (lf 47833655337027) (lf 1026920778652483638) (lf 47833655337027) (lf 47833655337027)) (node (lf 974947) (lf 5903651734897633214476) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 1026920779927552054) (lf 8781560010671462629438) (lf 14027202705)) (node (lf 7449485359) (lf 8412697168098940895260) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1080969471202082880) (lf 16040730831) (lf 16040730831)) (node (lf 3326223) (lf 7010456383720266088468) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 128649974611979) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387137825643986964) (lf 94566053675052) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576312102153994270) (lf 1080983764853276758) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3375425) (lf 828750302432985110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3416479) (lf 91270202834976) (lf 1597575)) (node (lf 3422871587) (lf 128649974464536) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028272) (lf 1080962874669400116) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062978719843958954) (lf 7674611221371986198536) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293049477) (lf 94567060389932) (lf 891813892698193962) (lf 95118293049477)) (node (lf 96768164659336) (lf 819740898920677404) (lf 96768164659336) (lf 96768164659336)) (node (lf 126457663250566) (lf 119852807815226) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121147447) (lf 87970325725196) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 9328836666) (lf 114362765934666) (lf 12013756563)) (node (lf 16040583343) (lf 7084360466799689891884) (lf 16040583343) (lf 16040583343)) (node (lf 12396716465226540220432) (lf 125351037075528) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3178785) (lf 7674584206371291693076) (lf 3178785) (lf 3178785))) (node (node (lf 2214830101) (lf 1035947767908483083) (lf 2214830101) (lf 2214830101)) (node (lf 1499191) (lf 8855473077860397006892) (lf 1499191) (lf 1499191)) (node (lf 6778806339) (lf 1035947769116541018) (lf 6778806339) (lf 6778806339)) (node (lf 3490121) (lf 6494019608349008805910) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 9060286488) (lf 104464342564896) (lf 2483200005)) (node (lf 55528894341157) (lf 5771984920) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305052832) (lf 8633941017687197483062) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61030076833839) (lf 107761266884616) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433745) (lf 98965106786356) (lf 891813893100847152) (lf 1433745)) (node (lf 8633859947400709554314) (lf 1053928081825677340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 131948912230458) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040845503) (lf 936849886958714892) (lf 16040845503) (lf 16040845503))) (node (node (lf 12147925125) (lf 1035933474257109003) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607919) (lf 8486322023603420708908) (lf 132504104607919) (lf 132504104607919)) (node (lf 1613973) (lf 1080989262411497544) (lf 1613973) (lf 1613973)) (node (lf 3162411) (lf 855785094202769428) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413179532) (lf 131950724448368) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015642841239) (lf 98961147248692) (lf 105015642841239) (lf 105015642841239)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (node (lf 3162463) (lf 7453340372176197894166) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 93469494558756) (lf 319495)) (node (lf 15369412773) (lf 125352379449368) (lf 15369412773) (lf 15369412773)) (node (lf 14161600707) (lf 1080963973643862070) (lf 14161600707) (lf 14161600707)) (node (lf 16040911023) (lf 6493920523659648335884) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 1053941278180196404) (lf 909835988728627270) (lf 5435957261)) (node (lf 130303739125901) (lf 1035913683047874588) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448781) (lf 1026926274868215872) (lf 5436448781) (lf 5436448781)) (node (lf 3547567) (lf 5903633724897170210836) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 125353386082376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187603) (lf 8633941012189639344172) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 1053962166686400588) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 8191264177221939052564) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 819749693805658136) (lf 10671579287) (lf 10671579287)) (node (lf 1414164371814629418) (lf 98961818452020) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 56631493189671) (lf 828744803935240200) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539303) (lf 6272613645666841002010) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 12349292570) (lf 286739)) (node (lf 12953329823) (lf 100059450884120) (lf 12953329823) (lf 12953329823)) (node (lf 96111964126363120197550110) (lf 8486484157588052852788) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1630363545429098538) (lf 7453205256490795139080) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 85770967646236) (lf 936849888703545382) (lf 1269899)) (node (lf 11879637157) (lf 810733698726395932) (lf 11879637157) (lf 11879637157)) (node (lf 56630687899719) (lf 8855491097756464660534) (lf 56630687899719) (lf 56630687899719)) (node (lf 679987) (lf 6493947545257412608012) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 1053942377423388726) (lf 111063828348996) (lf 1812111379)) (node (lf 4228243495) (lf 981870488727535644) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8855419045659984740416) (lf 14966972615) (lf 14966972615)) (node (lf 3277077) (lf 84672327663636) (lf 3277077) (lf 3277077))) (node (node (lf 8043492070650799079562) (lf 9060679756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103915996995749) (lf 1053936877918928940) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827023) (lf 1080989262411497558) (lf 1827023) (lf 1827023)) (node (lf 3522881) (lf 6272631657866327261206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 9060286475) (lf 93469226123296) (lf 1335443)) (node (lf 15235063971) (lf 1026926274868150296) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421881) (lf 100061329965110) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906726061) (lf 7453277314084833198088) (lf 15906726061) (lf 15906726061))) (node (node (lf 774704907479523466) (lf 1035922481624170540) (lf 104465013653546) (lf 774704907479523466)) (node (lf 1400875) (lf 8412535038512355262492) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 131948912115770) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023655) (lf 7453232280287582666764) (lf 2023655) (lf 2023655))) (node (node (lf 29138736029715) (lf 126453166161978) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605713) (lf 8043591158634331406380) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 119852807929928) (lf 1728595) (lf 1728595)) (node (lf 3293473) (lf 7305658332095684329492) (lf 3293473) (lf 3293473))) (node (node (lf 103914654638235) (lf 119854821228555) (lf 103914654638235) (lf 103914654638235)) (node (lf 11437512784544503578662) (lf 1080958476622889004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459523) (lf 8855473108646722584676) (lf 7181459523) (lf 7181459523)) (node (lf 3391821) (lf 93468555034646) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 119855827861528) (lf 7674737335355692335136) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 128649974611992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4765294659) (lf 100061330079798) (lf 4765294659) (lf 4765294659)) (node (lf 13503516619794991923246) (lf 108860778528776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 98961147199499) (lf 7453340386469849055280) (lf 1695883)) (node (lf 1417261) (lf 864776895462899740) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 1080983764853276730) (lf 129207314768067) (lf 129207314768067)) (node (lf 15973728446) (lf 7453367388276404027404) (lf 15973728446) (lf 15973728446))) (node (node (lf 47830433718291) (lf 1080969471201902599) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751766673) (lf 94562832302124) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672326) (lf 126451891093576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3309867) (lf 12349243412) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 85765799510040) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925158) (lf 1035926877187293236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1603336999258325028) (lf 5903624711100845686792) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342687) (lf 7674728322658879438870) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 864776894657298439) (lf 891813892295540772) (lf 1368199)) (node (lf 125905692565637) (lf 1080992560946429976) (lf 125905692565637) (lf 125905692565637)) (node (lf 8338874188302428700867) (lf 1035927976699150390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 202317723713616) (lf 7674512144379207122956) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3288604689) (lf 98965375615028) (lf 999910180299456586) (lf 3288604689)) (node (lf 103915460010125) (lf 85767678951452) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 105561169920064) (lf 5436465223) (lf 5436465223)) (node (lf 3227913) (lf 828744804740546580) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 128651921014856) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840803) (lf 94563771940908) (lf 3959840803) (lf 3959840803)) (node (lf 122060489244826) (lf 1053967664244621388) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424567) (lf 8781587009179482718228) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 1026915279751708696) (lf 14966579351) (lf 14966579351)) (node (lf 11584834533905444192282) (lf 1053941275965325364) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13208400242012121219110) (lf 7674521149379438624776) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457387) (lf 7453205266386399789082) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 108861986488346) (lf 1106053)) (node (lf 12953329809) (lf 1035927976698888216) (lf 12953329809) (lf 12953329809)) (node (lf 12953575607) (lf 8486529193584326639668) (lf 12953575607) (lf 12953575607)) (node (lf 131407546245323) (lf 90169080578056) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 42333143965709) (lf 819749693805658119) (lf 104464745218086) (lf 42333143965709)) (node (lf 11879637129) (lf 810733700605444124) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 105558217064506) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 7674539165976971395084) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 100064887242806) (lf 7674755370644922777670) (lf 5570224147)) (node (lf 11879702695) (lf 1026906485001322524) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 8855464081656258527296) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293463) (lf 828750302298767380) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 119856096297046) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 8486484153190006341676) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827025) (lf 1080992560946430038) (lf 1827025) (lf 1827025)) (node (lf 3195205) (lf 7674584207470803320854) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 85770966892568) (lf 855785095008075808) (lf 1089541)) (node (lf 12013887651) (lf 5100863512) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389089) (lf 1053942375476838454) (lf 106115691389089) (lf 106115691389089)) (node (lf 1080994218402152620) (lf 909828288926007304) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 385041) (lf 94567060668460) (lf 108863060230186) (lf 385041)) (node (lf 90067113590792198824411146) (lf 819740902141902876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1477224663142154248) (lf 125351037075514) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 25233924214) (lf 7231889365801174908940) (lf 25233924214) (lf 25233924214))) (node (node (lf 83417800140907063963435012) (lf 9329115194) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 8855247897879028072492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794259) (lf 131948912230472) (lf 1794259) (lf 1794259)) (node (lf 3227941) (lf 828755799856988180) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 1080989262411497483) (lf 88521223348365) (lf 88521223348365)) (node (lf 101717107957927) (lf 819754093328646196) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789635) (lf 1080989262948466788) (lf 15369789635) (lf 15369789635)) (node (lf 3408215) (lf 855785094336987158) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 126452897726488) (lf 111061412429856) (lf 11074117765)) (node (lf 15369281699) (lf 125351037157400) (lf 15369281699) (lf 15369281699)) (node (lf 5570617411) (lf 1053942375476953142) (lf 5570617411) (lf 5570617411)) (node (lf 16175194343) (lf 8781559980984648679432) (lf 16175194343) (lf 16175194343))) (node (node (lf 1433759) (lf 98961818288139) (lf 111062486171696) (lf 1433759)) (node (lf 26941055082509) (lf 8486367050803601473564) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173196812426) (lf 1080989262411497530) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 3195139) (lf 108861046964236) (lf 3195139) (lf 3195139))) (node (node (lf 47832446984211) (lf 9328754760) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174817457) (lf 1053936877918699564) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 119852807929932) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 7674701299961603538964) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 85767678558232) (lf 6375596059) (lf 6375596059)) (node (lf 9076653868811560468630) (lf 864790089602433076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125909316706469) (lf 7305577260705321746440) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391845) (lf 108861718052886) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40133852274697) (lf 85770967253020) (lf 7453340379872779288612) (lf 40133852274697)) (node (lf 30239724199971) (lf 6715389547731715719196) (lf 30239724199971) (lf 30239724199971)) (node (lf 55530505183301) (lf 8412697182392592056374) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192107185) (lf 6051207673089068548108) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805715085) (lf 100064618414134) (lf 15973417070) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 1080949679992700956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1035933474257207360) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 7674521155976508391444) (lf 3195149) (lf 3195149))) (node (node (lf 1261025489527668744) (lf 9060679752) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12148170899) (lf 1053936877918814252) (lf 12148170899) (lf 12148170899)) (node (lf 745501) (lf 1080990361923141708) (lf 745501) (lf 745501)) (node (lf 3440955) (lf 6272586621870053474326) (lf 3440955) (lf 3440955))) (node (node (lf 18144022470681) (lf 819754091852234776) (lf 18144022470681) (lf 18144022470681)) (node (lf 12685058221) (lf 981883680853688372) (lf 12685058221) (lf 12685058221)) (node (lf 135805726941351) (lf 5903651732698609958920) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244399) (lf 7453223280784909303834) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 8781559990880253329434) (lf 1597573)) (node (lf 2885984291) (lf 5100748824) (lf 2885984291) (lf 2885984291)) (node (lf 12819292319) (lf 8855473082258443518004) (lf 12819292319) (lf 12819292319)) (node (lf 131407411765419) (lf 7674593206973476683784) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 94567328596012) (lf 8191264187117543702566) (lf 81000834017446539126980612)) (node (lf 12416491657) (lf 8633886960198017777692) (lf 12416491657) (lf 12416491657)) (node (lf 127007486173379) (lf 1080969471201902650) (lf 127007486173379) (lf 127007486173379)) (node (lf 135255098540210) (lf 828750301761896460) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161191059) (lf 9328721978) (lf 114362497499206) (lf 14161191059)) (node (lf 12819226795) (lf 8855491083462813499420) (lf 12819226795) (lf 12819226795)) (node (lf 44535388905489) (lf 1053947873974894656) (lf 44535388905489) (lf 44535388905489)) (node (lf 3195163) (lf 8781370836397368541204) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 126453166162006) (lf 15944730714125) (lf 15944730714125)) (node (lf 846777897163571348) (lf 8486529189186280128556) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14899871904) (lf 8634103167064992415834) (lf 14899871904) (lf 14899871904)) (node (lf 3260743) (lf 7305658333195195957270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 98965375057944) (lf 936849888300892192) (lf 4630585349)) (node (lf 29140078338083) (lf 126450682888216) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557105825) (lf 864791189785149494) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856929839) (lf 7453340364479616499720) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81605370723245044590002182) (lf 819754097556504628) (lf 8781559999676346351658) (lf 81605370723245044590002182)) (node (lf 96218878664867) (lf 85767678803996) (lf 96218878664867) (lf 96218878664867)) (node (lf 58829174317131) (lf 8053686330) (lf 58829174317131) (lf 58829174317131)) (node (lf 1933500) (lf 96766418878476) (lf 1933500) (lf 1933500))) (node (node (lf 10537312403) (lf 105562445103168) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783085) (lf 819749695282135084) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1053962166686400584) (lf 14698569875) (lf 14698569875)) (node (lf 3227943) (lf 828759098391920660) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 126451891093515) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 135802505339063) (lf 8486322028001467220020) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 936849887629803542) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 9329115160) (lf 7674593222366639472676) (lf 13221798021)) (node (lf 12148121765) (lf 119854821228568) (lf 12148121765) (lf 12148121765)) (node (lf 13624713411) (lf 981884780365316150) (lf 13624713411) (lf 13624713411)) (node (lf 16040943847) (lf 5534689831825006821388) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187857) (lf 1026919680415924276) (lf 891820490707484740) (lf 1187857)) (node (lf 1351106279510409228) (lf 85767007830044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5167996997) (lf 131949449314362) (lf 5167996997) (lf 5167996997)) (node (lf 3326211) (lf 8781559983183671934988) (lf 3326211) (lf 3326211))) (node (node (lf 819742003734659206) (lf 9328836680) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466419) (lf 864785691555921964) (lf 1466419) (lf 1466419)) (node (lf 6107586587) (lf 131948912230476) (lf 6107586587) (lf 6107586587)) (node (lf 3309873) (lf 7674737328758622568468) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 1053928081825431576) (lf 10805829787) (lf 10805829787)) (node (lf 12953526453) (lf 8486367063997741006900) (lf 12953526453) (lf 12953526453)) (node (lf 125909249589412) (lf 81372987424776) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539301) (lf 8781559988681230073878) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9740205143287027277830) (lf 85771235803164) (lf 108862657576996) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 774704902915325980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369543875) (lf 981884782378696758) (lf 15369543875) (lf 15369543875)) (node (lf 132507124990128) (lf 7231799293808627335180) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456905) (lf 100064618528822) (lf 108864402407486) (lf 11879456905)) (node (lf 1433647) (lf 1035913683047989276) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 981890277923536960) (lf 7449862223) (lf 7449862223)) (node (lf 3211535) (lf 6051225691885624573972) (lf 3211535) (lf 3211535))) (node (node (lf 32437673615379) (lf 119856096297036) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482805) (lf 1026915279751970860) (lf 1482805) (lf 1482805)) (node (lf 52232909938767) (lf 131949449314380) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244351) (lf 7453178242589612261398) (lf 3244351) (lf 3244351))) (node (node (lf 35736342700049) (lf 98961147199512) (lf 35736342700049) (lf 35736342700049)) (node (lf 1564735) (lf 1080962874132234292) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 7010456377123196321800) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375473) (lf 828755800259641370) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 548869) (lf 3539313) (lf 96767358402586) (lf 548869)) (node (lf 10625612834976674545680) (lf 1053941275965161496) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 35738356211743) (lf 1053941275965440052) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925227) (lf 84671522357256) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 1035913685531148316) (lf 7453277330577507614758) (lf 352267)) (node (lf 15503581351) (lf 8855211860285916020764) (lf 15503581351) (lf 15503581351)) (node (lf 56629748359235) (lf 8634112154473037873206) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 6051225687487578062860) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 1035927976698888199) (lf 114361960628286) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 8486484144393913319452) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 8412697187890150195264) (lf 13893198023) (lf 13893198023)) (node (lf 3178773) (lf 7305604288900155785236) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 128652189450316) (lf 120407194837147) (lf 120407194837147)) (node (lf 169328347742228) (lf 981879282807259180) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967070927) (lf 119854821228630) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 7010483406417541988374) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3383707) (lf 6494019613846566944800) (lf 1204363)) (node (lf 11208532131) (lf 105557948629016) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028256) (lf 864791188308705334) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071985919098699946) (lf 8191120055436793167880) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6346382602072256233604) (lf 94567328825388) (lf 909828291207708714) (lf 6346382602072256233604)) (node (lf 101166211170440) (lf 819740899189112860) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035941177349128326) (lf 125351037042746) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798679) (lf 7010501415318493364236) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 119852807700491) (lf 122059347443786) (lf 14161240211)) (node (lf 1450033) (lf 810742495758942252) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 128649974612040) (lf 16174948559) (lf 16174948559)) (node (lf 3211553) (lf 8781388850795878055956) (lf 3211553) (lf 3211553))) (node (node (lf 2214830093) (lf 1035947770391609434) (lf 2214830093) (lf 2214830093)) (node (lf 30239992635415) (lf 1035922480349102124) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778806307) (lf 8855491117547673960538) (lf 6778806307) (lf 6778806307)) (node (lf 3162443) (lf 828755799991205910) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 9328721944) (lf 7453367399271520305184) (lf 4630683653)) (node (lf 55528357404677) (lf 119852807847960) (lf 55528357404677) (lf 55528357404677)) (node (lf 869299194036617376) (lf 8855301946572114755638) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 110620845065368920025317422) (lf 8781532959386884407304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 98960878764043) (lf 909828291610361904) (lf 1695889)) (node (lf 1053937981860438154) (lf 1080949679992553500) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410416439491) (lf 1026940568519524410) (lf 120410416439491) (lf 120410416439491)) (node (lf 16510730462) (lf 12349177868) (lf 16510730462) (lf 16510730462))) (node (node (lf 810733704834072708) (lf 1053947873035026439) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953460909) (lf 8633895976193365557292) (lf 12953460909) (lf 12953460909)) (node (lf 14094467220) (lf 125352379449416) (lf 14094467220) (lf 14094467220)) (node (lf 3195179) (lf 891813891221798932) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 774704900767711256) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 98961818337332) (lf 105015642742935) (lf 105015642742935)) (node (lf 55531981545509) (lf 76974940848136) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211615) (lf 8191210135125922136086) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 819740903148535836) (lf 7010555471708161441828) (lf 581639)) (node (lf 15369281669) (lf 1053968763756265496) (lf 15369281669) (lf 15369281669)) (node (lf 15235342531) (lf 100063611813942) (lf 15235342531) (lf 15235342531)) (node (lf 8855513644349823500462) (lf 828743704692031500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731785) (lf 1080962874132037643) (lf 936857586492899398) (lf 2214731785)) (node (lf 97318390243469) (lf 1053928081825792028) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 1035933474257174592) (lf 5167947789) (lf 5167947789)) (node (lf 3383707) (lf 6124994653782087483412) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 125351037042699) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 8855301941074556616748) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1080983764853276748) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522869) (lf 111060607123476) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 94562832187416) (lf 12819095707) (lf 12819095707)) (node (lf 1414164371814629402) (lf 981883680853655604) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808136231) (lf 7010438362724686807048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 6493974574551758274586) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 7453340374375221149722) (lf 548883)) (node (lf 106113677893777) (lf 100060390408216) (lf 106113677893777) (lf 106113677893777)) (node (lf 11732417495893935505438) (lf 8634058110177997701172) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1630363545428901930) (lf 87970057289736) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1400971) (lf 85771236081692) (lf 999900283486847014) (lf 1400971)) (node (lf 12416508069) (lf 7084360458003596869660) (lf 12416508069) (lf 12416508069)) (node (lf 47834057990211) (lf 1053942376416755766) (lf 47834057990211) (lf 47834057990211)) (node (lf 1666396739890462770) (lf 828747003226963980) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422724115) (lf 1053942377691824182) (lf 114362363281476) (lf 3422724115)) (node (lf 7449468967) (lf 8486529180390187106332) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 981890279936835648) (lf 16040714439) (lf 16040714439)) (node (lf 3162391) (lf 8781343814799604269076) (lf 3162391) (lf 3162391))) (node (node (lf 981871590655615114) (lf 8053686283) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 103915996995733) (lf 1080958476085805100) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826975) (lf 1053968763756265558) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 9328754695) (lf 7453277327278972731424) (lf 1597587)) (node (lf 11476983971) (lf 1035933474257109016) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 981884780365168694) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175177957) (lf 96766150443016) (lf 16175177957) (lf 16175177957))) (node (node (lf 774704907278172292) (lf 1053936877918584843) (lf 7453367404769078444074) (lf 774704907278172292)) (node (lf 25841543503907) (lf 8486322014807327686684) (lf 25841543503907) (lf 25841543503907)) (node (lf 44535120437257) (lf 8053653562) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023607) (lf 91268860657676) (lf 2023607) (lf 2023607))) (node (node (lf 29139004465171) (lf 128649974464523) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446957) (lf 8412526040109193527340) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 125351037157448) (lf 6107619411) (lf 6107619411)) (node (lf 3326241) (lf 7453232284685629177876) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 119856096542810) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512784544503578646) (lf 819754092120686644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 106993846205060452603936802) (lf 1035953266674679908) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178833) (lf 828759098526138390) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 119856096296984) (lf 108862389141536) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 131948912148504) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5033730115) (lf 981884780365283382) (lf 5033730115) (lf 5033730115)) (node (lf 132507192090855) (lf 7674755336560062316552) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302663) (lf 98965375254580) (lf 104465416306736) (lf 1302663)) (node (lf 26941055131685) (lf 864776896133988380) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982089117834) (lf 119854821228602) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135255903944894) (lf 107761535320076) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 30238650343447) (lf 1080969471201902603) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 94563100737580) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 1080992560946430024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3391789) (lf 1071957876316946452) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 864776894657298456) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925142) (lf 1053941275965210676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848296484) (lf 6493920521460625080328) (lf 195719848296484) (lf 195719848296484)) (node (lf 3514795) (lf 107762206408726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 864776894657298443) (lf 909828290805055524) (lf 1630343)) (node (lf 125906229436549) (lf 128650914381848) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 1053942375477067830) (lf 1613893) (lf 1613893)) (node (lf 202317723713584) (lf 81373255860236) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436088337) (lf 100059450884103) (lf 13557497930) (lf 5436088337)) (node (lf 130303739076749) (lf 1026906483658948636) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 105558888251456) (lf 6376005711) (lf 6376005711)) (node (lf 3260681) (lf 7010438369321756573716) (lf 3260681) (lf 3260681))) (node (node (lf 1261025489527685140) (lf 128649974579211) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3959840787) (lf 981879282807144492) (lf 3959840787) (lf 3959840787)) (node (lf 122060489179290) (lf 1080989262411497548) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522871) (lf 122055723565076) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 1035922479140667416) (lf 14966841503) (lf 14966841503)) (node (lf 12953559221) (lf 1080962874132201524) (lf 12953559221) (lf 12953559221)) (node (lf 13208400238163494748198) (lf 8191029983444245594120) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539307) (lf 87971265249306) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 7674755346455666966554) (lf 1138821)) (node (lf 864779649745649808) (lf 1053942375476805656) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575599) (lf 8634103146174271488052) (lf 12953575599) (lf 12953575599)) (node (lf 130307900137643) (lf 828753600028393480) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 42334217805837) (lf 819749693805658123) (lf 107763280150566) (lf 42334217805837)) (node (lf 12416508041) (lf 8043591149838238384156) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 105558888153146) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 84671790792716) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 105557411708939) (lf 8191264204709729747014) (lf 10134659219)) (node (lf 12819243183) (lf 8634112140179386712092) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434573) (lf 1026926276210622528) (lf 62127843434573) (lf 62127843434573)) (node (lf 3408153) (lf 7010483405318030360596) (lf 3408153) (lf 3408153))) (node (node (lf 18143888236565) (lf 125353386082390) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716973625493) (lf 8634058105779951190060) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826977) (lf 128650914381910) (lf 1826977) (lf 1826977)) (node (lf 3162439) (lf 90170020102166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 85771235328024) (lf 882806692772347936) (lf 872488965)) (node (lf 15235113123) (lf 5771952152) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 1080963973643714614) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 94567329103916) (lf 7674755355251759988778) (lf 647185)) (node (lf 90068884478223274941366282) (lf 864776894657544220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1477224663142137864) (lf 126450682921018) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 25233924214) (lf 7453250294686092181516) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182728842672787832836) (lf 105562176553024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124826914795126800) (lf 819749694074175532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728707) (lf 8053768264) (lf 1728707) (lf 1728707)) (node (lf 3309861) (lf 7010528441314304147476) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638229) (lf 125353654681700) (lf 103914654638229) (lf 103914654638229)) (node (lf 101717107957911) (lf 819754093999734836) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369789603) (lf 8855491124144743727206) (lf 15369789603) (lf 15369789603)) (node (lf 3424599) (lf 882806692101259286) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 128652189450264) (lf 8781559994178788212768) (lf 13221601413)) (node (lf 99517413499043) (lf 128649974693912) (lf 99517413499043) (lf 99517413499043)) (node (lf 6644359235) (lf 1080963973643829302) (lf 6644359235) (lf 6644359235)) (node (lf 132507192058031) (lf 114358336749576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 98965375336500) (lf 891817192172601406) (lf 1695903)) (node (lf 1351106279510458404) (lf 8633941003393546321948) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 125352379449402) (lf 44535388921925) (lf 44535388921925)) (node (lf 3227907) (lf 7674755338759085572108) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 5771952135) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 1080958476085575724) (lf 16174686353) (lf 16174686353)) (node (lf 6376087635) (lf 125351037157452) (lf 6376087635) (lf 6376087635)) (node (lf 3178801) (lf 104463537258516) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 981870486713761816) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719541) (lf 864790090273521716) (lf 106115288719541) (lf 106115288719541)) (node (lf 130307497435301) (lf 7453151213295266594824) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424613) (lf 7674755344256643710998) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9739988966106397196292) (lf 85766739034123) (lf 104464611000356) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 774704901707366428) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530236715013) (lf 8486484158687564480566) (lf 55530236715013) (lf 55530236715013)) (node (lf 132507191877809) (lf 6272568601973985820684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 100064886849590) (lf 7453367415764194721854) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 85769960652828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1053947873035124800) (lf 7449731147) (lf 7449731147)) (node (lf 3293453) (lf 8191029990041315360788) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 9329115208) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 94566053642284) (lf 12282388643) (lf 12282388643)) (node (lf 630813) (lf 126451891093580) (lf 630813) (lf 630813)) (node (lf 3473723) (lf 6493947550754970746902) (lf 3473723) (lf 3473723))) (node (node (lf 35736342749209) (lf 98959939239960) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058205) (lf 1026919677798481972) (lf 12685058205) (lf 12685058205)) (node (lf 131407143297191) (lf 6125012661583527231496) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 6272640667264605274138) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 7453223284083444187168) (lf 1138823)) (node (lf 3422855203) (lf 119852807700504) (lf 3422855203) (lf 3422855203)) (node (lf 864796144030826654) (lf 1035926878395613236) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1071986469458690250) (lf 91268592222216) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000834017453136398098442) (lf 864785695783780396) (lf 111061815083046) (lf 81000834017453136398098442)) (node (lf 12416589961) (lf 8855247889082935050268) (lf 12416589961) (lf 12416589961)) (node (lf 113263053914246) (lf 105561169854522) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023543) (lf 7010483400919983849484) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 5100748807) (lf 122059079008326) (lf 10403111059)) (node (lf 16040452267) (lf 1053928082765594652) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 1080969471739166784) (lf 62127843385361) (lf 62127843385361)) (node (lf 3244315) (lf 6272631656766815633428) (lf 3244315) (lf 3244315))) (node (node (lf 1946378261) (lf 9060679766) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 8634103141776224976940) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1859683) (lf 8855464095949909688410) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 7453232285785140805654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 100064618266648) (lf 999900283084193824) (lf 1409392645)) (node (lf 55528357404707) (lf 128649974579224) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115288670369) (lf 8043645207327418089526) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856897103) (lf 104462731952136) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187979) (lf 98959939239947) (lf 122057199960106) (lf 1187979)) (node (lf 129204361732267) (lf 981870486714007580) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 119852807929914) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577847519) (lf 882806691430170636) (lf 16577847519) (lf 16577847519))) (node (node (lf 12147925139) (lf 981890277923356679) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849709) (lf 819749695953223724) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728709) (lf 119854821228616) (lf 1728709) (lf 1728709)) (node (lf 3260711) (lf 7010555462912068419604) (lf 3260711) (lf 3260711))) (node (node (lf 846764701413228692) (lf 126453166309478) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 101717107859607) (lf 8633895980591412068404) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442819) (lf 5682227753418909384712) (lf 15772442819) (lf 15772442819)) (node (lf 3178845) (lf 999900282413105174) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1105927) (lf 774704900767711243) (lf 7010528450110397169700) (lf 1105927)) (node (lf 11611185285) (lf 1035953265466703896) (lf 11611185285) (lf 11611185285)) (node (lf 14161584323) (lf 1026920777310109750) (lf 14161584323) (lf 14161584323)) (node (lf 16040943823) (lf 5682263784414951669772) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 1035926877187244043) (lf 909834889216999492) (lf 1140957193)) (node (lf 97318390292645) (lf 85767678918684) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 105558217130048) (lf 42336231399437) (lf 42336231399437)) (node (lf 3449251) (lf 114358605185036) (lf 3449251) (lf 3449251))) (node (node (lf 86871553228934) (lf 119855827861576) (lf 86871553228934) (lf 86871553228934)) (node (lf 3691421747) (lf 864785692227010604) (lf 3691421747) (lf 3691421747)) (node (lf 6107521051) (lf 8053768268) (lf 6107521051) (lf 6107521051)) (node (lf 3375413) (lf 108861583835156) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 1080949679992307736) (lf 10805829783) (lf 10805829783)) (node (lf 105565532897460) (lf 8633941016587685855284) (lf 105565532897460) (lf 105565532897460)) (node (lf 1062975421309026468) (lf 5682272789415183171592) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359079) (lf 114359276273686) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79174032212100) (lf 981870490002604060) (lf 7674755351953225105444) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 774704903586414620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369543813) (lf 8486529194683838267446) (lf 15369543813) (lf 15369543813)) (node (lf 1085498367919390896) (lf 7453160222693544607756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940553) (lf 100061329932299) (lf 7674755366246876266558) (lf 14026940553)) (node (lf 3288719403) (lf 1053928081825906716) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1026926274868330560) (lf 14027448523) (lf 14027448523)) (node (lf 3244303) (lf 6125012668180596998164) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 125353654517836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 29140480991253) (lf 1035922479140929580) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913148743045081579550) (lf 1026940568519524438) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277119) (lf 8191048005539336503318) (lf 3277119) (lf 3277119))) (node (node (lf 87045020344130017658339344) (lf 98961818288152) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244535) (lf 98964100186164) (lf 35738356244535) (lf 35738356244535)) (node (lf 1071983720075411622) (lf 7305604282303086018568) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408241) (lf 7010528444612839030810) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p33839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46aa92cd1ab030649643a052b38e7a20443be52b1a1160ea47dd471b90421c6a924c30101c646ac1689248a487004c9218740a55f042c0b38156a55b077c06d5225a44a0aea8a1c08f22854536028914ca34b02f433591a4a55701bc0b152a985aa038c8d4427b80ca09ea953c0f109de02f2380c70101794a9602580f323b9498e0329262a547041428080daa543041494fc50301b54a761a080daa5370d0c06d470d8fee1c3294cc0f903894a5e0b480768f2f1e5c3745295900e1e3c3c6842aa527065410b5291818a14aa947c5eb10161f82946c19501514a2e05e87a90df949469288204a513001403b51e1a3c202f2943c30723551ea641187a8a50b03dc06d435186a2036a941c06d062a036a269c0910a12134a940c3a9237949fe15d800d02fd49f601b809ca4f748643a447af80c212b424c45238f5e148a382c705017949e6030816b02b149de0bf8575030549d61ff81fea4e71bec05e51a5a34a0ce28d7d1af04f5499693280bca4e3050c2a3480b904a202c3475249813249243a0526980c249a2937c3e1081949b690c875a893f116c24f407d80c201f2935c053015149a601d8076a4cf05ac0738301237947b62118338a37b018437887cb0e8209e4006800523791bc603086f10e2a47b28f0d1e104f94996380877f8fee1dfa931c11103a2021c1f083a902fe494c8f2871ea38b004c05e91c50da949863e5874ca4bf045c92ec06b03da057a92dc1d3010a496a914c11724511e863c187a0a4b710340bf878124b31f2c39152578dfa02f28e3c3e1017a471c0bf5157817a14848ab86faa4ab4914215521ba43607fa929c11102ad0ad604382b48ee720943b95251a3ca1ca2927c7f70e95493604c924b8e9a49263e586f6a48f022c07b82e72411491640b8788a4871f2c36c51c3a386080a3dcc8250f7146468f287488ee346443b848179032205a920c703017948fe0b38382a2e70d841c147458e8a45cc19a523d8446481690291aa8dcf10943738770a4770a341e65239a3360e0291bc213088948d61b08380a4671d9c3c7881f2271476e07a91daa4630d841f38771104e48be40986b4a45b141406d522b89f2469a3cfc0f30f3d200e06180c9100548a603581eb07760572913c43501f6085a90bc361242d489605e91c50e8d488e4108744a44305ac03b521f88420ce290ec8110e79486e394921990221bb2905c0652415478e03180bd23c6056a90bc38104660f9a90ac8270ee1484e1c09211a3361ad2907c74723d20cda906c04d22bd482e01c80768deb208c37a51a7a34e0cda055c08b015546d634791b50fa5482602a80a6a40f021c032822323e2481615b92038e7648064118746a3c3478439e51ff842611228fec08b00aa02ae07c80aaa3f701948f851f98122134a8fbc0bd01361bec41086f28f3f022c02580a68db72a0c54d8245161d1b4e04884ff09a5001e39c87410da61b6c374879f000d1bfe37f80bc800f001c03c51f5817a126437f879b90221e6a8f9c73923e3088c13d51ef859a02aa8f6c0770006055a8f5c099066a1bd48f4c8230eb1479e04884ff01b547964088710a3c71c448f0c8110dfd1d7636d875c800f001c24c51df80aa477604580aaa3b7022c0da8802a3b3208438751c180c647028ebc0630076039c0b591d580ee468e05e91a30dd1474e3fb8720a3a31e5c39251cf811602a28e6c1d102ad472e4108738a393208c38e479790421e5a8e3c71d238b208c37e51c3817a468c392418f811a063a8e0c0bd0df61b4c3928200a37f045c0ae47138e261fdc39f51bd82ae01dc8ddc70f10421ba28dcc727236f208c38451b5904e20228d6c08f235946ce36d8740a363084c2ce47e9904a1fa28d7c741017a1b6c38151ad863a0b1a0c9c08d032546ae11182788327047c0c951a9866a469e05e91a58eae468e41086fa9007014c05346e18dc2200a8bbc26522ed462604681928edf195436446e58dca1dba119d1890ee108c611882330d39468635086b2a30b46143b8519f86c2467635b8383233720543b0c8250ec11b7e40b86df0f1210928ccc6a7091a15328cbc371073946562a281bca32704ac1c14785845600ca373c6e70f0946463738785084d463e21383af231b1e143b4c8270ed1462e34683aea313209c3af518786be0e0a406c153075d1c66406868e8dc71b8c38c5185904e204a3d9c8270f65460e8c0869c8ec720643b1434586b20d1406d5181805a00bc2e1517f846e0c7c162517d863a0b0a199c33303fa10aa3c9c31b058911e623c80130f262084368517b84520b8416151798722046c0a3515588c645528bbc3dd22eb0fbc1cd517390421d5a8b8c3f10d7945be037849e8f3b1e748b6c7f70e2545ae06680d3006508ae115822d0d3945a60378507093d459e034810300fd459607d916383be085a8b0c51101b5457e07d915d80d201fa3e2c8210f89456e21e915982020d6a8abc8210f5d45560488507099d454e13285e0a297024422e914aa2a314048a7c06f08b612828a6c06901fe01fa8a5c4ff099d4526280849ea28f0fe435e514587e61af28a1c31f058d450611782c2a27f1ad42e5913d902a1f5641287d4879f1a6c34981e503ce0f3a89dc6a30d6d44e635286b6a26f14dc29c8032a26b0cbc338513386ce0ffc1f25131845e0c6c145512f865e0b5a896c48d0961) (ReplayFast.packedGroup 6 0x208c3bd81d31c5a3c6294bc30300d6386c7fc902301d2074c1f0842325123cbc946c11702c14a260b681970e3a07fa93fc0e92415494e07a808b251a416a834d08b04fd058e035816280ff09fc03f9005210e428404281d307c20c3411182bb0e9a1f2c39192051d761c84926902f01c2066492c82d320d20a74863524d80d6077c0ae4721810a042408b817f033a3d0203fc27f06061c849269001010a422c81480ed0846481475b819924a601fc8535253806a013c83182d523d501fe0359253022e0574061807ea4a73adc79c803f205240040cc80ed010a47ac16a829d20c5493618180870446422c90292531d263fb41688759856e1d1c41187592499494e111830324a63b0c81d80e305a2066492c52778212045c82d926ba4d606640cb8e6aa4d73a8c0ce8f18a4a7088c92982d1059e499614e8ea8a4a70c0c04383e105761d1c41187590e92204439a924d1d46038c92c819d24a6013478c5259810e0f8415d874d0f961bdc82d800301314936181924ca4a70654751819d1e32045c0a3837d072e407c020824aa49f40ec0cb8f48a49b03b42118334a40b012c079806b00fd47be15b87470e9a208c3e587590dee0cd404c8421252547a616882cf1d51422e03581df02c5416e04381d307c2493c0bf40a981f602a2390c303210a3fe40e983e10e42408c7d8c42301da0f841818fb121151c76043872b0e4e1fdc411874b0e3a49fa7d8c087053a416c10e82cf0e8a0aea3bed1e90e8d1c86043806b03be057401380190212045c79787211d5a038c168803f033a1d0692682b88e4303ec054833781f6021c0ca817f0e421fdc3a591ef057109fe13f833722051ce683a829d21b11c0e025915e866f0cdc802908721423ec404281d307c20c3411183a90df60aea19bc303247a494c3be90011f523adc04281d302220ea419b9063053a429a19bc0e300ca01a410d82d5008209e43a087390f96208438186d90dee1c543ab80bd002602740ad83370896123c28b90b3229242da3becfdb0752088c043806506061df474982d124091df61d48223010e019418183e10ef9494e18190851ff23e7c756808703a60f8408882d105721d343e5872302fe06640ce9023241a3cba91ec04b01e64572910c04b239d48260e980650752494a901c04b01e6473a13fc27f220547ce04580f5015142760e880e90e231bb4408872904011bc63788746894f022c8f7449f80ca127c25386e90bc620848f9449f80ee00f424f90f68de3208c393820088e3021492c427f84fe11c484390851c363fe47cf808707c2074c08886f124ed1c3e043808b05760ae410e82cd2412416a378c0e900c20f8404383030e3e1c8440887f70dda1d2c15d82b9000a0b34378922120451bc603091db252e3cba0c1c11103a603a403083e1010e0c0c388818321a24274378816b0b2e408a378c1d301d201841f0830324a61c3c41086e900c2021c37887cb0e9a4a2415d50d1a1a2056c38a91aba566104a868c57d21374994209471180c2021c38f872110221fdc388874b24a60ae40b58169059a408c8ed8f2e88e309fc23883a91fb538b6211840e8f0302140ca81b502fe04347794471861a01942388e01200a40047be80e9010e088c0eb9267235646f47f6873d02d22044784874923b60b3415b4471861a0194042878103a60c3404590a11f52388c93380e9205246f407a81691e7206d4935427f88e209fc7169087210a386c7fc8ead0606021c1f080e903a600dc16882b90e8e1d3441187cb0dfa1bdc04c81992046426c2cb909ca137018418192a70b36426a716c3a9256a3df213fc471247a11c4901808503a609fc84390851d5a0c0c1f082d105721bee3a388230ef6104a13fc1d3010a019418686fb1c5a42847d88ebb07c2088c08880df006e0aec3a487471022208c36b873d0dfa004c13f80bd089612442f184eb21a24ade03784a68df70c3403280850df61e061f082230efb0aec3a488110e7a46aa37dc1d31f52388c75b926701d240a43be859703a60c3407491bd02d23ce48539267205200dc03280852172166c85b92a707be1bec1be83971042418c398821b05aa092a3bec4210efa165c85c477d82220c3403281d3010a10443be878110221f2c388870302b615f405e4471a126433480790ab1c7a3f1476480650602021411180e903a2044401b82d1056e481c3a487470e9a178c40888230f961b5c37686fd0eb21bdc0098079017a0cdc04e84710906146487b90fb22a243fa901d2b9240648f67fc90051d264004032830d01060b4491e5203a57202140e992b703a60214186920321423ec41f08223022249660c1924fa49e0aea901d203084249bc85d520383a64af492c92c124de480c93392bea583388c1f08c26a4b3108c901811124b24afe2cb9028a4b30c3403281d3010a0f8492c5203861a01940428fa91cfe0f848d582d124060ae295ec56f18f230fc95d8c7b065e2d0431686250d221b2a95dc6510d994ae695c8ff907523df295cc08503a64ad495bd087210a3e7c756830307c2044416881830572493e9278720a56b074c0428065061a0ea47d88deb1f5239fc07483e1044600dc16882bb0e921d1c3a6881110461f2c37686fd0eb21bdc03b8079017a0cdc19a809903f613ac33485191f123f5c081852aa5671f2c3c0526f861a01940e9926f2566)) (q (ReplayFast.packedGroup 6 0x1c4c8b451cd864a036a8e0c325083d46ee90c8076a35f1b94347509d82d642728d5c053015d468e0b5917f8e2201da866c21d0076428615b927b00ed209616882ff010e20940028708a127010410e90878132492c15b5023810e0b3c10e8708a00b15f40ac4ff98776058a230d1bb00ed0686020821d056e498437b81a088bf118422f869c9f6301547cfc2ef23b90ae63b4875e81531cd43a4407f80fe02a415c900521424334111830907c23cbe1d283369d5b06742064e1b86021dee071804105aa209215cc2b921751c8e8d1927e8343068404c44118ae6026a1e9c50f09490ae6054822306020f4c03f83a505723a4c16882b70e9248748bc42b984460c0415c82bb056e0f841688ec887a702a403f83a507a6104485d470f817a49fa13fc05304fd10460548301247a019403f83a5010e088c38784111c7a403c82180e90fda07240b091791f8a3d4c39d91b32402490415b82cf20ea045c029808b24ba440427c90fb21b2045c03583c1076e150434e822b08ce00ca390c2bb24021dea208c22306020e948bc873b0e7e48043bf82bb07c23fb421181cd08211c3e1118301074a03d438791790e76480415b82cd059e477c83a470f874a03d4111830122f21cec90082bb056e0f8416682cf23be3fd2206c10d10090f4e866900521420f2e18483e104460cde15d82b98e92487413c418387961a541e940a980fe0e947fc9093210a421c1f0830903a602a475682d10df60ae2054cff92126074c842830907c2421c03f83a50152386c07481832046108c206917f0ef63cbc900805305760ae400682cd24b6065405741839ff2060c7cf81df03a60f843878337036a3cba19bcff907c2074c0c18f9f03be0cdc387c0f50612085c38784210e961dfc20643379ff204340e9830907c206540bf91ab0e4502a60458ff92126074c842830907c2421c7d8804b204602a43908f2f021a0cda868c1db21a145fe0e49288a0b707548e0470985fe1c22413c30924b1209604191ea9047020c924482181064aa240cc065235d204603291e0901f1a94918400780ce001a404c1cb23ad2016184905a8ff70c0c8f647f983964aba3fbc06f25451fc60e592788fdb072c93347af89da1eba3f3c08324f91f8e183920680f3018403c407780c201da03dc06100f505fe042817e84f3019413c409d8106027215bc087056d060604281808933019c24c40998106026224bc067092d126e033849a84fb019413e415b80c6056a0acc06302b1055e031815689870224261409b8106026a04fc083013d0aee04382ba898b022426242b9810e0ae238cc8190e311ede40c87b68edb20643b647d790321f5a22cc82508b11eb641287ac8e9f20943a746d790221b5a39ac8110e691c2e408870a8f9f208493946d190421b423d3c8210fe11e3e41087a68f1b1e3c3c647798f1e1de23b3c78f0ecd1d563c787548f4b1f3c3d247df900a1fb23ecc8050fc51e8e40287a28fa320143ec47bf904e1efa3e6c8270fcd1e4641387de8f071e0c3c847cb8f061fea3e4c7830f991ec63c187b08b5f1f2c2d747c38f961fe239bc7cb0e6d1f063fb87c88e571fdc39546dd90461b7236ac8230da91e5641187948e67208c399468f901e1a3a3dfc8090d1d16be3e885ae8af31efc2bc47918f8615e236ec7c10af111663c8845880271b7400946d98db2004a36bc6d700251b5636a80128da31b44009517d81ce018490d517b87c2074c184840ca2f3019494351698222018c8e65069839241a28a4c1e1244d4506047917e8f27023c3c95131811e45f27a0c05922f13aee047917a8eb301bc8a444cf8122133a057c08b015d134604884d089ab024426a428b80da0a2a165c08f05950b0e04782c2858b023c16242c7811e0b1a3a6c08f22810b2604782c882cb01ac0b240a78116029a056c08b0159057e035815e831b02340c6418b811a062a0c8c08d0321128e03784a2894b01bc252474588c645a23a0c05122bd1cf603691308e43012c13fc1b523e501fe13f807f2126433480790ab06020214111908b208603b43908ec905a2066415b874d0f961bdc04c803700821ce471e4721a19a422c821900f240a38f40b087531ea51c263a282b682c303b4086816d032e00e490580bd8dd6208c384813680ff09fc03f80bd02c2401484390a11d7602140e9830d07c2088c15d874d0f961c8c390924d1e810586181908b02c23fe474990011fda020c16882230eb105860e9874102c21cf4711521ba43601da0b0c30300d6088c93b81608e83021418190851c36408c75683e101d2066401b82d10e8147c66eb819d1b8946fe0ef806b237d02f613f80bd200a421c850808503a60f84186822305761d343e5872302ba3d0681790690ea63d02834c085021a065c0bf415d80d6077c0ae80190212494a05ec07f04fe02f480090851c46074c845873da052108c39e87531e7138b62df80328ea7045c3a3c06b02c11cf6074816d032e486c90546fd8eca12864028752817b01fc13f906900d64a5c05e8e011fda12849468f088ddb014c8e744a188460734074816d24161bb44088729040902f603580bd251a38b205ec303010e088c1f082bb0e8e208c37e874910221cf437686d703a60194086905b032e38340748039017a47c4009807909d6178c22584870942412a716c303010e088c1f082bb0e8e) (ReplayFast.packedGroup 6 0x4004042830100ca07fc81481c902da49fc37487cf0e4713c427790bd0d8a42e20ffc0e9200202141808065011603d40ff87031f5207440b487228e0707847fc41ff8e0613b403790b2826b3e7c07c909f247a01fc1fe8edd03fe380409a8f0900a648a47be81cb094d07fe7cf80f91dba427c0ff8f5900a6072407c84a7894e03b407c822300ca0bfc04382b724164804334925709d614aa7cfd01b1f3e03d48ef909f00fe42740ff52798dd21bbc939872b08420812929d2730dd142767ac9229213a45460b58fdaa13b3d6491480dd22a2494c0ca8fdb213a01dc01e85452219494e16691aaa43f00c424051df817a3fb28e6c4a722a30724076822300ca0bfc04382b70fc647343a492010bc6486492b807d09d6122c25291149f3f427c91e807f07fa3b748a88e01026a3c249148f7d02d6494c7cf8ff4826b088c17f816d007249fc92986e90dd63fd48e59223236e015413c91fb056e0aec35482cd242e0d9c05383e7032a1dd409a876d02160eba8a8cedd213e01fc8a881fea39b0bfc04382b724161d24900921924ae146403e51519eb248a47ed816b24a63e7c8404f5982c23d9a76ed09f04460bfc91e807f07fa02f47008fed03c210d410b827f032a3c247fc80391efa05a4085925324fe1ba43759223236e0aec90b81348e0713bc38181ef2171148e3e785228e0713ac27880db064a42f20ffc0bd213e01fc0ff8703018a030c07980f91c9e03b40e4822300ca0bfc04390a124821f3c8d992610e4a09e415b83a5059a107c21091ab032a080a381c07f213e02f40ff8edd00a603b40e4822300ca0bfc0438703239a393c9148deb0222014c8a88f591c254546275822300ca0bfc04382cf0fc60adc90585e30e9218fc72a86c51ca213e472491511c824adc024844b0dad4736029808b0446019417f80870e0613ac27784ed09e239447248e5503de01bc8e64edd80a64572381d24124c21c0a378c1c90de107fe8ef80c301e603e46eb8e4f032e07fc0b38ff91bd507fe06180c501da072403282ff010e492420f842103fe1c9490f87cf0cd613bc76e5249874a0eec8eb8deaa43f030c06282ff0e5a1c943ae921f24e5477e8ef92271bae059c8f58deaa2cf459c20f51df84460bfc92482b7059a0b3c91391dea49303b40e4874b0e56489c6eb81970401428627784f11dbb39443628e54834306d410b40bda13e088c17f81a101d202f476e8ea305a200dc15b92610dee49f276ec0bd0342427c03f9249018a040c074822305fe428476e90eb1d860b4401b82b724161d2493092190dee01e428d87e69dbb49e40f080e905fe10d491492730de63b74168803724fb1f9c2bb80989dbb078403280871dae39fc0e8841f074a45e48d9924109de13c476e527984460bfc93e8ec305a249e491182b6a4fb078411182ff086a49cc93c8e6b02d23fe473f52798dd21bcc07482d1006e1f9c04c920b00f2067428d8f62a14303a411182ff24f2428293dc077006e3b0a93cc1e101d20bfc21a92730dd201dc01b8edaa4e7088c8e5926784f2496e1d2841ea49302f40d0909f249201fa850cec305a200dc8504ed98446019404392291cfe07442cd85971dae3b6427792410e0246cc3e0827902a61612924c22303c247bc76d4edd9db21b1476e52318bc64adc76951ef81d20bfc04382d1006e47ba05ec0bd20a947ae1dd918b83d6058a83fc44d20953e7e02a8f599eb206ec7cf4f59a3561c2617782ed0d79116682884f109de415c3629052817b0684074909f0446021c03f81e101ea02f422c870901ea03a41fe8f49021a48c48f5906e88b303d40f08435042e06e492484588fcb074492b84ef0b2e3d9222cc1e101ea10d410b81b504460bfc22c86e92396488c13c82b7074a0b3c791816902c63e4a22cc1e101ea10d410b81b50b3603a41fe8f59021a00e40b4807920fe12bc22c84ad059e3e4c83d83bb25551166111806505fe021c3f182b724161d2490e86d704f216ac24386a90cd617ac3f087e508b21b948c5507fa46241fa7acc0e904463c8c7b182cf00761f8c90580790bc619ac25784ad1ed23d647ad850f229d49660ca8136a3e71cec9008703894e0ada05ec70324b2015413f91f31e92065405e52598e0641bc929c0e905fe0b3c866470381ea078421a8217032a06d438180f51f62492e10b920783721af2381c703059e3c8c05ec10d24fe00e405e51258f7e1d7a381c0e904460bfc86682b71e461d2490c927e8343427c17f807f0e0606847518e0d05a2038c90341a18342038c76d41a19ca603ec89281a1240b013c8ae41a185fe47a476181a120dd449607d822305fe0ff414e914923d2065415b92610dee457401a804d013239ac754810d24611c0e381923d1c191c0e38180f1224a166c7275167864a1b1a892c04b01e2459c892470380fe427c1fe870304fe375c08692311c264814924c05501ea3e7a918c22300ca0bfc04382cf204601143f182b70e921cd490e86d7049a092c13c85ab06be1aa421387870faa202c22885c8a44f012c8ae46498c9239528f5d20523d5486e28092b6a41f036420f4f9f9f3e1af2903c1a1240d0bd62d0913e85e30bd435d82f08e13476c0da82cd0e12108410b520b85fe483c15b5207a03e0a7481d520580aa03d417691ed8372029a8efd1df1c2547ae7d886bca3c303d48ee51d7a2f2))) (q (q (ReplayFast.packedGroup 6 0x433483a46f1a13e01fc38e86f123d1416e32f86c6a03b13f4277901d0cee405a378c6f1018603f408081051c1a393c72a81c9062e0c1c043806520b6107c1d2916922da4284380505b886638d2378d1f10de239566f592a71c691bc671a8433062e0c1c11180872462383495586f1056e0b341ad9249083e07bc728905b09fa13bc72a86771c9d4aae918819b1c194a1e00a91cea3e347c494352a98e62092a8f8d1f1060e0a7c95592a8a55b16cc2ec52ab833240ea8f8c307086e0a7c8f89165032a4aa676e829b20dd47c60f08437060e4a4c76e923123e14a9e0f5831708660eec20f52a38c524a5e3288622a51b19dc2955267839207447c4526383c2107a926c3070446021c03286ff243a499a918c1e1086e0c5c20f83a523ad1ce616682b68e3b427c183807f0e7203f407b81011c0238f47068dc524ca0f840cc871c8e7301fc39c91e9a0c6380238ac0650ff21c548d99178a0c70a7c8054739a13e0c1c03f91e90e72499483192a3060e3b7414d829f20dd47c614d8f92a0c7024c1838223032a06649358e0d208601341f082bb0e92479439a92091f1249dc14d8147203e0df402082d304951ce6183822322c61ce471e83e11d5a498c15d8dd71bd61d2491891be8e730c1c76e8739060e088c1f08805057604243a4921d23de418c926516381260c1c1118195033a4a3471e91f107c20aec3a4874b23ca1dfc904916122c637aa946d28d060e088c1f082bb0e921d2c90e877f23de459421f91611e9147be14f92b122f147a684f830723de47a49329297254738f470683e10e3b1c74100529780fe4a1e9139296a3d347bc84f8307044601fc8f48e3d1b8a0f844029263057604346f5874b1bae077c3bf81b522c2085a8f4d1ef213e0c1c11191e91d920f8440292630576042473f8749249a48c690e9062a3d347bc84f807f053e47a49189286a3d301fc14f91ef213e47a4918c1b5244343641118805021a3d228f7c07f23de48846e282e9246148869109297853e3b0a946c29f21b148860ca9220a5130d1c3cf51efa3de065484f83070446021c03292871c7a37141f081d301160aec3a4920123ca495c90484eb1bd601ac9565287a13e0c1c111808700ca01fc03492871d920f840e982bb0e9248048f29257241213ac73f81df1086036a943c30704461e7c16682b70e9247941a39165053e43649048fbaa4fb074c0e88fc4a3df065403f831923d247bc71e8dc507c248c41758623144947be8f7926b24f301348ae51ef832a47ba932c1d30392410a92dd1e5241148c60ca879f014e383402981971bad47a603f91e92417035410b51ef86761e7a8f4c33d087e3b0c3cf8e34a3bf00dc03b51cd8a5645ee33c86bca2c3108421f917b074a46fc958514983de107a85cd0b90dd201dc0018005100942e61f083090e36488c85c800d0575431e05382e985d20bac35e50bd81ee015417391dca1730f840e9817ea16710dc0f08216a15f0fe431882f8a13b0c5c0f792a08a2f07bc28b40a9843a0adc054824ca127012c07e91ce826b113424b407f826a01fc863508782be00bc8b75063874a45e203fc13500fe429a3f3c50d256d145e1929160817b1434252409f8b66189203fc1352016427c111830100fe0b4415b92610dee038c0438065026a02f40e481990fce4904391809f008638d486f914d21d6145c90541618332080203fc135201604d476180bd213e04d403f923d1c6a05840b6816b1e923eec800c1eb094f045c0af416182c2072407684a7018a030c8008077007a151486f500181da0c0493c44a782c2014c0e484a723993e7e286916e82c305847a44135826a435276ec2d321251c8e01b80df210d04d609a807f213e1c8c80d8edd1f3e3adc800816d02d63ce49148fa8a00300dc0cc81c901da45fa7fcc36107c93e7e18082231f3e00dc3f34f9f82c239ac914830101da02140e48e7f02223d6401e8ecd02c215147354f5982d6088c03280770dd247648e587cf0da21fc48fd84eb089612549184edda1760724076830104463b747fc8035000640047cf8f58a0033fe40b390011b8a375c02185451c81400600180350446072407683011f3f3e7c1688199056e1d2c93091d30dee06042b9809e9ff3088c18087e71b8a3fe48f58e7e9ff30c0411187e702ce39ac0268f9fa4ca088c0768301059e408c15b84210e92457490e80c50186496c8bc4f599b8a37ac01f92291bad3b7611183011dba03b46e282d103321bc415b4edd81da0c0414e91e91db6066484990808fcf03b40cc82d1210d1c8e84f8301026a01fc39190011d263fb411182d101c6078415b874924c2486437b8edd1c0200dc03c87e72416146c8f78103202d3b7614e91491fea06548494723817a42ea387c19d026d04d609a90d483ff0e043b08787084904d691e807f026a42148008e2300ca0c0404280e903fe3ce49148fa903a2044413f90290e1e42dc391906300a61c2638480aa8e4705ac032821b24d200ec40486e90dd61b5427591d92396112c0ac827b0926178c95b90b28e1f48a47d4900103a20214391816b0f9e1ba403b803d0a8a42ba0ffd001021a00e40ff9029032e05b438741ff83fe42dc07c900101d202141808065011607843818fa903a205a493f86e90f9e3b7485e84fd0b3242e276ec4eb064a036c03786c5216613e485c41ff81d2) (ReplayFast.packedGroup 6 0x2dc84f842f00fd10f621e86bc885f037405a80eb0b3610ba0aec22307c23cbc0ae442f844643fc7b183e1021a0aec4028749032a47949048fd705ce43aa05bc07f23d201f484f807f0de2192405b842f1b8a03847068e3524523aa2217c29f0e2a078491884a71fb502de324842f1c6a037421992291bd6068470680ef1c9e044418b8433044602cc05a9249083e035c0f78e51016e479490e815923f615242f184a51c9106860f081a0885f014c11180b501ba10bc0f5811702ca0e948f99178885f037405a8739053e02cc81d80ef21d60a7c02987f5085e01a4045909d062e088c7dd90ed0222475c1d2841f01ae3fd43a482b7059a1e7c802c1bb0d793fd68f2921d02b247ec2a485e3094a4392217c42f0d791fd617591dc8e7306d484947159d86038481d46498e72375c71a80b301623fd470680ef1c9e0434111831700ca10cc95382991bd6384c38a8045074a107c06b81ef1ca202dc8f286d702b2112c2a4916f1c9102de05b80b501ba1d243fa82b7059a0d6c33486770c913fd671a87031d5348c46f54739853e43ba38ed263074a0f242c691790d8e1cec32c92010e720d6a378c07d0de23aa438e804d1b8a0384706404d809a3fd238ec6f1213e01f405a9005044638f41f082bb0e92487438e811720f745e480ec3a50e8d40160298ff581ba4572754c6f100fe427c03e8ea91c6a02d4881822307c20aec3a4921d23de3b4e8bc83a5237d3aa611180b5053e38f438e83e11e5e46fa378d09f00fe01f406e80b50de23aa49104491a1b2088c2484ea9a13e088c03f807d01ba02d43788e93853e103671e840d1bad1c761118e3d1bd60f84904919105751bc638e924f0e3a38d40ca91630de24594210928922d23b22378c2230de23b0c3cf82cd056e1d2486c925b1f751c7638e829f0fcf375c0cb8e0c8e3b0654173829f0de338f46f583a923ad127e32c86c680fb01f485d417d86e20e6a0bcc29f214d01f684f807f0de205e403e817d1d2600dc183822300ee1ba491190a082fb01f480580f7062e0c1c21982991fea49a40be86e9038e49ca0bec317060e021c03290cd24d20b34374835b0f9e49cc80e81ef203101f603e81d503920c1c111808700ca3aa424f8ea320a600dc03b86e92396488c8fd82bb0bc605f436886c50896415c2f387e72095127e754849f00fa071c18b8307086e1c72754c49f00fa41ec0e481c7062e0c1c93486e924e610dc81d449f80fa071c18b8307086649cc3748ed280fb127c754807c82c31ba427787ce80fb01f493d86ef0e563b0c0b0903a9eb3116c3ac4ea9893e01f418b8307086e078438ed2730dd249ea03ed2a7200a0a64111830700fa0adc7ac8ea90dde1cac80f871d04013d66183808700760b4c73f8ea302223d62754d26900ee00dc7545005a54e10cc18b830703c249cc20f82990dd20e9493491d71f25127e85c830721021ba41119223056e0b34802903b229e127c7a4514f81ee42f283cc06b03d6036a802d0810dd2472c8bc83a5060e088c91182b7059a019404387cf0e36476407b831708664a9c20f81ef217a3d9c802819520f140160868181093e3e248029052a17b014c8ee50b9862e0c1c21b81e124a642069348ed320f742f48374ed3a4d20a6484041798de2427c03f8179201e3b4c85c914f20f61ba28a7d1df1d2542e6378817900fe427c7698e93060e088c03e90a1856e0b4c7fa829920153b4e8078ed3039a3fb483d86e924d201dc7fa8039248e06d4784507b860e088c8e5922322f2102c15d4ed3a01e3b4c7f6900b060e088c83d90a10dd21bbc8e592230e5645e493a82baa14349a414c8ff4a0f703dc1838195248e3fd48669079859a02b2791c4390d793b4e80580f7201e0c1c9408f7d03be0b9c0da8f09007201dc37491cb22f20e940b141798de2427c03f817901ee04047698ec9208606641838edd20ea0a6486c4ed3a4ca0c1c11183e100fa0aea38ecea90332407a248c71d1d850b9e0ef82e6891f3aa47568f2287c739fc7568ef285cf10fc10b41798de2427c183822300fe123c1f181d324ca0b9c764803700ee1ba437591cb244646dc8bc82bb074a05e40be91bf026e3d4a173c1d324ca0c1c11182e723b63d4c086803900ee1ba43759223236e0aec0bc813687c701fc84f86f1091e0c1c11183e300fa0aec1f08ec9006e01dc37486eb0dde472c8db872b22f20e948b68f53237e0584821407d860e021c03287492402486490e925700ee01f48fd84eb007a00dc24585e31d9a453c76943e380fe427c378848f20f2436483c830705ce12448218149064e127c7a98053014e065483d90a1060e088c93486e92396488c8bc91fb05761aa41f183af231a109283dd17d053200ec83a449f8072065c8bf449180d60c1c111808700ca476c7a9810d007201dc37491cb0f9e1b448fd84eb0896124424f90faa0f30c1c111808700ca0f8485c82bb032a1d2490092472432487492b926900ee01f48fd84eb007a122c2f19079229e41ea8b6c10d0e1d45a6111926f074a3b0c8df871d9d5a3d22247c3070446123c7e283e121720aec0ca8749243249a403b8f93006e1c72247c30724fa46f41d490d90222123c850c29920e9123e18391bd0752088c0438065007649a437491d923961f3c368815923f613ac225848f0bc64adc87d471da48e39fa173c2cd05ce)) (q (ReplayFast.packedGroup 6 0xba484f807b00fe0b9c03e9001081d06d60f5815e80fb01fc03d909f05d200d40da82e7060e0194043926508b201f406b81f1022e1bc486c9101091e13f427c910521f61d1c252875907820edc2f883088de306d4173807d03e2045c932901d0de101f6253807c8de30c1c11183e109071bec15d407da4ca04141118065090601f427586f102d63f6427e928d1fb91bc61f08307044601940438f890e72414a22cc03500fe01ec84f82e90b2a06d21e5c5c11c5906d60da83cb03d6103e8a89054879706d417383cb094e0c5c933845902d63eec7fa840e88b30c5c390845887970b9c92f81b5062e499c1e586f102d6103c7dd46f1862e116681d840f886649321e5c45902d61b1437841b585ce0c1c032808724ca06d4207811703da0f2c87f91010c9313bc247d241236641ea1e5d01d079511c623884ef09f24452238d12309da445a207c2e7036a035c93283070446019424183e100fa0aec3a4921d091e05ac7eb84ed1fa20c1c39141b5894e06d219bc3e1066d06d6932830704460194043848307c201f40da8ff5022205ac1d4847121a2414a0dac223060e120c1f082bb24c21bdc932806500fa13ac2078421091e05ac0fd8fd70de22014276831900063f4435f81b501ee39fc272809a836b01bc06d802b01164adc73f876f0369123e111830707c20aec3a5877f1f120ea42094483a08605ac7e2440f860e088c1f082bb0e961dfc20743e38a6a15c2173c2b709060b9c95382b70446019432481ed07c605b482a43e384460c1c1f183e105761d2490e926500ca01f4275848f0e4747ec2f184a48c9349941f1807d09d6041415b806b0c9205b47568ea30b2a022c82980db09fa0c6482b4649a4ca0f8c03e84eb056e1654843848e85cf0194111830709060adc95382b724ca0f8c03e864903da0b9c0b68721a0a213bc829464989d60adc035864902da3ab48288ea309e2022c07b90570632036a324c4eb056e01ac7b182e709e23da492e8319004e4a1493b44839e9205b481d42e785ce3d8a1f1cf5302da410a15bc2b71f1205b477942b782d205ac78c4035a036166c01a41b5904e0b341ad403580fe01ec84f82e9006a04041838223056e10dc0f08217036a06dc1f18101086e078410b8195062e3b0c35e87230b2e107c16686af06b619d436343e3806a040421b81e1042e06d40ca8317060e48a439081d1249a00d40f08437062e0c1c0808217032a06d491487210446044420f83bd0b2e1b1c27583a500ca021c76c927322f200dc39186f30dd246cc36c82cd013601e4225848306b6145488a8655256d0ade0808649056e0f8c0e381df03c61e0486c43e3842e065486c8223100a0424088815f1f750ade183822300ca021c1f181c703be078c3c090ff220213bc9209261056e0b348ed8ec905320b4c83a4781860e088c03283e100fa0aec3a4921d1caa3fd21f1c101060e085c0ca81b507c60c1c11183e1100a0aec0888749243a3b4c390ce7f1dba0a647c946f19fae13c47ee4649860e088c21f872121b100d62cd8034891f3d4c7b28f5b03a613e403e4035a1de10fc01a83170e063f6c0f081d102d23d8c2cb924d05cf13bc7b24035860e088c032803505ce3d4c764819d07c70a6432442e782020f8415d92010de20f8c17381950532123a378c08702d21f947b14035887e04043788019006a015c3c090ff1ea643dc0b484af1f8a01e40ef81650dd20e948e591788f030c1c11183e103a63cbc15d80d50e921d2c10b921d23a639540ae87808de310fc08087e71e5e3d4c0b48fc50de20b9a797c307044601941f081d300fa0aec27587490e9648748e98e551e5e077c0f18ff59fae13bc7ec4f2f8116085c06d806b0f0139561d491788fcf040406a82170de306e43fa86bc85d30ba43788e52881b38346eb87e702ce395420646f180fe427c07e92790de139ae1a391dc8de3418c14d80fd060e0a7c913926b0de10ba62cd82e89c270c5c1ad473982220ea4868847089231abc36342e980fe040484f830704460194248920d1c02393c1748739042e06540da8dc51dba384c14c8e348e7310dc71e872187c21c848b046f19d863b74837449180fe427c3788e3500fe427c378900b00fe01a484f86f1020239ac39c8491062e07840e186bb07f2456c33d86c50cb219442b780db135215cc4c347398e7201fa754d221213d39ae08087392166124239cc101244d1bc63788713853e3802378c43f090e04041118065053e0ba410b8195081a0c5c9538deb03a2165c72884ef24990ba60e381e103c638f41748e508c933b2476e9074891f2014247810d1dba39aa243ce4f053e43aa233c3b7078210be233830988ca1a72174c4ef00f905e60438309238d02de1fb839a80fb021c18483e1244901ee03e807b016e388c07380eb2052166c85b40b780fe05e403dc07d016e039c075807b1fda166c80b40b58752042c8bc871302ad01ee03e80b701be3b6c03e80b701ce01ec13f905481630ba48ed407b80fa02dc84f807f00f6039c82a80b501ba02c47a4831703c202d421b927300720434383925901ba0ba405640b1886e0c5c0f092730e0e1c0c05892930072043409b40b1a4623bca03dc07d016e03ac073909f044602c405a8065085e410c78c905107c2043401c82bb0e92486490e86d7089601ec8fd84870bc6486c825442f80fa) (q (ReplayFast.packedGroup 6 0x1084048808b0102009c00b808f011a0a6412e82f7028e23b431681311386264472f8f091e06025425e91a8a077022c04783e70eea1d8c1a382f1047648d41ee88eca053223c2ba89aea03f0d1c1784e9f87ea3a7a80ec6e10cd9406e3169170a03318c417b501785660fac30687778fbe1dda7f2c08b011e02347458fe503463c02809c17b13514046048808f252d403e2d185ca9d3f097417c46e59d3e1b927f6c0c9004e05922d7c5af0db13c5e35283ae9d3f3fb478b819d1d3d3c163b9876a8dcb3c147f543af875e1adc372881e85730ae41d75005928215cc49d50018d4a0d9c1ff918e9feb022c04681c093630fc44d84f059e0a068c7484fed832e06647344235846a08dc34e4fdd81560fe48e74fdb80ca086c3684fd989ee114c2f3849a9fa3022427a87ce9f8f0c340ed86fe9f8b078406d4fbb8ada452a7c9c1011f13078c06d4f7f86260b7c7bec22905853da60f08317086e107a7b2c5a3227d3d8e2e78f5ba27a1ad27a9c5a30b993cbe39e82a49e3319bc76ec6e110353b6637891389daf16842d48c809da7133c3134ec986020c147984ead8ac2130a754c10b0222397a751c12523113a4e36a86ea9cab01740194e4f8b7638f6358869c8efb0bfc19a877d056938b633583389c1b079408f81649257141c4954dc586e20fdc1ce49bd83ce0c7420f49bb85d603dc8ee49b98b42172a4d8c3470891269612e839a933704640c54981863e3aea4a2c6290d7924ae23192b6921717243eb87ea91bf18bc3414723890e1c8c27448ab8ece0e02442c5350a8d20c604180870e41209e1aa867c900b0d5422347f587de09941d147e787de1af23dec371073d1eee1f7839c8f5716cc30f47798426110a391c7cd0f551c7635d867a8e070d5422446f784ba0e822f8c46f0b9113f62db85b50065126629a856a881b1c0c38e89a50b1213f43de8779010a021c4c0840d09324aea206c40d09fa1eec25089bb0d7a1c8c2bb8884881b13f43de87790f761f7c2508083010e1aec20689bb0dee26e4315862d136222ac16d82d9048a0c9c19788df128a0f742f884408fcb1a4c2b543518112021c307433f867e0d423ccc74b0b391e5e36687818cb6196406d874b0e9314a42ce47358cb6036a38ac6a30df71adc378d245084d13f63a486f10e2a1cd436386590cb61b2c1fe883101021d2c2ce8529137a036c27e841d0df6242a3a5c2110416036a39ac9bd0d5e242c34a86f10e6a1d26442857713011cd604180870df61cd435e862f0c6210344d888ab0fde1d5416d823b048a237c39cc14307411cd61f984fd128a0ffc49546fb8eea205c89c46f18e2a0214043892b0df61c5438189bb0e3a26944c085350ad615dc44287750eee205c25087230de21af430a86c68de31a7c37847238106021c1f983f9128a22ac390c32f05b11c762b989808e2b0214044857b0b1226944cd87138a5e158a381c9b90def260404280870ae626942c4892b0dee1bee1f483eb07fa0d9c36586af12151bde04480870eea1ddc40b87df0c221a14378c6b7137919d63aa82da8c9316cc2ed45f1810a021c24cc3fd093113f6042808709330fa4495448f86c20faa243c089010e0ef2241c8170fd5119e1a38440881f140c29480da881b0224043862f0c5226c44dc83bd8b4618421dbc50b0ccd0cde04580f501b50c2622d916e85d303e4173c057239d075617381d103a90b9e1738f7b03b24042173c1d703a6076c7bf41d583aa074c7e342bb8dea1e6215bc4990f2e01e20dcc1e302064a7a0d0c5b90c3d057618c86770167141433340b183ca047c0c5409f824a062a04ec11903ba06ac0c5407f88b63e7a03ec0e50086138c04e407b8c56027a039c18b031e049c2b54035806a42ea026c0d90a55012e02b91dc806b01ec03f909f006a037402580e701d601cc06f804d20a23a8c81d8307044601940598fed056e3c6403e92a7208501f6086808707c2201415d819502621d2492387350dae407c12582cd014e006402b830920fe411a026c59b1dae43ac0268fd702d202c47b1404da02e0c1c381815d21fd012e03f91e900fa00d484f807b00fe012c0d08e35009a00d20d0c0dd053e38340708dc50167014c3fa9005218d012e111840d053e03748ae804b0e2901f6059807d076d02ce03e900b0b3601f401a909f00fe02cc0d080dd081e10dc18b83070446022c38e9078834300d403e840f00fe01f471a80b30342065475441a1a512459203ed09f060e088c03f8713034201f48df9229053e0e9419b8e3c80fb01fc01a909f0342077c953807c8343166c059c03500fe02cc0778486816701fc17381b9006a427c03f83b70166037414f843f1bd6393c0728dc503420ef20dcc07f05ce00d484f807f03720ba222cc50f08d90ba671a80dd244e103a0dcc0b305d206e40f0829f077b0c1c1118e3d07c20ea424141b9890e039421f80dd00fa085c18b8597083e0ef436381b9053e37120dcc43f03721af433a82eb06b50b9e173903a881f43ac0728ec2876f483471a42e9853e37aa173c29f1c1901f606e8223087e085c0ca8e92806b427c1838065010e01ec174803500fa3fb40b6816b20163c247be8117245249748079019039a0b9c80b8309202613e424743098e8e119c3ac42e7a01605b4784816b1efa48a480781cd022e497480c830700ca021c324407d806a) (ReplayFast.packedGroup 6 0x2072089c30100be495c9208fff0daa46cc2f485e50226045413c87bf0296204c359885a8c071d841c345ff8c061a442ff50b7806e47527dbcfb702d640da859d0e3215712ac87450a789564382850c1bb014d427e0609286a1271a34343854ca08701bc7af4df59e221ae26e6c025002a18bc2404dc18d5a410a261d28b098536fe2d085c885ef0bdc35c4dbd9b7e37346de81991b9536fe6df8dc1033a37d26dfc1a3032e36fa843d07b1c6542160348e3a856f01a46ee40118022001415b508180d601a46f8507f82d6413a82bc0691c1d053e035806920ad052e0a7814b238941ee25684af21b941e63199170a0eb12b472c506f8c661af20ffc35f03fd419e8928380a0c722ac4dc50579dda415c6e8806b00d2417e0b38de4a0af01ac77680691c113bb682b816b02da3bb282bcf1502d23e12829c1691f7941463b08382a0970ea4822504782d605b477a504380de01b432a8602a07701bc03580691f7238cc0b59038a03f2154422848d1095404e037806d202316c43004fff86022062003c00704f53fee0e881d3231d3fde092811b037d3fd60f2815e9fe7086c187827a9fe3143c95b4fe78b72189a7f2c45d099d3f8e086819d03013f3635786c88acf159c8c44fab83b60c4420947cb80c60764920474388d61a72323c1af13350cc62f380890c12088c40c827b0fc61d0c19887cb0c8d3ea637886b89f0706c44cd4f3f87f23cde0e081c502324622799c50b0c3211ac2684d858d421a8c34f8d911e6636142c486cb0d8e0ff431b865d198a365429a86870d0a15b42b5817709720f9c3bb860a9e671a8c2b98d5c9e531f343af4f1f93ca025c4e54f11902a1f542e44f098caa3bbe35686c69dcb168c2e44eb18d5e10543654ea788ea172274dc6bb246d3a1e35d81c1217a06fa4c0c5b300f6260430f4e858b621762485c5a31216182a740c375027e0e8273ec6390b52182a734c057015d398e3eb88009cc3168c2e588ab91561f7272fc08b011e18cc13582f89cbb09741784de184ba0e8a48ad0a91d8e0b4486549058f66153a3b7c6ad0edd23ee1fe86c891e71dd41f348dd8a3619b2460c091011a15ba45ec8bd1d02135c73e48bd89b6137c7e6487f897a21fc449c3e310d521fe1f1887d90fe15cc43d48618c6e1b32420c629202120de31786bc8f87193c33e42f7902a1d848b94095812a1f0c41b82f7113212f41ee889310760d9c420886085ef0d1c17b486b8aee15d44be42f787e2022c04782f705e218b4319823b07ba21ac35b88150faa1d8491a88e5201e2372435c6850d4a22f448292350b9621963e88764906f20dc04a485384c20bc2427c35f02620e0a421c08b011a070a3e1c0950f8620de47983dd108623041af883710d62106098883da4660e0a41bc8c106be022c04683f3227220543b08ee507051f0e25e88368c9713dc32587c3248120de1ee82cd1fda02440458027002e023c014808d028e20f421f8435106e214c1598841109e3c2448a828f04e23a2403d8097130d213e0138017028e022c0bd83e1109e39a41688f3e90830acc16680910116005c0478029117a2104487813100f6397c138890507c209147534853886a10fc0138017028e022c0478853117a21040988e63012e23ea429c027002e051c045808f011a214c0bd8eb1109e398c16a8864909f0f8c427813111b1219672e8f371e3e0ea41478f2890a73a2c7ba8ffb1ffe0ea416a8ff7051e3fc241bc08b011e0234434886506ce20dc42983eb1d163fec3ba82d510af1d8c91a4853859a024400b808f00520acc784888b122a01ec1384837906e0244047887d02a6215c15983e1111601ec42948578122023c0468fa90b2e15bc7d5856110fd214e43282cd0116005c047802904e2220c1228ea720bd20f61ee80951fda0244047883d10d2219442982b3111601ec4418245246648d2429c86510a648cc8b94853906e02fc00b808f10a63e0c0a9887c90a7059c0b6915d1bc120f6013801707ba051c1668fed0122022c0478029011a3a6c1598e611cbe3ccc7398e8502ce215c41e807b04e2214c1228e869cc30f740bd83e311b205ec0138017028e3a6c15982cd0122022c04780291dde213c03d813104e2268c1228f1103323982799c2d105a6068c7f382991fc5397e045808d1cbe0b441698f0305323bf2748cecb05a641da744ce731d120ea47484eb18116023c758819d1e653c4e40a876124693c26045808d05a60b3c7464ea79d4e0b448334e9b811e3f9474d8199033a3c4a74dcfe50116023c73181971d353bbe809888a9dcb04ac0e14e5d9e12397421a8eee9cbb3b8c72e81991dc93c2677483e11dc52036355880c812b24d404a84bd111e05ec4d783e3812202341f14833856612fc8558fa90752421225ec3f304263fd2204c5a3056612fc30840958116023404a888f07e60f744768833097a22dc20480910116023c0468915048a26dc03d89c305663a2c16a8ffa922b022c047808d1d0e3fc41688ff290670f7447683f304760a6490b83fd246d12f61f9808b011e02341788409887e070204ac095081206540458027002e023c04683dd10ba051c47681311cbe3bf41698f00881306540458027002e023c046829907ba21740a388ed0262397c78182d11e01025648a8367116e40ec204840b116e022c047901f10ba22dc1f881951066))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4e24186b68e031a6430046e98b6618ac2ed461d8ce23b7435c457f81f202b2008c50b063e187433340078022001a2b3d0ef21ea1824854454b895a3872093c1270acd124610d830d04f1118629a856c860f07a44cd42e38b7a00ca15bc22f0f25093e248841e844f0fe48504161844e0a2a0acc7330e75044e35085a11e221ad2007c00f02c2044c0ac824f09560adc03586bd219a3f3a15bc5950b3601ac15b82e3039e3f82171c06b1f150ade2cd806b1f160adc060806b002a3f7474142b782da039c01c81a322fd093e0358069001e37c20d9c5611bd50566007908102c2003c03584ad1fbd003e0b08159095612b4007910f0b36044c0ac816902c212ac01c800f0216165482480e708c21ba20acc11302c2003c0ac8167056d056642d8829001e0584089812b00de01b4034884b203e15242a585470d661a4c34b881b0c0a1b8431b865510b219b433785130952093c72181590b2e382a007c00f02260c1c0d9816900d20b8c72b43078226059c0d9c161004a0054240901f0d5a404a007c1b302c2044c01280150a26003c0b384811092407c28d85b110b2373434190130bb63c8c35e86b107260f7a0acc16706020562007c00f02c20c1c0b084ad00d2009400a84811b8e030400a909f23ba084c3198996801f0584256800f20ae165c25680691ca641d426d854912f10c1e2569056801f0584072808309da12b4069806d00d2017c01290571c3e165c83a81d90a92267c0078e5b099e13442aa861d0afe38a43e083070e011fc62c4859c82b303bc0e5810b00be05640d282008e6f1b7c35c472ba36609ea244c56903190566394872523ca1f3c2448158849f01b4034824f1c311ba60e5810b0e564794394820103463b3a230c0e70dd21184395c83f222106ce089812b0366053c034816100d61cac6f284ad0b36414a395c1b3022605a484241b383664212374d0cd018200547ee86bc8367058425681b301ce43c42cd904084eb1cdc12641b3822600e403b8161095a01bc85990f10b3606cc089806b10521ba48ec86eb02c212b401c806d00be40f47de908d0ff2072c0858159090a122413a86d483674334377872b022601ac2ca86bd0fe23e147df81cf0402068c0cb8e7b03663de23f8c11310521ba48ec816102161fc481f883f83b215240ac47f18226042c37491d90dd600e40b0806d00be1fc43fc81cb090a152424486d5211e09d613a87ce82c301bc8748113109a20fc2cd88a511a605a4414859702d201bc036805f21324474869911f060203ac93f81d902c13856197842a914b229421f806f0b36385470ed10b095e447270ac0d10182009400a8dcd06b618cc24048a5914a10fc06880cf0182008c10b86bd07f20b0c14c806f00d63f5483e90b51daa05a41698838932f033c060924a914b030400a91cf1376451c8ee483f80de413c42688a50226039c01c883f11a701bc0358fd4914b044c0ca81a300de427c76a483f8396468a3d0c1cb01ce468a0d9c0cf004206cc0c5471fa3761ca2387c1a301c2026a24dc03f0e1d0eae385871e85db1a5c2a3424f89523872089c24f21ca01bc03481131c9a0ade0348e4500d20adc171c59b1c1d0ade254904c8227093c0348e3b049e01bc0348e4d056e15ec0f9859d0226034c06090c70a55044e12780691b8e439412780691c8a038404182b721ca093c17181cf2102152427c806900be113402182ed053238bc180870502261e8424d42ed89520bb406980c100da01a472b91cd05490bb603580691be21524068806900460eac1768ddd1b8e0a6486c8e2f058622941688e2885db01a41768fd31bb90eae2a486bb00d2377470a85e1072a436445288d3048a265a171c24f00da01a470f424f80de01b4876909921f600f487682b7019e01bc035824f05c6166c1d580e7039e410c7a38fb90d7a20fc87f83f51f063f4c8d1900903323b0287fc021002a051a41fc06b00de3ee4073883ea087039c037806b004200547af8fd50d7a0e540a3883f832a468a1d5c06f209d0b8e87d84af21da0eaa127d0ed107e410c1278223043603440378015004642d483e82e3072e0b143158270907f439403790b2849f43ec01e84af21da0adc037806b00be008400a8fd5223a07642cd904f01ce05ac41480770dd61bbc399872b040206540a3837d072e0f64425907d107e055412784730da93a163178e84a1f74394876806f221543de40d86b8a1db12b425582b721ca01ac8878fcf0a92166c824816b1095439615b806b21ca151487684ad1df23dac2a4859b109605ac78d50ed80d215146ee449b8936003413b91e2a1cb151482150dd856644ca2f4c5e909614366010801507ea0fe40a350d190ca173a866c0d30182373429550c7818200547ee80ab214318c435e4fd38182005485047118d4a48448c342b780d21c4415b85951cb10ade15b87111fa6431c25480690a8a3912863c711209b01a472b4fd38e222136034806f1c991c46037806b0e2212bc25590c722363f4c2cb904d02d6216c42586a30d66204c3d9854d0a5e162442650c780de165488f4711856e1c442ca8545221e01bc256910a8e23151488844558e2249a21d5c06f22390ade0378f5f056e12b47b585951edd0e9e2b48fe4801f179c18786ff0f36126c007845708aa478c1d583a7217b1acc3df8812a17316c42ed45e98f4a) (ReplayFast.packedGroup 6 0x3efe0a192ec8fdb423c71c90c91f7e1fb481f52ed9d020e841b98032a5d7050c1d151e98ec247a2974c51b22594b9e1bd869c8237046c08e869ca5cb0de41e652e381460702970c74b01b6028c79f52df8a7a15b296ec53b09a143468688380a5b7338461c8153144d4b666228a3102a6340a96bcb6b0ae62dba96acd270ae634f2969d2d30ae62dbc8a08c4ea5a72dac8a08c4aa5a32f9c2b98be2a59f168c75352cd970215cc5cb52cb973215cc5c152c998224b1e2b98bfca2d30e0c1c3835f22d1303e2b98c0ea58b03e402552c394ba15cc52852c1974e091460f52bf9b5215cc6bd52bd84760a8295cc45b09454ad62d1860aa5630aa490282a28e070f7438152af8c6a1f9a955c6a51eb54aa612292a79f8e1a2c87b529fa51a0e6a721c6391c8549ee93d82dca537163436652978f021b1a94ac3fd1e2d0b8e2dd82e2a4ab16f492a52938af61b3287bd0f70b9524164828812915722ac7a9528d84a6098c019479389721e4a945c3dd073942762b98d708f1f1954784867d213a19ea379c78f0de543de3e890f69fb73f6c10d92a8a27b44f435c528981e219ac18291a6a17b1a9485e513da27a403a943c47502254a1625c83bc8f6b0e0c3da854ea0cf0d7c833528186be1aac38c527f82ee06fa93ec5a30c1949ee3aa87dca4ef4a5433847db865e44d43e4d26708491c5e3b0871680271f2400947a58fb61e9425b527588be1202939c42f256d49be31a86bca4631a8c918526b8af6153a933c6e10f15499635686c8a4c709942ee5261a3c2015c0e1525f865e19ba92dc50909a1496631b86c6a4ab0a0c3005253845247ea927c23b249b16c42ee524b8c5e42e2924c62f0bc147860df91e10385491e02882a49c7b16c471e524584ce178291cc32f0dbd48de139835f0d4a0eb2919c5e71ffd48c62d4863922c921160078844a44f45bc2ff52258a1247c2911c5a90c721832910c6a50d462eda90dc5b70471484635286a3187948261978424a3f70c4c16251f388da00ca100c137237208028f8c45d09a147be8b684d0a3db1ac414485b10bf9464e296868d232547a61ae8380a3cb206c28d901ca3bf18042fe850f22dd464e8c98546a3b718dc337446b88d617623dac7610f69476622e84d4a3ab0cbc12281fea10342041c351d3968e213c4f851cd9902213c53051c78c6e19f28dfc245172946f62d48daea377205c8d051b788de151a8d1c12b230d466e2db82550bb546462d49164a31f054c7dc518d8256151a8bfcbf70aee2a628bcc53500ba01642a3516d8c5e3fd236fc6df0d693d6e7ad8ee4a2d309145a350bd86be42f28b2c48d22ca1ada3c8c7911025459640d87d90bd5458e2d086a1227d45861af86a90f7d456e1ab8682a2a30d54220514f8d620f428a0c245216742cc89c512386ae4a6a88dc055015d445e122911586be0e023a1c4690e85441628580daa2031a4c2b647938f260ef2876c35f21d9431e1a590c6a1ff03e48e745c388d6170a87dc63707fa1b32876c23b0701439690182fa9e3b3c3c78e81991ce1436627f850b0cfd433627f84d08a0f118c28384d0a18f098417950b386be48e2850d17307060d7c618509f868e42668ae82a4a11b1ae440a876122e60e0c1af8c348c07180c35b50858d161842840d19b0d7121360488033028e213283ec3db0305415e08c8146a0a70ffc76c504d801e25d249bc00f126d25b6007896ca0870c9c21547fda4aa1ada3e6c7cd0ff940f614485fe867f0cfc33f501f8a2619b2804c5a90d4242f2119c2331ff13fd6235845d0bb13f7631b88289fa71a843c98e7c823f079408f818c9f8f48e435c4f11902e1ae275dc28b0551180e30188148a4703c42914e5f891e08cc91a4e43891a17aa716c7190fd6184270ec5a31015386613685de9c17077406d48c5801e23126f2c2610bc1265e13085da9303003c43a431b863e19f2117c22f06360b2a198c2ff066105e60e9817890470194411497981e238b2475c0651f8d02d60eb80b4904b038c412454b8a26152a24dc10d0935238e35d89808ff703b43fd448983d21222387c03f0e1d234e0ef815e919b047c7fa48c781f23f723fac3dd0fe91eae31587aa824f07a409348a5863a3aea440c3f51cbd217e30d91408e9b0c6c3a646758106021c444885f0cea2202431d1f910b3134429a884d88ba151a425c7f9125120ae14f8680800f179c00347f9810a021c24747ef848a0b6a3ebc7d7115218ac45747d78c6618b44d9472382560e1a33ac487048a19d43f7450d918e1f5c473850d0112020c466851b0ff2230c19788910c6618b446d88e308ea1c8a3fcc8cd0aee218c28683271d361fe420a87751176205c89c88ea8ff3021404383fd07d222fa3ebc62911c618bc46d84870fd61f5c2d188cd0b9211d4463450d8106021c28688e70c6218a4317889111c6236c24387ef0eaa0b62286c82b0102022404180871096238c3fc840d109a183c24386110c6e236c2cf86ad1dde18cc2fe85fb0d920a1c15b850d03de036c85180f71d7121363f487ff0fde1d543f587d71096238c041808705b2224431988db119a168c2e484e10ce11fe642588e3011218e43fc8e7c9097020c043862d11220b64466862b11b61d443aa88170fae201c475867109c2172434286b2907f10547e6482987fa3f323fcc7e90ffe19ba3e0c0f523d9)) (q (ReplayFast.packedGroup 6 0x22001c08300a24e3407f80f301fa07cc2ce807f0a7e1514779844907e20fbc22380691dc6042400686c51dce000c3a6822900130024764810d1ef10026004808310453b9e05f80330d861054027c37b08bd000e0048109010603f407f80bf00d200c4361804f0462000c411c1cb021604447818f0b1e1e3bf427882d52511000e006800301063b240d1810d1eea3ddc4118f729dc74e3407f80fd03e6167422386c5271a03fc07980fd03e614fc2a280510b3a3bcc928844907e20fbc35d84472642031c034939122621b0c11a4ec99dea3bc47758ee31df63b9c2768ec90392179c40c5391a7224e0c8fc539385a24a229c8c6210d321704094884ca4a307cc22483f10d76111c990859d018a10842b886c5082a19fc11b86230de2494477481a3271f2aac2b98aa6a4a3055c0b38f351e9218247a74ef383e64c8406187f1031d055e0e581569dd33bd47798eeb1dd23bec26d866b05a22e0a0abd25102ad399e0b38e66a1af021c17f82cf23513e9e7d78fa705fe0ce2844d0890752435a9c6c05122b94e2e0b18747018600648ae53658c564d929c4c06300ca0ec29c3c2f1270b48f415053838b1215b29c0c32302c14dfe11d90b2a6fb0174138537b84ca16c49bcc39b0d76176a9bbc1431b894dd628484ce9cc7146c23a866d1cc617229b9c4d70cd917a62f486b2a6df0fbc9b75371899a15aa8cbc3d7232d4dbe1eb817c869f0fc41a78444a6db017496f536b8bce43a2279c1dd0315125e2798453092d4da608681c9030108de16382c3046e187a9b3c16d02d63baa4cbc62d0b66265a9b2c5b30c414d8e328867ca6ab4d543c353618ca2188295ec32725794d7e02581c4a6bb18c48b8535b8d46467a9acc3ff26894d563b99344a6930d7c99f534586c20f9a482c90522754c5e255910e9dbb3b7435a524382d2059c707516986c21efa83fc06d00d60f641b886af07a140563b0836123261efa749c03d1d2601e27fdc36707fe0eb2647c631069e19f263cc69d0a820e82176c63305da177a637c235059525e610d924309212436182897888e315ec238470387de1c0a469c633262d1e1608b88d28297018c0a5464b8112192a22ac1c91ff50d360738454800b01dc002827a809f013c3c2433d869a0cf406d46f18de224343f89344921b2434631490f826245ca486d07f121e24346378c8f0a5231548b487350caa163c64384a5091a285c63786f1223e413c63c8e0d1faa05ac0b3908f24f23d7a63cd11f202a118463c91f90ac24462647d1690c6e32346378513191e45de3368edd227545a68bb8a1718de315483f8513121e24342948c8f0d46165436686c71dde0ff499b86930d22321c622848d22764d2440a881b103e1d843d1878d084e44b425a81fb08de05b455891690a8e050c5df5177a2ee4d543635177a6aa45da4d2c3f5134945de36686ad190e1a543498513191e31bc35186b310361e8c40a876120fe3154295912d018a030c23784750a8e3204095824f22ee30d48b98bbea0ff144c50b86f10b1a141427f85010d8e3bbc62a8c6f0d261a7c6478c87091a1acc40d88130f461ecc25a856b18f214bc83f8550a6af1ab433286c8a6ab16242b98c78a6a7057436653518c5e1e3c3b7534f8c6e19b29a3c3f50d794cf62c7859c8de3323c37893470d964cf41fe8c4503e6109c3c48817227631ba9a6c23b0b9d4d1e2c4934598f215cc6314797842a4cda378c69f0d5a321c6479345191a1bc463786910f2e2efc2cb86cd18aa18dc8b28ed70c5e09942ed4797991e1a7c9a28c8d26921adc40a87610de21a44487890d22d24d1c558859704161e5a8b4c38722d208ec640934b8c5e176a9a4c631186a1af41fa83f9177e2ac41b0934723394d16647933d188a1ab4643869f03e61ad440a881f0faa1d843c68e15168e4d1435e83f907ea2ac461a8bbf22e64d1e0988a168de3323c99e8c450d5a321c0f983fd0de246829a2c63319023b5c6318ea718a94d0e1978428a6830d8499fc13123391cd632c8734a67b084c558933b8aee318a99cc3191f254cde20c841701b54cd620b86c906323a6a999c21508894cc602b805b03794cbe310874d0c094cb604680910ae14cae349869502514ca6358828923bd16d62da847d0bb14c9e1598ff89bc705b40b38de2a48b18bc23f9244a64b0a0411c5323932215cc4d745f58bea1a72990c3f30426071298fc6b10c014c76462904d001e42cc47a531b81fe0aa27dfc47f1f7d4c6629a853923114c5e2db82590bb5195e327865705954c560ee9188a6070de48c4505f83c206f209dc3f7038a070409d93029c9f0dc472742d785660b5a776d0711d8e0b4c8544dd19dda382482f8dd09e533ca430651b9a37204da989c2cf08494c4623e85370a8d4c3e91a82cf1ff14c0e0468032a5bf0244981418983124b7a189c313058d4c3618983190c414c2e18982c2a6130acc1f2530784520b22982c1e723114c0e22e8032a1b3117486c84cea6030d3c17d447189ea11c297fc469099d06d61e881b5079906160c281bf03be04a297ec53d03124bec92d8570a5f715ac2b684d1031245aa97cc1870ad94bde35890c90d394bd60868178a5e70f44894c1230d3941d688f907522514bc6312865305854bbe1b9837500653efe1fb847d1f7d43261bb83790065423e6f885491c9940fe7d9854921a5) (q (ReplayFast.packedGroup 6 0x1e27d800688a7073407787048873199c28886ca88230c7c16543c18a0212921dfd13307fe1b9a1d3c28905450bf699b86ca85631a342a842af9d3a065c7474207833a3fa2102c1a3033a3fba0d9cedd0ce1000e2a28002813300dc04c417f8ae62a02084c5b30c564c3495040f387e6070205cc2350585000e05c810901c2000c0d3803f084208140bf808301e6165403f81b3119a07b410381c904061c9c8e486f508224da2103cdff1bf6380c03384ed07760efc6fe8df7039a0c348e141b381c2024c0f984211bda37a46e884ed036607340e48de71bbe10cc04681071bc6081c6f584db0e1e1be43d885210a4a003c33585171be5081e28483a6836700fc07082030e4e472437a809b09b637ac2848fe50aaa15a47f18dde81e714fc05c810901c2000c0d3809326421084102817f03e6020c2ce8f59040e37bc6f48dd1039e019c27c82030e4e1c948e487c50f9e06cc6ef82af0562379c18883031be603cc28284388563079c03942af839e14548a541b39bde05dc9b48fbb0365081e0f9859d1eb214fc05c80e10006069c01f842102fe020c4668fbb040e072410187270e4a472437a936920d2026c04c82b105fa019c3e782af1c6a158471c42fd9c96158472442b18976394427c8e48855f0b3417e82b1055e389c2b08e22855f0b0c016823507821d1a103c0e10006233405c817f007e069c04184211c0a37fc70081cf00ce114c10187290e4e1c9437a8fd101320bf41668e990dae086415782c31bf104260708003034e024c99080b9007e1084102817f03e6081c39487270e161bd409b849b01360424244859d1eb216140af874703d6373c1ed88048b0b108407082070e4a1f146f78ddf1bd2073c27c81910a2b15542c144898b2a49746f68ddf09b612246f5417f8842038405c803f034e05b40abc71f040d02e60f980e10006069c21085850b3a01fc05c872f006e05fc10187270dea026c0f9859d00fe00dc0bf80e10842080c39386f50132372441e81ed02ae14541ed8f4a82ff07240e585d5119a20ac77a4157859a00dc03081f30b3a01fc07080830842080c393872523921f3c17e8dc9107a233492e85d5005a04240bf82c303020ac40ab855513a93726210917c920b3dac2568f5e8e5f03840018ddc817307cc2ce857b01264c8421089d115be2bac4828dd90e5e372405c815307b62a92397c07f1baa13b407088cd24ba372c08481c904061c9c39791c90f620604290855509b6375c4eac5091fc924160b586a303e61fc4570852f12091616070800301264c840d384211d2a23342ca8ec91d1a080c4ea87251b92376c3e284f90a9216124eac8cd1ce2275476fc16b1df139c64668f591ce23be2764c8cd1eb237547788ea9806e1e8274ac42101c2069c78681c904061c9c8e48ea91df204440c085552296165474a4ea9884203840d38f0d0392080c39391c90b2a11848a58e9503023a660848eb10e8d3a567b785611ecd3a360e781cb1ded39c67b785491ebd39b611a91309ccf49b419a4e65839a3dea21cc43922f604142954e1b8d4a1a8c6264dcf8186035c295490d89fe47c241ec16b208e20ae2568ef09047062c410c01902191df601780190c9318ac24045d59e0e3c2c2568dca87930d9c1f3433186ba0f9a0fac1e9031507b60f6816281e74d9c6f18dce817307cc6e8404f829e20d2001c1f3271a030c07e80032716057c1ed8379005a112422383ef07e20f241e392f3054600362ea937c800707cc9c680ff01e61514990859d00fe03f42108003052e0a74027882b066200347a182051f65003605c864900ca0c04006877d03ea3d823bec1a3040a386c7cc41f59eda3c9c2768820801b0c0403280830efa179c27d8fff03ea20840068f951d923c923bec30100ca1df40d182051c363e423becf211eba13c441046498c921df479682051f391df6182808300ce13ec41081f520b919267d182051e6107d618291a4817317fc0e5877d01723f540fa8fa08173072c05c8f950c923bd23bec1cb01723e6477d864983461dea0fac5e70cd62c640fa8a68866317fc75e8eaf1daa39bc76f8ee10cd6179c53481671d05087610e82cf0ef908160858ec882af3cec26d8f38821b00bc240404f83e64e3407f859d01fa0434027400980121202086c6bb0d8a1112027c1f3271a03fc0288003018a031c2ce829d07ba0f6c07e86830d7e002424090b90c92199a004c031005e013a001c1f3271a03fc07985452642167407e8449088e0fbc77980030d8a108473d81cb1cce3aa410281570e521cb4385875d021a00247328e6d121a39c2004c1970011043674a8e8d121a3a62004c9e1139204dc02290b2800701449c680ff01e603f40f9859d00fe14fc2a28ef308920fc41f786bb088e4c8406380c500d2108400187f10d861b1433f800906620b0c7f28823021a3ba2411c06303963b2441182030e5a1d7479e8f4b121a3d3a411c08303e6066478e8f031e163c042789392866307cc10c8231046a208c0e58ec91fca20f40cc8f1d1dfe3c0c7858f011e0e402c2788330907b072c10191d1046200c47f284810b6e1a741ae883d02a63d247a38f4f1fb23caa41ec9e1107a2722764c1cb02ce068c01f91b90409208e0418ec9021b068c7bc81c904061cb43ae8faf1f863ef43358fa68013020c0f984470212003477382310456) (ReplayFast.packedGroup 6 0x44c23791a1102a405440943858b9621941c250218106018406f90b69f3719740d086270c5a1d3273bc6af036939d620882f08127024c73a8e768e2f054c38b438586c20e1270bd0211f3605ac70b50618542417e190828a9f2310547c8505d8dce1b2a825c6e123b5411e1fe86ce8f3b18ac3ce503386ce202a702c2450faa1d8470285caa05f018c0308172a04f4c640de502586a6112280cc1410a8a47ca347c5a10d4e1a3a7e5c36121a13e96356858d0cc61b1a7c6c6a124251b9e22184410dce1b2216ac8bd1f95024e0498e751f1a0b547d24e11806e01040218e10a00710bc8b74fff864245227f4c0c524153f9e16a82d120c13f8e07a80ac9fb31ab43654fd1a2ce1b2a756c4ff099d13d627a8eac80a7070402981be9f8b0acc9114fc38c1a1ddc1f2426b87ea09ac976418d823206327decea509be41227d7c05321fd1c5e098816f0e2e461a7d3c42f09453e8e314862d06b53e7628d92769eef162c97c4f35a4f6172a6fdc4fd0bb9360e32886c89b030ffc0fd8ed8997f14dc9944c69868637ea529c5dd0bc21a6435d83a0932b0fbc9b78059232d264e0fd8fa8833f1a8c7bb899318021a94634869f0d921a846c086c70b1e0a247bc83d906e20f440c98b87197e057c01692f3022e44c42dc8dc51b062be41598ffd033e3cd24c9cf770d461a846c086a518d247b46bf869f0d92105467e86c70b1e163420d83fd14a626544c992a91f522e1c0fd92e115f13e661fc81be9f2b1ae40b786e310393dee86d90a907c240322f9c5f307a13de61fa825d02f93dde7bc8f770caa3dec6c24f9187de0dc49b783d724761102397c72f05493dee3518f7b1b053e3e15990a89f130cbc9a192670cdd3dee31b86a30d0a1ae440a881b0fd21b84305866d09b235527bcc6a10d4636027bbc6a30d4219746c04f75805e00740a34f73812201b419191049e7702442848f889d573cec75e8eab059e3ae27b7c6bb08811de61f987789edb020c17f82d1234d3dae318852a8dfb1bf41c04f678c7219b27b0c63726c91ce61fb87389ebb0fdc34a86930286151c1d0846f26993d6634a928a9e9f09a40a283a09e9707ec197902f206618248134f498d321a441e64f478c66098485c4f43864a3f1279ec3f308893cee79d90a305a641aa79dc2d505a2419279cc1e720bd3cc618c867706b53cb61f791969e4f17dc1e947a78f4e1d5a3cec5b30bbd17d60828f268447088c9194497885a1af20adc15b0f3a125a2f9c5f30be9186e360861b0d393cae36386910c3d3c9e18c922c8f6300748ae45218f62148209ac4a902693c960f581648cd70c8c28786668a4719ac2914f21824244a278ec06901fa036a3e7c1cd06061f3a72ac45f1ca93c561fc80a303893c3e1ab868301fe0aaa786c5751ac1389e318834b1c4d1e468d087911cf13c2e8ee81bc9e0f05841554e798b4217ba73ace7505a60b3c73c4e759cea0b447c742078dca3c1c1038f149e0f108c1038f3c9e073edc718446588ca151a780ca590ae6292224fc58d093d3bfe1bd869c9dfb3e2c82590249df709145ec4ef98956412277bc0ff24f1392e72582a49dd3312c2bb8aa49dcf12b42548e449d93095437445fb8b6219543568ee70bf53ade2d18e9f8d4a419a745d3550849227e14482a890e321c444f494b802e00a41388ee91d9125061598931865e0efa48cd139230a44ca438c8711296250449d813b123121f6045808f0c623a7a09dc2b30122022c047808d012e3adc74584bf02f624c200fc01f011600ac00b802907c621ac46c813b10f93bd6435887c9127224c43c49558ae625524bfc97f0ae6268a779c3e312aa15cc4b048d991b215cc4674ef18116023c8574ee9802e00a47744ec987f23b22775c3f70286210a441c9a30aea220a774c34b04e13b9e066802b22dd3b8e048808f1fcd3b8634a86990bf53b7615983be9d93022c047901885731aac0a982b89d3b14bc8b04e99856624d274ac53f0d393a3e06580c910fe107a380c6950e013a3644785771321260e4c18573134d39c601580170901399e3588e6688cf0fc42334e678512180434c83cc812b0f6c04a47298d5a16e43944e518d221a549bc437b806200bc1bd465785120d2c31882a5247a0bc4341867d01fe195c725c01b22b939261f78e809c731a8c7ad41f58ae207d42b54e35811e024403d4e198c6611fc70c4e2787ea0974179412f86ca04bc1c14e238ac2304a112c21b044a0e02702c68b0701380e07c8e0189fe14aa6ffd1b50b9137f62d091609bf7196c33e4df986c237de15983ea9be718b42dc86209bdf42447e083a921b537b61ee91509bd718e49b98e7c9baf168c6eb86b49bd320546e588129bc7060c6efd2e524b9376e14488fb8cba16e447d4dd988de464a6ebc815102637567ad8dcb88de40526e4c3cd07a207ac979815e91f71ab42fe48c787e21054233483d8ae20c1c2b5482b884a201631b88fa8e5f08ec87b47298cba17ea393c01b243d1c7e28d910e8e1f03a4934470ba31a0e12382c2610c66176a373c51126711756317867a8ad301842b4436386c60e0a2c2cb31179a0acc60d456980c6019c6f445258d76070224dce6724d10abe2b98aec8403042c0e58200840f126c10382ae823b046408e856c82fb0f640be45178c9e068228ac1bd118e06fa24dc1a3055d122604380852005)))) (q (q (ReplayFast.packedGroup 6 0x25d4397896b07ee254c4b2891b0d2e1a6c41b911d18f12596007872f12d6008c38a800f07b223d44ba913912e220543ea8f8512ca09944b64f85828626e4089823b08de373639c895f8d36151a4a9c715001e25d41ec88f5227220543ea86950e7208ec13289b912c9246e1fb81430a8e373435e40238e5e003c4b58845118a3e14095813110ea003c4ba86a10d6e204c40a87610faa009400a8023123648d41b0823b20e644344a9857312be14d437492faa21b1a8400789650b421efc2f89192a0e7033c01085970b1246247cc80cf0182008400a858923123c2a809c633228d3e16007872f12d625d435086b7102a1d84462917312351cbe397904c9b83097439c472f8e5e003c4ac472f801e01bc03680692276206c37085ff0c6e37043568971202618044b2859f0cde0c9c397496d80da01a437482a51f0a25b2800c62d0d793e1619388489db30ffc989913291f307ec5ef48498d4218e45994835909215dc41a486790ce15dc47c4e178a5e153a38ac93700da01ac034800f209a40042379073221a44ac4c0884503f6385c7c2871511ea0ea476c510d918a41cc826910d0256003c4ac935b123541ce800846f209a003c49b80cf018207cc10b871511ea44ac83988c4a257050c1fb85470d360e7288ec23b22c62592800c937200244740f9904d0e2b01ac036818307fa003c38a89589e0701ac0348f02a003447442281f3001e23d4826893712b2054c800891aa23b01ac034910d0a8a38c47db8844a21b01ac0348dd110894426829891aa0e71a9435b88150ec201b4034835f07024af43fe506da0da179c83951038c624d1a85fc3fd00da01ac6f7420f841e4b8a47ec6a30d4a23f2847c6ab1a6d395e99b905c8a97152c72b93172239420e30f8625063e02e2773c31d221d152e2a58ee71c9940c60fe87fd01d205d2810c63b0a3219b2803c6391fc344343364e0ba212440c30490ac83a3447c82c90bf2256420c72c8fe109f607422b2c08d1c15068e76381a320810f3e2b2850925fd063604683cf1cfe06320ccd0311d7a0664803415b8a92056a7f5c5731add3ece89b85469f173e2c7e484231f653f5e03384fb23e939fe34e8e4f8a7a14ec01948bd87fe2b22234c4691c9d0b5645e82d51cfe138c7eb4f87820210dc1ad4f718d6a20543f48b33059e183210ec6a10c72468424191631666206c10e86e101e219b2732c0d7099d202606180c50b12093c366430ba11e39620e8c30b101107260e481d10396075c7f541c99cca07240e98f869ccb39947b84de187ea37827d8cfb103890aee0b49020826b1d348d683cc80fb04d415d807ca21b135c30551079e261aca87cc6a11eb5120e8d084832445425688990b10c124432291cecb22124254867910721f2020c18784e30a4548b60e781d91f153e8603180651f41487e692857715c51c5e5b689e716762c9c38b8a7aa42743d49b590908a4713c42914f6f9ede1e5c22446e79d6210541eb86e69b8b0f646e2520b8d3614dc29c928d0e71480e34a86990bf947ce7ba8862a3e3168475351db8d5e47462c486caa39305dc9c151c38ae62c32174c6bb0696098437482e90cf91dc60bd87709bcb15d460542e987f21aec1308de511be234c174477187fe1dc48be505188561ff43c3868720a146e632e81a0a36b2ae40988a1aa34f01ec9b291a58a16133a8cbc2610696492433e88d30dd2237c174c2e91ce946360f08fd099e3022c1784ad1a4060bc2566ccf115a215cc5664cf18aea15dc67851858aea2a8a3c8c6a10f2145f61ff83c8a2f73c6c9218f8aa06b0d847304fb583ce3f427a2cf45206a059c7da51779042151a8b3c82103e9452e799856aa253079c04f510f8d2a1a6c6374f2582423c92882c6990d2a1a6c11a822f082217f287fc125032137562d18dd4a10f02e43134f9b8b723e6a73cc6a11cf13d3e01690868f1f1e3c3b7413589da04d2335c5f70cd53cc61fa8f4e918f0414798422d87b6231a006c22d0019439e0cb9368a1a318a49b0507d8c6241f228bc62b255907963148516832707940c950c78c524bc285bc6a322c9421e00c92fc8f1f37043c7507d87e24c02834c633218d119622d8464a03b3c1c1544f1982262c1a611c0f505cd0266168809888bb015c22e84809843421c8734c1b8d221a647d34c17828204f41714c0f9e123ffc3b74c07a0be0a925fdc63723d92fb61ff8bce97bf054c7ca47a59d4e11d43d24bcf86ce20325dfc2850512199a1a7cc0f069d2cce78c86b4953b04ac93f4a0787b61de2472c4a920d12386144907c829b05440a691c4869f308c470834f18422fb428d8bfa91c323845df86af0d8e18dc603834f22ee3082470c8e10c6e0d3c6109139203a206a470c6cd1dde306c8d088130ed2281c60383fd101a0d9c5e7434f981e3c2460d8bfb17da301c61190af069e11bc23a8c170bb21a8c2cf869124b245921a7cc23180e0d3c5ef913b10361e8c8578c0f1e12306c5f686a3225a144c2ce868303e60c9c3fe434fa15e451447288e1215e42dc54e8bfb181e3c2460d8bed11c223942ce85270a524cdc1a78c0707822ccc056848d012e3b5285bc59b042a083439a843d0cfd42be3178c1717f62fb46078f09250e306a835c323055141a62d085eaa0cf054c73d4c0f97f6162460750658b1e16341a286c50e6a085422348658d42) (ReplayFast.packedGroup 6 0x3d34879815b1f820f141e3906482b70764085815aa11f3e2420d884320e61abc1d983b920c941fe6758fa91aa524064748901192541ce3cc874b2532036a832c8430d8e094435e862d1f123e94285849904be070c98c91832609097e91e82eb05490946128825f24ea003a4b3c3df12cd3e260648f5d81aa21424b3c41f018a0c844b1c317256109d6110814307ee3bac13a89630b12163c826810d8a8e165c0e281bf00ae04348c449638d961b3434a869f0c6e3d7439c87d10faa206c3ff825d0d6a33b46a9925f16ed09d613a885b828616242c78dc507ee3bac0a1841f018a216c82685470b2e4d7a42dc3f7028609741d0859710b509d60a18dc504e923a67d48f8916ed09d61fb86bd1dd6050c826854708ae3bbc13a863507ee1af4775877d0e4e44c422b86c70d2a1a4439c8fb10c4d115e360832510a23f4213ac25d0c5a0e8434a86c71fa20c9406b86668443329c6a38d4519ca28ec8328be906c234bc351896712c644ec40a8813103e46743b087730f661e34095812d026648d447483fd07fe314435786cb0af6162469c852f101615342a7822108ae48fc36c8e1504e923a69a2842711d21092832cd2f194e28ec0a18d472276204c3b4907307fe4192839cbcf20cb3714628505d8b1e0d149998734868b0d641a2505b8cee1b321a2c3450e6a4a6a7c9c3531f253ece07b80ac801f003c7d94565801e15920c6c00f0319395e0078e569cff003c73f4e4f801e393a826c00f2415305e0078c16a08f003c832503b801e417280fc00f22454066007901884d7003c1354dfb801e37ea79dc00f1e751e66007879885c7003c1714fbf801e479a72ac00f1ca93ec6007936c8beb003c2fa4f43801e3d0a7cdc00f25ed13f600784fc9f27003c94e42fd801e0bf27c8c00f26a104260078108867b003c19e4f85801e4cda3cbc00f0f2d1cd600787349edf003c96f4f61801e4a5a79ac00f25dd3c860078fbe9e07003c8644e93801e4b8273dc00f25192136007884c9c87003c7c94337801e0cda3a5c00f0e951e060078780881f003c20741b9801e06e21a2c00f0689036e00780da8067003c0194dcd801e44da3f0c7e90fc1267e314878e931b16249c192dd0add26062bf80ad01ee19fa4bac7450c0919e600783f30b120f8c8d886bd0cf214a429393371d35242e328890a92e31f94067496d801e1abc365841d252d25661fb8944922719442c4890b819e0da495d86930d5e43444de938292130d9c5e786ab235d24065ad8bd306c2091470290630ffe1c5467348fd80e615ba428c00f01ae373c3cc471b8b460acc42844558c6e411a0c0c36722fa0ffc78b8455084e04440cd81810e3615e247ac00f0d5a3e9417e48e982ee0cbc0f98f9916e123162c480cf1e12194465490f9195522d634a869906e6360c89890d0911b3c2436386af18a521d61658411063a1b22433cf7918a1216e75181be83ff0ffc0ff48558e8a4cba38cc3670b460acc1f587750e321aac670444987ba0fbc1a3825d089121461b383e50eea423c38c47c180ae1f0241cc00f107121163578f909073084c79f80c301ae163c17e433f801e127c207833e906b0c7411b83cf1cd901f6951807d21a120b61b386a50e311f2625f890a8f7715cc69c46e7801e1abc37344499bc20aac90684488e2f003c7d291710426083c0298525266e26ec2224715801e1ab47778fa50d9618dc192901f0f31192639488fb22aa3e6a1e7c69325fe0f3c82d4619801e1aec72b83531edd11362dc865d0c4d0f2e2bb85751a450dae0078e4f26e200ca1b4c5890d2e1a442b58619019d0bd64fd8245147507e6548824515c5053e5ad89e70e2e07ec53d40d38d3a034600783ca819f162436340c1801e4a7a053d25f065e1f2204fce1524ce497a03ec5bf26e901be1568f6080db18a49b1406b8cba3bba034d3150389017e0e68b3303660c4427880ef2135013e2a4807c804b47943594023820a4a0a010cf2102bd00562d48e42801f1c5401083f30182084c35e800f0046050c7d883a2801f1c541ee88c5001e0f6c47a835f209a1a94034802107e61af41098015233a04ac4dd81c480431c54034805f002a00840278147108a053c21b859706aa034c0688025087a3f6436586cd0d26199c324854680bf20d402f871507b623f4007804f11ea003c43a93491189017e00a8021009e051c06080690e2a0d1c053885b116a2234474813103f239ba027c0690e2a01ac1ee805f1e5a013c42d899f1226053c0a98437217e3f22027c0690e2a0f741f7805f074601b403787bb0e02033c04f823b0fea3cb447e804f086e436c85f890105ea2422027c0690e2a0d1c193814f009e20e442888550b423cd4102c205034e3c6a02fd07f002a1c541ee80c100d20d1c053806b00be216c45a888d133e244c0a98e7b03f3025c4c6405f91fa1adc409881d0ed21b8c4338835001e04ac38a83dd07de07e402f887483f3003c0f9816f02a6256202fc715001e04ac02f903b088615141fe882d12b23c0c4068153089a0dac1b4816f02e207e4749406992da1c540368069054a0aa411d83db263925b638a806d00d20f74154496b87e647fa4b2c95f0741254e0a18dcc926f18b431047b582a60d7c3da491b8c72497a397c6670d8d1c5638a800f126e211401183d911ea25d4397898103f64422397c00f0046)) (q (ReplayFast.packedGroup 6 0x12f410983f3035e028c17782eb0e2e11147c2909f0b1a088265fc21307e61af49908f99014a0bac2228419263200242a348078c5a12f45f28bf1069e1a8c4038f5b0b46205440d87e90dc2401c5f586ad1f4a1c5499a85890b1e3a4a5dfc04308ba084c6538d471a5e34945f486a3233e04ac2b993211a7216243f88e030931117625e821307e61af40a193211f323c5417782eb1c92254c222845d1f0a4c142c6849896e734b42b98d2092e711bc4b3d19321791eee3dd8d248f9b0acc31c92230f9a497a484c9e716e62cec5b685a107fe24224b1c41b26ad1ed635587b492730ffc8be89019e0a2f3a463cc29169a45045e148179c361aca1dacca7076a350a403cbf122762f92342ceab25ad116632e91428853115c9538caf1a9a0f1e1b09062876b35146728c5112822dc213ac1131eb63522118c3c717e10886118828b20be0c8c36740fd854e03f415141ff854e0a8c02880fd81fa45720bccd471a8a33945b88d410d4205e20e5d16321ee352c6738b730d0a05e61978b328223050c6e2410d994e32bc89e8caa80ff0dec801404384ea01fc09581cb021a010c2c7813d02be050411081110d5e3f340bc80c526ae0c64191866122ba0f54152835d0476115c73092a71aa105e61108275008601fc09581cb021a04442c4858f027a46240af858d1d2605e40c190db1f821d344038f7b192505e62c7812b039616342c48e930d5e05040bc83b50502373421441798b1e04ac0e5858d0b123a4c357813d02be0f541ae817911f611620bcc58f0256072c2c685891d264b440ff86850b4246746a6411184ea01fc09581cb021a010c2c4858f027a46240af81410b1a06541ef90db1f82403403192db0222201c062935722ba02f471d90e9102e43d427d88c70e7a0c5485490cb01d205e2463cdef21224dac6294817863241aa403c1950e96036c820842321963c7407b8e3b1d523b1a22cc1ff0b464b520e5c91d12ee25749ad88c8821b0884021810d00fe04f40a0812b04ea15040e5445797e2458c5f541cb8b1e163420d80db01ba1d2c2c48e930d8a1b0c8c4815f1cda122421483c30766480c781904121223f0487a80bd0896072c187936b1fae43a2214c69d0b3e07fe9688385048a2d345bb935b16d90436021858f04ea0f7c463407f808609d4110810d100e115c0ff804304ea0884357810d08b2205c144807f0d2e32fa03fc547085201fc38044599f9a1abc2c780c5050a0c6422c86970d3600841ea44598d5e151c214938d06ee116240bcfcd0d5e04342c785890b1a143c21c874b01b61aec40b86970d3614e429b9027004202841ea82810065205e2a380b908521a641bb8379260618949988f6e83ff115c0218275032a0f7c0f685970b2a41040ff80ef21e1184e1518f1d054d07fe7a68fc121b6410496d81670402108c50d89fb141e01140ff410d8b1e162408644578086163c2c4858d04ea088436186c5102e240420d850f0d76106c22b86130052023c00b808b114209c477646138836115c3a580db208224e43099027050202846e649399e9a0e94736842921520f0c1e2930321223f04806816723ad240640b80430b1e231e7ff841f018a258a086c3f9021a4c642cb81be902f010c36286c30b1e16242c6827504420f7c1dc841b0766115c28786bb0852184c403c97711924aa445046138d2e1d2c06d9027247a03dc15292ff0476187c2a48caf17e240d46a84549a27a4b52214c5470d3a11bc2cf85c90fba1f443b3881b0d7232bc2148bf08a1f210c086874b263206fa22bc3f910863a4a214d235078f09145bb404384ea010c7ec86cb0d9a0f4c34986af07be436c87990e902b63f047f681630ea6383406a80d70416151c0de87991f324b120add2db0a92328c1ff8c4c81a71d0491e81c4808710a40ad81b70b3a3bdc2a281bb04ea065402186c701a6141405f852a80871abc1ef918b20823b1c8718e3b1f82010c3d040d38852056c0db859d1dee05041fc82750d8e231c22b80d305520aac140827081a710a409e85410d8e115c0a083b301a60f1a214c15b07f20ff421486af0d8e18dc28784290d5e1b1c20d841d02b60fe413a88070f321d2c06d80ff0bea03e481385470e4e4df415583b90c25201e31b822102b60fe41fe82750a0a16740f9890120fd184e3cc874b01b603fc2fa80f9204e151c3938459a6fa0a92214c15b07f20ff413a83df2316259c74780d501ae078479c8799247a144c6e88a2714821f6c4f3415b8d7a3e241fe827512ce1abc363863702b610a422c850f927225cc05388a088b31af40ad84291f12050413a89670d5e1b1c20d85450a82143c309869906ee0f0c7818271100e142c22c48078f32036c07f88c70541184e34e86130c69143e13a8f8912ce1abc363854107660f1c309869c88533bcc31682cd1f1204f40af827512ce1abc363841b0a8a15041e384291cee1a641bb88070a16143c80c48078f32036c07f85f5055110a65df866b0a0a43a48798fc121c61674878804f04fe3b1a1e3c6af0d8e15040a0812b0c6e106c1fe827504420ecc1dc869d0b3e305c33380c70a0a45742ce81f320fe0e1411d82a5064e19bc4008807102e1e3435c842919d90e1687b8caf070a2fc20adc2751f12259c35786c70c6e106c1d283fd0442210c839850b0a0a143c2ce81f320fe240484790ef21d2) (q (ReplayFast.packedGroup 6 0x2bc10c8635009a15ec3618589060e32fc35b88150e9e1dcc3dc8c0704ea0ed489981a70226314a1dac2ad1d22189c25c83ff07c231343898c4e84eb2ae42bb8ca0834f09d419382d90ffa139c0d38adc84eb0ed48998c5704ea2a921daccad157209d61978198809b16743668dcf083e031402640a780861ab490f81790d3e1a4434a8693009e151c2378727104208641da827519da354c6a68d5102b618e405343b588de0ed42c489d50c3e189c35d82ad074208ec2e787dd0fa21d5440d86b319da44bc6a943b58b3a1b346e7913103163eec31342198d2618dc35f859d1b9e062c9c18684806b05741ef8043112600d42a08395028a04fc1c5869d0d7a034431a40358086013c0e5858f0b12063c0ae82190d9218dc01a83b5008617cc23785470a5a05e42a48caf18b235440ad871a82f32d345ad8a7b16ee2cec6c089e6806b18dc02186070cba19840bc85230a5a151c05c872713aa0a2c01a86ed0a92156c69f46ed8ab62dba291c5230d0b32fc2a4ce1b0d66206c3708c0724be32b45208c571b022ba2291cb4d12122d6a10cc04311260f7c02781cb03da163c2c4818f0432057420f80c5063a0c5c056868484330e2413182531b9a003c0948e5482bb0f7c0218893009e0fd49a3825d0c5a3a0437b87470a8a15040a2838b11d21a4434f86ad0f0a057490f86cd0b1a16542c4858f09a60c1c05e85f308da07240198219057b0cec1a480da843332fc1ef838b04ba0b341be88930432037437680db057a0bc210cc219113e0a5c91e8fa10472148c15686b3102a1fa42a492d50092121c1de927d049613dc188873324ad227e152873d113d32fe57585751a7d227e44f8c07959615d4671489f8a924b540248e0b04961ccc37580791c5e108c707415d8d5a1afc2ce850502ba227c33347858f0a1b0c5dfcdcf0b3923a60a2854107ea097474093470c5a31e40e582e30b1a163c3c286c908720c6444f8c6f0cce0bc404582e2913f031419190988f0b107c062831d062e1bb417846f7809e010c1d089650d2a11bc0e585890be5186e2bb8d288be7487c2148e1b1eb64b520e5c59d1b9e3f420adccaf19da0ffc62c404f8086013c2cb8fe922b2072c128815b1fb2078410b841f01f6227a128c6cd03c2093a0adc043009e165c0e58fe922b207cc31b8251241a0aa478386af02b61b2a128c043009e165c0e58fe922b2094436586930d5e151c39387411d75094631b8043009e07cc0adc3fd02b5072e0218fe922b208847f181f304a21b2c7ec86cd0d261a5434886af0cce18dc1ef815b039617cc90683971d561d3415245f3969a2d6c1ff8b3a839705e402185470e4e208416184f327063f9431286bb074208ec0e584299a5615dc5754251808607cc1fe81e1049e18dc0add07f11d22b2c086c57719bd013e0868597009e1b2c7ec86cd0d5e0f4c87990db21d2056c8458fc0809f010c7f4859b0b2e04340f08251049e085c20f85450a8209fc3c286c1018e04040278c6f0cce0bc47a085f2809f0b3403583d321d23b1c87990f11f82013c871410d80863fa42cb810d0d963f6436686af07be4d1c31686670443031c06b8216821b010c37b8541013a4e0c13f812b0b2e3fa40f0824f042e107c360810107661a742cf842918de0bc411d839704420432214c62d00d6186c9a382f1047610a237bc59704a21b2c34a86af07be0fd437b4429a5a210a48408d4690a30f0c150425183c2010c10b80c5083e040407d80bf10a21abc15582a907860942428c41f0d5e0ecc1dc82510549074609381d09073034431344d79072214426d84d71d7d214686f84e31d8520e676290eb09be43820e8c1d10d9513ae20a8e8f1f0911762c784578cce1b321c2d3052312070e2c786ca80d301a40e14221870a351c17b8be883a31264982404380860fcc35e821303a218d422e82210d261a7c35786ad0a1e04ac09e8141107216249c187f1030e126432384ff0c2e14ac08284eb08ae10a4118919f118d115e593845704763aaa41cc213107246c42c786c323123a6c07980f71d0d20e66e780ab100f4624079450f84260fcc9908547258a012c8d887f1018a030c063850e844311741f986bd0c6a088409e8141177e1504403858f097a03441f986bd266a084c05c869d10a20dec751841510712efe2c480cf0c2a1262428c4bd01a2084c403858d0b1e3b4c75186c5107303cc4dd8e9a900f084c8d886cb01564c1407944eb994e351c5f48e1b233d11761f986bd0c6a050c7ac8221897a0fcc35e933508ba16342c4822088bb1b1c428865f20e50bbe2c682218b1e143a0e8c04307e61af422e883904420744349869f0d5a32b46a98bef180e04ac8cf420f882e3a4a0e8c04308ba0fcc35e8bbf03a2201c5f141d180860fcc35e845d1072088434986ad180e32fc8d88ef71b9e1d4c09e812b0c5a12f40e893830932191c27f84d10a560cf401880c505960bc411d842883a346c41e082cd04260fcc21091891e7e083c17782eb05ca14ac24484eb0a0a10a40e8922d1a5a328c17b8d369a5b15a4185903f01d246a486b8305218132fe25e858d0b1e1b0c19e8e9a980f084c1f993210a8e48f417782eb0e4e301c2224839897a10547588e9b0b1a163c19e422188ba0fcc35e862d097a084c65f81410a82088441c85890fe2033c24c85051e661c5e77f84d08443) (ReplayFast.packedGroup 6 0x1ddc1de43c99c362dbc5ba8b3b0a6a16249c1849902ee12e435988150ee61fa41e490fb25690bd69ae88451c360f2c17a84010aea2b7a200c3670a5e15d456e8ae7097e168c1598e2c85eb15cc6254275857209d2177ceb1107e0f6c82342b9806a013c9ae82190cf20fcc0539145128a0ae417792d305e90f2e2b98b6a85eb2f945938be317ce42bc5d9852f0812168c41687ea85df328c5a68ca5178632ac614852f048a3ada15cc3f3097a1054758905d107d086610c8be9194e0ae45718d2f0d460d8499f8a3a857334bc3518ca704322fa41b0804f006a19e411383f31a4a34e45b88a3b0d7a25142978d43056612fc71685a91a821ab432a8f09266a20fc2bd82ef18a204ac3da4219809e00d490f80a7a2060fbc33c82130286143c0df86930a720e12027c04f014e290a0adc3cb080103c62d08864814f029c0278035143603c44f3822713a215dc51a40f193f6211c51d803505ea48d48b1875f147a48543b7878f07fa18a47fc82b3147d029e05380352206013c51b86a31476279c50d857502b628e451f858909320acc3c940a7809e00d48818a2713a2286c4f380a70be6256440a8a0f147e1dcc86e40a7809e44ec51b404f809e15dc695804f0aee00d40789103014d03c6027815b0aee03c4690913b102a1fa42bb83cb19422dac693858905664a1424c415b806a244c1e540f1809e065490f40a799422f8c10c8d2080fb0acc93e404f80fa013c5758acb15be44ec4098769102a1d843518a9115c600d455c923517da08ec0fc8aa514f6195c201404f81e20e940538035044e013c5bb8bf102b634dc88b835f0571013e07886a5074a029c01a82272272231c40a88130ee61da43d9804f0a9a2d6c8a08bd28a9b2fb48998b6d056634ca027c367074a00d432886291226013c3488621055a44cc1f58ce125b605e467140f1814e00d41138ef301e21abc4b6804f0b1215345bb823117e232bc6a88d3f246a0acc3b28e5f0fbe157c1de454d806a089c2a680351de6186c4b6858925aa0acc373881522762dca373c7730fd249f41de86371f9a0ff47fc83e90abe2f9a30dd2a91785153659388a116da2dd45a6896d0d4644ec2d183610b12204c3df852f16dd03c65d98b3b185215341228f12814f25a4053407d80fa2bac5658adf2276205440987730fd21da40788aa517da2ae2078c03522061abc53d8ae3006a2ae40278ae7056649f41de86371f9a033c1fe8ae10abe0fa203ec0352206050c1fb8eeb12b2029c2f9904d01e2151c237926102ee186c5bb8caf00fa34da30dd139022620543b9861b06ce45f41f58b5b056633a230dcca1195215cc35688c5194903c60788c588be73bac1fb814312da162442d82ef034f196c7e640f19dd6050c8268c4b0a8e15cc2378c4f02263ddc2c487811119029e01a8ce51a8e34bc89d87bb102616243b48ca712da2fb4628407d92720d9c67485a30e320acc80b852f07d618dc67187750b121db436683fd179d013e32886291226360c3638043906a01f201ac043006a186c5744035808600d402785f3014e03c42bb8d2b0d4a15dc5f19349146903c65758a910d4a0d7c35a92a9102a29ec3b091710c5a2b9c2d18f5b1bb2202a053c0350fce17cc1d2804f0842069c0538577079614d49c1858902ee126425c8817102a206c3b987e90dc21b9c7ec86cd0c6e185495a866f0cda32ac6a480f106ce0fac81191628dcf05dc1fe83c91941029e01a85f30086274456f8153014e2b8429a938301620f747e045f3809e00d402185f31d6216241e585f30b9e2bac548822d255229ea2f9c5cf17662a9462c8e1b18520d8499f8a0e8b9f173c2ba83ef0be63ac437386858b1225822f9c5cf0aee312a2e7c3ef10f21b9c55241a79a6e290c0218aeb12ee00d41f786e718b2054c2e78caf034e0f7481d84430d2a08341ce816313363e022e7c977006a0fbc3738c591a6e290c0218aeb07fa32bc0d389010791069e0bb817b034e34fa2add1b90d5a21522acc1531f81153e21c86c88a9b316489d8c4c8a93283c4878bb28a4707ec70a440195c2029e2b98adc809f010c90f4035806a013c20080a689db18dc06741838042060a200c10d0aee28d40fd9040814f010c053803515722bac5748acb13a22b7c89d86a3102a206c409881f0ee61b843b4878d17da2a941348a7b1ef22a441b08fc704761004144840395ca16846e5811288031abc1da83fd1bc61b2a1dac4251ff20c9c156938684d30cbc92f8fdd0849029e6538d471a8a33945718d2f147644ec35181fb04d2207c3fe878d065e109c5b883ff10cd00d601a86af0086013c0538ceb159633b435c85751036338c37087f1019e144c9a742699a8e2b8c6978a3b17d208663519340814f1abc02180a70d5e08642ba8577146a09a41fe86cb0b12348a134c1fb1f5234aa10cc6af15d62ba443b887313a22b7c35c86a31036204c40f86e10f661e34199821907fa100c20086cb0d9215ec2c4863715c219b429785730a9a13b48ab42198d72204c3d988150ee61d8456f86a31f520f645488361268a48fc0bb817915c2069e29a938282f314bc2ac854e814f2ae46578a1b1326029c1fe91d082bb0acc1de40a7957215d4652404d87ea151c4b285390a6e09a412b8032806b010c02783df02ba00d4348869f0d5a487c0bc80a7072a051409f83970d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30fa49fc93f0aea29d4554882b227524fe0cf8b4110561aca11ac6ad1bda00d42f18dd9046a1a9435988150fd2204c6e284090b463d947ad848708ee24fc2ba8acf156e14bc819493f8d4a33f464c8a2b127e0d9c8198533043537b629a858927063ed43654dd987ee49ba11ac23515ae15d468542358d4a1acc40f878d10261da440a8773046a20ac5aa4dc58d4a1acc4098769102a1dcc6a1882b14ee15d45a9482b903e1e3440d86e1065e20ac92f44c7898e2b026b1c55b1cf60e8a158c1530562203211ac6a51a8624641ff8ffb046a10926a9d18d0d9535461ee86b106e20a2420a83cc81830f741f7869b0a7214dc0604d4b9a8e2c242b98af29a8f15d42bb8d649a8b38545a3488b82a63e2a434c97f10d6222c95588689a8724e48be83ff20a6066c53f8bcf138d35061a382aa8d0b16543424d3d84264c8408c80f299bf04b410d45ad99be2bea10dc76902a620341d8821b061a09ec39d86d50b5a14c43df4d3b9f4a1ab42c4898d030e3f4269cc6ad0d391f7606187dc9a5b0d9c6fb426f8e2242cc095823b0a8e1a5c2ee425b8286254c2a3826f04b5349e2c487999f4a3bbc33287989a4b28648598a089a4715dc5274ced805e1342675cab3163a2a1c56c90dd158d339621485771e19338e2c4849899bf15dc6ab4cbf86ce0faa657d353088932a66b785771625329e28185050d8d316635186a518d5314635186a518e130c65078aac981f2fc43b3881f0d6e301e35286a118fd2fc691a9115186124061a5863107ea389c39e825d12012fa66608b51222e30b25e3c34f17ae2f1c59590dd176d2dde1fd883696df1a845b741ef83de110a433c20d10cd2dd678f8a1096e70acc6184b7187ea18c4713825d06961cf417d923d05492dbe35186a518d92c9e6b98c6116fe33d449c8cb6911b22344ed4aeb955e15dc6304ae98c62465a484c69112112b8e634828a95c314fc92790b284b7096c6e64adfa0a6065c9ac4add99f215cc6864a4394862bd42b98b0a948715dc2ba8d669477162451d495999f215dc56c43cb869e290c59a42839b0a1adc40a8773191a2d245e08c65186e15cc6fc83cb18f508e61418239228625641634a4397c224e45e84879a33e1adc0958815037e1dcc43c4a3ba2521b2a51ccc650aee2aca4aac6ad1f4a255251bc47d06e6156a151ca3507be39d414182a2946b0f7c513d23d0555286e5498573152d283e2bb857518b9274662f89818ae631d230dc6ad0caa3c24607861a8ae315dc67941f98a6a11842b8858703f125d62b98c0a92d32ab42bb8c5e92c30e140c385891fa1256606c922692ab40ec72b8797204924e61598918921f031414392b092131a5c2c4914b019d240687282a491d30ba483448a1834e127c45080da918f163406d405580aa01640e248c58b62404422d91de90ab215417943d58d5e0f54142854e9143407c44fc52911bd069e20d81a68eab11f43aa48939ab215dc57e488d8aee292a43cc1771bf121de132817c90e7099c12a80328eab16c423f875484d7156c13548678b161672432c5750aee358a42dc3fb0d79215611782a4908f11fc27e483586aa237a20eca9b0aee2fe20e1c6af083a070a416c57719e9208e58785771ad5205e91f85528ffb00648ee47e388c214243da47dd84120fcc0c387d180a647740794237846e188a3ddc885104611823dac53510791e4e6e6869c8f0b14d434e47778d761a0a3aacdcd1f351c6e20d80da8e331aec33e47138a7614f426884f30add1bde1b883bb02be045c1ce455b828a156a376c74901b51b9e340914d05491a16866856a80bb0174923465785121ac432a8f090c3717f42ff85bb1f3d17ce08c81908b9f3ac4288883e8ab704fc019450f842a0f6c1a98446898f15d46634429960a15cc577440995a615d468344038b0e15ac8d884c709964332200c21520490f26693857715cd08060b3820085eb0fbc6f642ef9dd6413215cc34704eb084c79e4235865e1f8a118c1f101b5086601d87a0834325d40d041f9a3e6496a0f2c235059102c6410800e8087194431480431b05029e3b48bec806b02c421480b1195e00d4027897705de31641b38d370d564d746a3867907e6029c69f894517e208c42978d51246a168c89240b18432013c01a82b904ea0bd41e480b11d621a1417740b1806a10040fc840306ce02c40f28367048a0e047c6875f242a102435686550ede033c1fe93271a7910266a48d3b1bf20f2e29a91c883cb0d3c1e58be681634d740f2840901622f92204c367048a3e342048d3a83cb18a432886ad0b7221540f244098a6a16249c192bb02ee0ff490b40b1928a18a4328935d17ce14d42c49383257602c44c08be313f610b404b90668807386c5d98245220d07e601a8a9103f22b841b08f8d0b123c2457244019c364d745938a7b2682279a1e4c035009e0f244aa82ee8793086415c827505ea00d4027935d07921004201857515222b7c0fc8ae70a5e3ada201c275006a086415c82f5009e4d741e4840106ce15d401a86290ca22a4456f81f90a5e3a7c7c6859f0ab62b92200c57515490f262ba8a7a85eb00d4027935d07de21144a282f50792173c1b3840126ba21141f789450792386c20182b306ce0fbc35988150ee60f941fe8dec88070fbc4a285771a4d10065738ae107970acc29a8589270612640bb84b907d6) (ReplayFast.packedGroup 6 0xa8c1868d131b1626cc6408a611b621a8c1af90b302a60ccc099880d07621014203822504f6206439d85190e6644d4126430d822e06a401a82a3069e1ae44098769102a1f541ef85e325524a9c124824106fe0f84186838308e727c45a38b8d17da2d52186c6b910261da490892d9146231144a489471e2e0ec409686d9061a1caa1f0c4730b4a17221c1c3f902561ae440a87730de20b8642182e10b36165c3cc42e1838a06fc91e81771c1a45f46e88a2485470d3c35c88150ec21f54388838319021a2c7538c62843306540f981c5037e48f47068e3b04323f020d4c11705460b845bb811705460b841f085b107be1ae440d86e1035228e477482b70bee148c55145f78aee04c4508452394ea2a9c204c51b22690ade8408f4d047615142ee41a98d72204c3b488150ec21a941af91150e222b8411d812b0a8e39a40ff8ec704e60adc0d483b11dda271c0a98a7e87c3488435983df07c23d342048a8f0aee2f52204c81f0f1a10242bb81a509db2ff470a8b28881329cc54f86ad10550f862d885450a8249347a08d3885ff2eec9678bb485c3186c17082a3006a045c2f186b9103e1e3417f83e10812320c5a18a131882148c55644098d72207c3c6881b0dc220543f487d52552403c772848704822d2459c89e514ea225459f824908e64084199899303f604c43cd43e18d72207c3c688150ec2204c3528711222a0d8c1f08131034a298c5168e1513d90f86022876906be4e244ec8afb0cea337a1b1c6b9102a1d843ea85a312e63b9217fc6b9103e1e3491083e105fe2cbc5018a991832148c5ed42ff8d72207c3c688150faa3b9423783630256151c442869305fe15d40d28b2d182238545ec43e197622f0459189f50a462a2a1b1c6b9102a1f5480785a30d5a0bfc2ba836317c22c945ec84ed1ee10d8e35c836313c620ac5044363932607ec1fe8bdf0d96162460042ff94e62a3c4158a9e85c3045c15183df069e0d8c35c82ff102a492c9228761047602bc17091151d8e2ac404b8c6285ff1ae440a876105fe0b821b1c117069e0f241a486ad0cd61bc217fd2a9239a2c42170d1d315090a8e166811707be0d8c334863106961a0c33e90cb0d7a166c2ca852905460b8482090f3240a4ac485480ed039e38ec2fb808705fe018491590e886c70d8c08b8f470d72207c3c688130ed220543b98761006a0f7c30087930d5a37b43818bf10476131c618840926b224641f0923707691e4e08b86b90f26204c3b488150ee61ab43788ded0cde289451889dd14b605ec9ac466f82622bfc56b8bed1589180608b8f47006a19bc1a74363822e04ac3c98f47006a1ae440a881b103e1f543b086e10f1a1804840871105ee42841b18aa1185a30dc6138a0d11de23c41248ee520420ccc0fd899308e61e6e8288f9506060532300c1170d7220543ea8f470d5a37b43008de5153118067a3811702561e4c01a92cf0f262f14300836717691e4e846834e8e07168c35c88150faa1d849678ee508de22148c990bd141e2a9a337d2210d6620543ea917f259e3b94549846f110a108a335c6a50d66204c3b4835f267e2bfc58e8af3101a201401246018d7220543ea8761259e0e0c54984238aea2fd219bd0e321d212a4878422f87ba37840a28347066e08bc211456982a6274a244ceeb1e411126888911f095639621a4ca4d0aee277219bc9a504ba0a8491e915d1cba031488742e39a8e2bca14ac7b509a2035c4cd87e283931a6c51d9382822f045c22481c88473035c3dd41c9822e3d1c01a825d047207241718de1134a051488280fd08460d2414a8fa50a56152c8b7866b00563bbc2c7928285c7045c7a381c905c63cc412e89530d5a3de401a83f51d023e946f6900324aa0cdc3568792866f21a44bf886b08ea21ea171c69b0716151a0e4c1171e8e1ab47bc83f504ba3a041718489071607243568fa51bda258418480691f323b841058665066d12262a28de0884709745138e5c8393045c7a386ad05c6441434c82391ef200d41fa825d1d020b342f1838b1f4a37b4184874703223b8430084890c6e0a4c14b8e5d1846015c8e781cb09020374362844b039215a435c8a4310361b84337866d0a32108c7ab9077208a3f2471f81a50431108e18191a90dfe108c3cd904f0f5e383a171cf3124e908e6318887d0f1d06e61718c78822f045c13285b124c606e41ee87f510fe394408d805b08fa08e20dcc11704ca42e435d8877249616c49318e8108fa11fc11c8029011e02fc065835b037108e679a823900651bde23e8f3483733a0423e847f0e8e00cc04580bf01923a3c1f18eeb1d56085c43888991076222c45341178372195c08b43d18d3614e429b8e7b073d06e608b83d107de0f7443f83550e06454432a8f09082e06e434043d18c36045a11acaa915622a9c23a8e38822f31446a88c5106e21ac41ec8289079a0f440f583fd022e1bdc0af8dc907ee009c0918d850d6620543ea82351a2a298c4c98b128337066c1f54c51a55e045c62886b5102a1dcc3568ded18f615d46ec8cea98f7369c6868c7b199a24e45cc479385c61e4a55bc3f725d528ae8e285330aa116ee5628577197108d62cf85bb0b7a17242ad91b6822f1ab411a837107b20a241e88e77005a009c00c802f022e12040074235a55e08d249fc26300b60e8a11ac6ad1bda08d46ec893f230a)) (q (ReplayFast.packedGroup 6 0x207437188130f66206c3ec82ed07922bac2d4848918ae311c5e08ab318e22864488848d22ca264c9a081fb267e04c484986431f5619140b7903125661f2a1e4c6b310261da440a8761079214642dd884f1a4516ee5808ad913be2fb4563451997c22a7c5048d8117a10f2613086b31026206c3ec8489081a0f24859871111260dfc44644898b52120c31c8849055a17b419382f104e64e121e4cbdd140a17dc54d42ed96de1acc1a786f10e2204ac28c85ad05da11bc24483c914da086458e43c990361e8c97483c88913293410c8af285c3087c135c261110218cc2da88d30bc211fc135421f821e2dbc359881b0fb220543b0803505c2087c29184890b4b2c44530884f069d087e08782e107be00d45b786b310361f6440a87e90ec21f542d286f107c2403c772848708ee16ec6238bc1156631c46448a19025e12344c9821f1cf116ee5b786b3102a1f5477284770fd2121c80783e1103e1e3440e86e310361b843ec902108aa2ef450a8aaf188631b412081fb0666264c098842b02de0c0c0a645a58d66206c3ec88150ec21f542dd900f1dca08ec2fd86010b4a123473c90e904e6128c00e80fc8b4b169460446018b4a30722fdc6b3102a1f549678ee510361b843ec845506c62fe22fbcd81179916ee1a787110a32169487192b90b5a123487445ad962e04c453345a5a16611bc2e389668a332bfc0988a5685c300d40878b6f0d66206c3ec82e10a32148e6418c7f190200546354519806a2dbc359881b0dc21f6440a87d50de211ce77292cf18ca115463042e1806a043c170848908e5139e688849b9a2a005467f448996de1acc40d87d90b5a32a400a882288e72c445308d131b02334a170c25d07ea00d40878b6f0d66206c3ec88150faa0b8477292cf08de2594095847319de33e400a8cf488e71acc40a87d5259e11cc6ae8af511f2293a239c6b3102a1f5477292cf10361b843ec84551ab2292c5ef81fb15e1115631c88e51ecd0b8601a8b6f0d6620543ea82e11a320f168f88cf685c320543ea82e114ce0ed68f88a4c85c3204c3b482e117da16ea170c8150faa363c8f88d5a856f0f8c693409981be026212dc48904b5072634a81c884b73bac12d42a3862e3e1a143c5fb1f2109ee0178f4e84df0f14792414d80c60532126c5412031087e032897882af038c7b640e781ce055a10cc6a5269103b607687ce835303a424d4007861e001a084ce3502110056353801482e31f5495485a31dca2cfc59b846f0d4640520acc6b910261da4954847316c904e64f190dd13ed043e30d81170352043c0b882191e8e1ae440d86e102722cec6258c57187223dc89a85730a26349c62741398352043c08b83df0b6205c415b812b262208640ac8c471876146c2b9813921e230fc29f868482b3045c0d4810f02e208647a386b910361b840ac8c65167a316c92f832f0d4618dc12686de82b306a4087811707be16c40b882b702564c4410c8f470d72207c3c6881b0dc220543b08573027214fc0ac9235186e146c87891350d0a2d0210cc3df1e8e09bc859854508fe08ec85c80fd0d760a1c0698219055645648204171821e3d1c08b86b910361b840b88bb117822ecc5da8409164505c608b81a9021e0f7c1518f470d72204c3b488150ee615cc09c847d08fe14fc0b889fb17a615345e14171822e0f7c0d4817117c22f6428d868521e105c608b85451e8e1ae440f878d10261da440d86e102b241c412a8171043e278c2048d24843f054c5f68fc103da4bec5e44171981210245954159847642e435d80d30432410c15541399e8e493487184e109ce43c48fe8ec6821f00d413d81a9021e04e410f815902e109361fe926482b3045c13d8035021e04e410f86b91026178c35290b3043605644a18a2d06fe33fa0acc5e302b208f41af881f0f1a204c3b4881b0dc220543b9874f21ba09341708a2106ff01143b4835f2712337a170c8311369093652a89991b1a4084199925f1c2a18f40fb816710320ec20acc9ed02b22e2210dd0b30d4a00d410f86b9059a086c516815919fd086e16690b304761a9401a821f0d72207c3c688130ed220543b983df04363fec1ff82730769086e5108cc102b30114409876906be4e2440a87e9025a054c10d83b100160d447f981590499087e35c88150ec21f5440985a31dca403c967836308de0dfc8c987bf0d46316a09cc10f006a09ec3888139035205c662f8d3b130104e635c881505ee1c443ea92cf1855043e08b827b006a1ae40d4922102e2019c08b8bf71a7625d2033c12b10261ecc40a87e90faa06542d18ee5201e121c1f0846f0092151c29687bf043e043c09c87070da2018c033855111a105c608b9221006a09ec35c881d0dc6204c3d9876910361b8440a87d505c22f845ed8bb117ae27e4772815302e21ab425584af0aa60ac4336857b08a90b8601a82e1022e1ae440987691776280c601838397da2f2a186c4af22690b8608b86b9102a1f5413d92cf176a045c0d482a38d72204c3d9881b0dc227f49108bfd119e2fcc69d871502a62fd42bd8e1684f7045c35c88150ec206a41ef834f04f616c47a382b702560b8411d82a32172177496c86bb24c238347e042e1a46a445461a42a3903e1e3440a8773047642e435d82e104323514646427b806a045c1a786b9103e1e34409876910361b8440a87610bc6) (q (ReplayFast.packedGroup 6 0x2a3c53c8acf10de273c43690b30e220d7c8b08243047a12348b2852f0a62054c096880d0daa154c32187c703b6160a0fcc10f16de1acc409810d030205cc40a877303f2053c54890dd236a1c421dac8150ec2204c8c9916085ff103454d8afd13b60876859837f0e2107e610e810f16de1acc409810d07be06040b9881b102a2ddc370876105fe16a41da89df16022a7c5218153091a45840fc91931c1a4ae47dc42ff878a2a0a10ec10f16de1acc409810d03021da41e4418185fe2b9a086c10f043a04340c083a90aee30ea1d4cb6f0d66207c3c6881b0fb24cec2bb8c4b1422316c63081fb002a16a42158a39216e0c9c31791c68303043410e8265021e2dbc359881b0fb22ac455282e1154e4d2c2b986911bda2aaa086c181043a05cc0878b6f0d660ea41de810d04ca043c5b7849b0c5e4d2c8cd8c1b0aee2c9c64a82c916ba33bc15984c3891a42d224dc6b310361f642bb895919ea005467743bd903e1e3440d86e10aee130c1de849b16d6246c69444c384ca18bc92280af23360b242618a1d127227a2261cd8103f62d3c21583271d55126e40a857710261da440d87d90ee6350c20283bc88ab291400a8a4e880b32ec00a8cb0877b292c0fd8404875306040b9810f16de1acc40a877307522b2c53d90dd1571060622a83bd030233a222ac3bd15cd101640f878d1aea38545bf43a9877a043c5b786b310261ecc3b483a915aa2b3c4e782e98b520ba21d4c173043a0ef4132810f16de1acc20283a90c5e49149a585e1183602bc23788130ed2206c3d188150ee6350c55d8abd091a44b42728ed487531acc1d4881a880b20543b98a8321ba2b0a1e2cb1908122bc21dec10f16de1acc40987b30ed20ef41e28d0314624b6411a43c5821e2dbc359881305fe06060878b6f0d66207c3c688150ee615dc2ba818119710ef66c78a671a320c365f68cd885ff1ecc3b489dd162e2bfc0a98235891a154c2a882b10af61a241fe8861216d08760878b6f0d6620543ea8013043a08d461c8c41259e30ea11acb6f0d66087411a857718c200d42bb8a110b5215dc4c983fd18b60ef450742e195662aa400a8aae843b20543ea8c81190e31540cdd1f118c5004e0b9810f05c2004c01a82ff043a15c45b786b3102a1f549678a290d6620543ea8ee508de4b3c2d18773192a40cc296854702560d9c5ae8cef0566066c5ef42ff806a2dbc3598815103a1b8c40f878d043a0bfc2bb830d149216a46c0899307fa33041de84c6861b2dbc359881510261da440e86e3103e1e3410e82ff0aee1fa43b987d5201e0f842ba8d43143a121c2d481fb132610ac8178407080a0c341fe8b5116a60ef685b858910c10bfe2bb8d6b0aee19a43f487d5201e2dfc52581fb132610ac8178407080a0cb416783bd0c9649f210ecb6f0d66204c3d98769043a2b2c5698ad5159e273c2d182e9891a054c8b282b10aa618dc174421d96de1acc40a821d006a1acc40a87d505fe276496789d285ff1acc40987b30ed220543ea82ff23e2146217fc5a915da12340a990b70562154c2a88643080e155c2c187c50af108763ea8ae5161e4b3c578401396de1acc40d86e10fb220543ea8035043a0bfc416849b1dca004c22a8a32802716a435988130f661da440d86e10fb220543f487d5201e3b9424383e108ee11544a68d0516ce15d4246815322ca08fc15885530aa2190c0ed85830a66004a17fc03516de1acc409876910361b8440a87730aee350c17f83c5098627b448d8a6289871acc40d86e10fb220543ea8ee508aa293a1e2cb6f0d6620542ba8577006a207c3c6881d0dc6206c37087d90fd21f540fd8993085640bc2038405078a35bc40f878d10361f6400a8e1517110f168078ee5090e0f8422a8b57061b0cb416783bd24fa13dc26142ff96de1acc4098769102a1dcc6a18575103e1e3440e86e310361b843ea8a2303f60bfc5ce8e151b590bfe772846f05fe04ac4428cc885ff2f7c0ba8b8b061a364210ecb6f0d6620543f482ff14f22b4c56a8ad91f8a087217fcb6f0d66206c17f83a987520ed637087d90c72005492f8a7e87531acc40a877319d50bfe359881f0f1a204c3d9881b0dc22a0c58c8afd13b62c3c89a925f065e054c71c84a90c6e1094176c55305d30ff494942e1821e2dbc35988150faa0b846748d19078a344a170cb6f0d660b8440a87d505d22dbc35988130f6636040fd803519b2334c6618113091a054c5ef846f0aa204ac296854685d3299c51f83b514c10b8640a87d515ce2c5c58891f115e5087e6db832f174505ce087821f0c620d2c0b982e904c20bec5b88a3482e70b840878b6f0d6620543ea803502e60bb41d482ff0aee16945068a1301e228522d2cb6f268230aa1d4ca8b155e2ab40788aa085db0d3c5588a17268230d20b9c21f006a0b841ef810f16de1acc409876905da0f240b9823b1eca303c5e58c0317b62fb450141738d6620543b981730e2208641b18a2115be28b20b9c6b30aee0d2c40e86e310361f642d285a90b5a09cc1508071247a0bc41568bd5123227dc0fd8993075205ca2d6c5ef091a2fca2d2cbdd0bee28121e4c3c906c614664ec8afb15a62fb456043c9952a2a3c4e48bed15190bb635988130ed220543b087d5069e169438885ad0cde0ed2170d103043d08d655682351549087e17083df043e09840878b6f0d66) (ReplayFast.packedGroup 6 0x2a42d480450026043c5b786b31026206c3ec87a3102a1d8409c8015091a42dc2f7863704e605d488a9161076a08ec297846f257212cc038818518f60a8484488091c2505d640d87d9002a0f2a09ccb6f0d66206c37088150ee604e431c802524be2de209ccb8f21ba3312033c12107be043405485a9008a004c0ca810f16de1acc40f878d10261da440d87d90f4620543b08175091a42dc2f786430c8a0194139827700ce04e488a9187076a08ec23784b300e20a8419384250856101c0b6834c82730e0c50140678d66204c3d988150fd21dcc3ea8ee5090e0f841b18067027211dc5ef815303ee07f45154175902a1dcc3b081731712300c86e8be882e70d8c5e34121821a02a42d480450026043c5b786b3102a1dcc3ea881305de050c1fb81550a8e11bc7728121091a42dc31b926102ee45f451087b30ed205660a982ed056104865c490dd198102a608680450026043c5b786b3102a1d8409083df015205643179245233631a4164828b215203f4876858482b31034359881b0dc2204c0ac8173043a29a44f791350a36292a0b9c81b0dc2307459891350a362fe20acc81b0dc22e2c6c891350a363562054c6b310261da440a8773015205641b1813917da2f320acc40d14be087460a412190261da440a87d505de050c0aa854708de3b94090410d808a004c0878b6f0d66204c3b488150ee605d41ef834f21661c440ac823b025604340b98181269618bc92285b715c603f20c0c8130ed229846c58bed19a505ce1af881b0dc205cc98884a3030212340c2815313e229342048a6c830b3ee43a3816303da009c7ae4181971a36542048d5a82e7204c3b4881b0dc229846c58b9f1b62054c92f8173076105d6177814307ee151c237810d02aa4984089817722fa334a0aac26504b501160228155002505be2068beb147a05d4698415587f241bc01a40458026089c022404d881a05545ee4045821e2dbc3598013008a04bc02683df10261ecc40d87d9029e0d7c0c090090a5a05bc00a848d0a5e28cc68681530aa615ec2b592f903121d140af8fb882df05bc6824181821e2dbc359881b0fb2004c022812f009a053c409840d02ab28bc10e8d00809b206c3ec88150faa3bac0a1825d2206013412d846f1dca139a097cb6f0d66204c3d9876914624b6468182351a3101160098227008902a660283631b1101160878b6f0d6620543ea881b0fb21b8440987690f66004c022815507be0fe43b080a9025e0ef488a8363047612248378a62825f02a40878b6f0d6620543ea881b0fb21b8440987690f66004c022815507be2dbc2d483f9059a1acc40987b30ed2206c3ec812f091a054c5f685510bde0ac42a9852f04ee101c20285a9216e1914321881b0f4620543f485830f8e480415a861109b2137489641739f824dac3a98465094504be359881b0dc205bc604836320de04ba0b7c5a90d66206c37087d90c723d9c24485eb004a08ec13084a91ec6355a054c10f16de1acc40a87d510361f6437088130ed21ecc009804502aa0fe43b080a902de2812054c173021e10345b786b3102a1f5440d87d90dc2204c3b487b3002601140aa83df02ea30740548bf882eb20543b08813222a0dfc8c340a996de1acc40a87d5259e0fe4409876910361b8428d8671064e04841308633015105ce0878b6f0d6620543ea881b0fb21b8440987690f66004c022815507f21d84602816fa30e41bc10d415585de050c12e91030a8e096c2378ee5024204bc00a848d19aa298c1ff82b0825f36346ab863911b9048652f8d8917da3342022c01307f2043c5b786b3102a1d8402286310696440c1ef834f222a08ec054c2f305f61cf49c2404580260fe40ca810f16de1acc409876910361b843d188150ee61d843ea812f07be0d3c88a91870256011408680a9091a04840a98155026e2934536870d0a361bbc338870f0969048640987b3102a1d842a8852d23264ae47dc874702c604840c240a9859a36546ad88dd23e219040549133198504be409876910361e8c08782ef028609742a3825b08de04340898d6d1b164ba46d8410d9b1e0c345334013821e2dbc359881b0fb205cc08683df002606042bb8c3b021e04340b9801316de1acc40d87d907be060440a8761025e1524614412f821e04340b9801316de1acc40d87d907be06041d483df025e284c4f292a913e904be5b786b3102a15dc40f878d103a1b8c40d87d90ec207ec4c9842b064e0c0c5da812f02624cfc1c3903102ea05bc345823b00e2075c1508273034a17bc246848b11fe478a0d2cb45255231fa0c0cb6f14ea2a2c5548aaf15622a9417092a9091a16a455685ef0bd618bc9b585b50945004e08681810aee004c5ea82191451053e5eb8bdd002a2f82009c013021e2dbc3598173021a06040ed81a5029e2ddc40d86e103f228f448d8a4083f3207c3c688150ec2213c0fd8e1517dd0696009818102e604340878b6f0d66076c2bb83df103e1e340d2862f0b6a0d2425181f903f643a42468a44834b1acc2bb881f0f1a206c3ec82ff08aa06921deca09002a27fa0d2ca0514d227bc38881a51c290bfe17f86b2869310ac82083271fd208842cd901d094a1d0419b42ff903e1e3440a8761109e07ec27641f997f2086452541db869e08641a44181821a05cc0878b6f0d66204c3d9876903020bfc2d481f91596)))) (q (q (ReplayFast.packedGroup 6 0x1012060c423045e0fbc28b80c126de45d41d182ab054e21fc34d8373006a05141a0835305f60a2c1e58745099214ac2a540c187de094c0f780c1108a0ea2060c1ef0552094c131822f08460fbc487887f01820bec1e5874509921334205854b02b50f2e2dc846d0bf23c9c84341ef845e07bc1f7825304c6024417d84c90a2e1d141a9852b077b152c01a41ef86a60d04146825304c6108c11783ef10fe030417d85bf08da07bc98583bc83df16fc23683ef0796127406d820d03de1672211c25d1a810f262a283a2877b1d141e442f58e8a0f4c3d5422f87de08bc17a9175074621fc3f38423146e0ef431a442385ea45d43f38699045e0aac1aa85dd0c690bd62118355108a21fc15482f504a60fbc4aa905e884708bc13292ae88230bfc01a42fb9e6a0bea205c4010a5510267ef8fcf09c63a0a203d0ab1f6d101629585051f7e033441c43cb8a56373c3fb85050bfd0f261e98626863f0c7c16143c58c42188c04880d0877b0d541554339842a1cd203bc0e9067249b403b43b5a18a430c2558e2a86c73ad476686091da100160748301066a1d6c90c921d00090d361b1909509560d3216fc2df24a500e601c80371cdd0ea6154905f08810e0e7108e470c1239021bfd06108810d8e7298e290c12396a1a6d1212232182485a430b9ca60c2c70385611b0d0aee25690d31ebe3b547ea90fd06060aea1a4c00320810cb68788e3b095e438a18ad20522ba05141d1430d8da611b2176cc2105da429c71b42ff9c7643c425690e885f7156c1ce42f9a3160bce0f686ca85df146c3d242eda0f612a471842e9817a11b2170d01f11bd0b2e23f814111090ad66aa857515d9074629c81d0855f2194578417f855e15dc0bf42af94fa15d45bd41c7855e15dc0e342af996615d455d42838d46067c2ba82ae84ef070c3578589019e23f428584d1131a096e017818a848f1abc067423587c6220a10ec6a32321086e35786ca83fb08ec16d41f986461b220fbc23b254d077e290845283b7023c04582f883af1a542088ee70d91071e2b98abe834b286c2bb842283371ab40c2c1c90d3906062c48eee82eb168c6ff4173940205c62b989fc82df28742b98a1e82b3162438a4151828204f427e414f8d261b2a09ccef7095638ea097c74702c600b406a82ca82430c54145410f92362de2086c1631c1a1d4c06181df1e1503ae2058bce8153025c1598eb880cf283c9c740658c7239f426c866c80bf0bbc938404d939215dc4fe40458b52190c24a85ea8027004c0878b6f0d66206c37087d9008a013461c8c5318aa00d40aa83df00be2cec48d8c570c5e31a48cd80a91851017e1fc8261106e122462b404d808a004c0878b6f0d66206c3ec804d07be017c0338065021a30f400a848d01d6311a086c10f16de1acc40d8013008a01341ef805f00ce019480986e1021a1234075804500be019c0878b6f0d66206c3ec86e1002601341ef80652026043400a8282821b2cfc48d8c710c5e31a48cd80a9185903ae31785b5094643a2032c3df16de1acc086812100ca2ce49548c4080cb16a45b786b310361f64097848d0bde01943d188150ec2204c85b86430c8a089413c873f243a46cc3bf81711206284c5a1813908de4ae489684b301d61bfc0e3815102c63ee209cd0b7091a1acc40987b3102a1d848c99015233215443e58fab065a1b7a097cc6b25522cfa090c5a910361f6440a87d5176e22ec45c8bbb1646123485b900f07c208fc12385ef0c8a2ebc13c873b0daa14cc1b7880a821b2dbc359881b0dc21f6440a87d5044e2dbc239852280cf0114378405f808a01341ef8013021e2dbc35988150faa321c5de8a15188631b40339013168a017c644862f18d2466c61980a9858a3e3a02fc907081a1acc40f878d10261ecc40d86e1102a1dcc3b091351c2a0cbc28981f3084a017c3f883611bf231dc91f817880cf321c63f92cf18c10136009810f16de1acc40d87d90f4620543f487d505de050c0aa854708de013476b80671dca31ac291912d22062d0c62f84d916e61842033c8150faa066c640404d98fe3b9464340458026043c5b786b310261da4026806707be01145e98ce919ce4b6c1af90b30b520ec411d83b504e607fa022c10f00260114026806707be2dbc35980a9021a16a401a812f024218bc8cd8c69178642cc14583b5047607fa090c81b0dc20482097c8130ed220543b989390a9a279a090cb4d123632b2086cb6f0d66204c3b488150ee628fc2a68caa815305bc6a4406782aa00d2026c0450026043c5b786b31026019c09780a907be01342d4810d091a459431b8121027220dc38e83c121d104e62d486b310361f6424685ef04ee01948b28643002a204c3d987690f46053c519894f16ce45840a982b12166090c1da85330a62154c36b846f11d644b428e8cf8824304bc2d48b6f22ca123435983df102604842d48b6f0d66204c8b0852f0a5a0d8c1da8a2d1a0e4ae40a98fb91eee058a090c6370f661da40ac89f8821b16a440a87e90ee62d7c5eb893d02e642cc1da8cff047611fc677857319fa09ec27e8c9726963f1468240a98d66204c3d98769102a1f54177814302aa151c2378ee5145a34441748cfe80cf01140878b6f0d6620543b980a902420f7c033810d0c5e49142da919b18d2128c14590e901fa123411d90b3178d043609083df021a) (ReplayFast.packedGroup 6 0x8e611c849881272ad454480931605109e21387870f12019c3ea876d179e3b946cb45bfa28646b436445438b2e354a232cd711b42335c6428db310662e8222dc0cb019a223c42e8951116e270c4e286671e950f160c781dd03d22efa1b5c96127050c7623e84b4824f4c1409386ce85e70b0c89886610d91027e00e869100da0bcc7958621013e1b32179c01d0036198432f82c3099e1892160d1eb05e502de0c781e703d21b2a04fd131063a107c0188e6480bf017c5b48b5916962a243b88b9a80bf017c6be809f19f5017e02f809f164236ac1e4846519b9017e56d8c49193e343c04b836a80b718b49a3401f8182007c7bc83f52002004a00fc05f0582007c43b86bb22a5007e160837100be1abc13283d90f7a02dc060805b06fa04fc2a1869d003e13f21b5c17b1d110b0602f80c109ae004a08bc1e70d9901b635f93750c3d017e02f806d022e09ce32786291dc61e3a09ac1c30e6901b6160836b06e201b415382810d5e04d49bb827322360a342e1891502fd09ce160836b06e201b4153827326ee1ef409f85bf006a0a0c67286b3102a206c3ea87d9078a15dc2b992cf16110f1615a82af091a39e2153c6af1cee46046e442359c9e0a9a00fc0bf0192085c00f406d80be18a416083710d5e2104036825304c608d441089450732003a036c06d00bd0b06060801300be194431482c10cf6094c2fd80430d224344898859525750b0602f80c1002601b642086290ca20dac45a839f016e051409f83c501a21d3430f806d054318a43288841028a04fc068861f078a030422d890b0996156c2c982c1203e036c33f80ff0541190e89a866d116218e445646238d5e106c14283cc846b034401987430c3e189433082c280bf017c1b8836b046a1ac414481170b7237221b4c09b0f061be211ac05f0d5e0dac9bb837106d2190c11d825304c6170c11a862287a30f44007869d2302148a2e1c5350f0a192c2e1883c8c970f8c3c2888523023952321c36906d6017c1b893770f7a04fc2df80c10d5e290c566817f10561ae22dfc6af0f0a1ed473b82810b850da61b485bf0476017c1b593770c8608d611a9163110e15d44d3464380be0da42df823b04c6094c1b593770d5e0dc4311cdcd0d3a167c87b8ce486d316fc131805f06d64ddc1b445bf80be1abc1b5937706e203043de817d028a04fc35d85bf0c16023c1e286370d72206c370817f1486497c566460b8d5e034434e8dc9050237322dfc3e30b7d17b62d085ec86d30da41dbd1db03861624123841b076e23f21b4c6af06e2070c2c4824707c60da447e8e7f0022094c99246098d5a19742dc85fd0cba1ab40358fff0d91181631486510182244c4a2839500861a4c348854721a2187c393930b21b10dae06083d900260dac2fd86018c521944021869121a2187c036c6290ca201b433d930b00623ab22fdc8410182242c2c98591203e01b2226c05709290dae1ec805f8182004c22683f70286017c7758727104249844b086950e72098c24a858906d51136009844d00bb16241b4853503ea15b40cd805d08ef266c04e8dcf0fe1017644287bb0e4e120406a847705160172226c0130bf61ab432e85b900d649942c7841f1ffe0c743029155089917ee5b78acd02fe290c0e385fb00cd010e32880430d8d17fe1b383ff1e2d17ee1ff92388bf327342bb8a1c8bef24146ee45e1925602f424c45bf81a21e122ddc019016116d614f8ad08b5b3ddc06d45a5838e05fc033893115991026204871f079115e62558fd48ae342746d0455782da379a24ecb1f0aee35ea1e4c49d14e10bfe1e482ff1bb9153611c91668a970f4c1e0867a89172a242ba8b9a86270c4c38c44899256122c01884888a9309949a58699073d148e72a839e8a3b481414d851c8a433a44856451d8a521a0a028c051229a456c8ae451988fe1bda276c545073d139e70681ed08c1138e4af839e89b31b4c6e7899b0b2a118226bc2650dd113366b88b151b6a2e8468b8a6503f60cbc7ce44ad9ea23d542568dd284734764912823910c5131e2638cbc885f10bc8b59272892b1254034449b9c12126c81b4495a3ba030c8c44315824203f424a8314898f33ec6338b8521ba35ea25ac2650f3912262df848888db0c641ad42a7899a11b2090c2ab02420a9a259ce99116d12be1f181f51ac512a685690cf05a23b2a24ecc9102a63662186c01325850ba6186859d09a60ba2186c3c10619126e2559038892b0314145448ba56e3fc449580d9046d122631490c70c3d07d601781f488ef0354061835a88e7403c4dc8db888cb025c0bd8e7288b713343da41f5899a07d222ac4d708a72bdc2ba8d68888327842bb8a5088574ad48de860a884716fc313440b9aee15dc58d44079c7641040b58fc0880b2c842ba8daa88033aac0bf43ef9f9e12a47ea43dd84ba2ada1e5c4071c750c0e2a2854a80ef0c0c03b43c9a2f605b476f43a9962a15d46d041ef83de37c20e2d0491c8a05ac7e740c181820fbc1ee821312d6050c89581c5127e26ec8a240c187ba030217fd2431be1024e0a9809285f73e14657422f8b36152a0f7cfdf095e3f3a060c3ef0182100418a40c187de08bc4a283ef01820f2406082651ce20fbc060825303de24fc11782fb08b6211439483a883df099411780c106820d4c43f83ef04a624fc17d845b005e00d47bf82ff1b9e)) (q (ReplayFast.packedGroup 6 0x174961800f06e21ef435782a70386094c13183d11f4e0a440138e71045e057c1e5400f8182007c02f910300b62b3496180932236003c34a90ff05f2150c6e8829b240a0314061841f1e8a081c45e8ab4801f024c131825303ca007c02d805d00be440c96180c1073a1aec28e809f0a8e003c34985431fda374204fc05b073a1aec28e8253003e4b0c06088211ce2148c3a38dd123b211bc983823b159a4b0c7f4859b02c219ec3608465013e1f4c3b49215015e15dc263409380b6024a02fc05b00be09741fa89a51bc205140fc405f80ba079402d801f0c6a4b0c02f86bd027e05141cc838f1d1a029c35782a703860a04253842f0066117c01a81f5080e3bdc19b41f58b36457c18140a7a3561d4c96180fd0e7a0b4a02fc1e500ba016c00f80c1014e0dc43de86af0386094c131930707a2024402f40a783ca007c02e805b0182024c11d8acd258600d426684730fa6019c0e380a70b85024e1cf84e30d2a0dcc04941e584ca016c13581e50a92151492441e584ca016c0f288770f7a1aec0fa405f817e085c02f41f58a8a454a0f2c05d00b6007c06081e5027e051481484fd03ea1a6c34a8a371e6a150c17441f5803e40a40a2813f09fa09941cd86bb0a8a177a0f2c26500b6007c060839f2622138c34d869509aa14640f2854300bd017602e837506e20dcc34a869b00b607d4257838d071e138c049c09303fd07d60fa805d07220e3c0a2805b03f30dc41b9831483eb007c02e90ff06e20dcc34c86950d36016c0608de1116a0bcc0fa81f904c6446c17981cb0a8e2754264848108461b1403381c707fe436a0fcc3a30d76420c31084e30cbe3f920fac31d234d072e2a181ca80bb07e402d89a5018214d40fa83e304fe0a3c09f81451cf6182c068805d21a21cf4150428f84fe07e429a888503ea016c1cf8263090109fe02d826509da12d212fc595039507e600f818988a615dc8e141238e7a3aaa02fc0bf01960d6c22d405b80b6050c02d83f700be09741d0837506e61a541ec80c10d7a02c4049825f00d1017e02f805b07ee0f64060812301620e82091c05b00be16240c483f71086094c1318e4f0ad63ec444240b18b12062434d869506d5027e2e68f530b4236e202fc05b07ee210c02f825304ca098c8f080b10929017e02d83f707b203041d0869506ea0e142a181be80b7016c04f805f07ea1af431681f90182048c3f884d90f69016e06083d900be09740fc809f00b6007c814827f051e1d4c01a92c308a60ea414b8475053e0a7214bc3d9051e00d402f81f90182097404f805b003e40a413f83f50d7a1d4c22983a908ea0a5c2da829d8a8a071214bc73d05ca0a9477b8545081109fe7f4822104fe199c128858f1c86036c17880fb1e5d0a3e135805e813f017c04f81f987b2240204fc05f04ba0f641fa83a106e61a54060805b013d05a60eb85b4813f21d42da8093054a0cec2a7841f01ae163c39740938516417c0fc405b80b6017e049839500be030404f85350d7a251408bc58902464e0c2ce899b0ce6045a04fc0c1003e0f6404f809300be0e54300830d08a6122c1d48acd00361af40b48035047311d40ea8ab5163e2c6c5818ac9161a1aa42d183670a5e37fa0eac1fb012e15147504169a41a088401a84a5060619cc2fd41238b120884389898d0ad602de67684f28127027c1ec805f0182024c302812f0619024e04f83d901261d1c09191768127030404f805f0c0a04bc5668093053a0bfc1ec809f0182017c302812f159a024c14e80350036088443184a5045e0e2414c829d04a6007c01a8e71104239540c8859b0b2e1a042fb90750d820c2c23881d502d20aec7ef4093813e017c30283d90036007c06080b70742259434d869503ca150c17f829f052e453475580930dce16745a581fb0d8a3bf205bc6bb18d20b1c00d82d2813f017c04f8395106d027e1ec826500be4d2c2db862f18d20a2c34882c1003e03049a586910d321a5c924862f248a0144152890906ae02dc09484fd0192217410b82fe80bf017c1ca809f24de007c02f8145027e0e5c14783e304710a3e81482398a8a37ea04fc05f072e1ba41ec80c100ba0f6402f83970ea6006c00f80c10be6122c20284c925860cbc03381c7013e0b4a057cab516062fb4564405f878a017c057812f910a162411c40af94860f641e2805f0c6a1af400f83930036030456680af00ce05fc0e3812f23d60ffc29040afa586019c0bf81c705a60cbc04fc2ad077d017e1e283d90182017400f92c307b2006c00f80c100be35f468f83c9175a2c840fd80971d4a422c741405f87b20f1400d809f07b21af400f805f07423a0434a83730e8e0bcc169401ba2363ecc3cf80ad015e0a94062801b0515017e147829d04c6094c1ec801f0182169402f82f90a860bfa02fc6930a8e1df424087471ede064421182ff0c6e1b040f9805e8b4b023c7be800f01aa3fa43be816505fd027e1ec801f01821aec1c985a5013e0be416944c996d22b6c67d8d0f193e05ec04b8e9685a7019c0bf85c302a63a0c7cb82d31f59027e3498691013e151c312848109923f922d2c2ad0b490f161ec82650dd2294c1e286950c9614621e2c26514a611fc23e86e907b20e8435d919b0bb61a5c34882c112120f1409480330c97032c747854e8bf73fa42cb8250813b14d49c1809d0fe1170e6af85731b0d) (q (ReplayFast.packedGroup 6 0x161c265849883eb07d464e425396b6094c5ae423d97ae08f45e942638d461a844ce420780be097c13b82630506081a131c1e3001e2ba45bb425f80be1abc71a879d0b66097623f847d1e063a52129cb6725d22d8a11ecbe117aa4ba45ee41ff8a5e45a20a8c69702a2151a0f1c6e900be078c20a86af107e0c641aa81ff087108e63fe819a846b084c1f987d083ff0a241ed81ff249907e60eb888483c7017c0f181f9074d08be140921a83c71ba402f81f91d62105422381e3107e1abc2cc88df0a9e0c8c7a48182840f072c52141f987b6017a0cdc2131a7a201a0bcc3db0d221a6420a86230a9d04b66e7818a80bf1ba40099079025a1ba402f801307e6003c8a2821302f2066c0fc820705ee04ac98881bf0a8e13540e8c69303a1081e6158573185d07e610983f30ba211fc2a2853f24c24c8424a80ab13763fdc8d882750d861a720cdcbb50ae62ee20bcc179001e017c09686e900260fcc37882130b1212640fc8545097249347e98b6f177a30cc43c8b4482f3003c02f812d0dd2004c1f988370de22f046c28c370d72467c40a812b03f2081a096c05f20261a9402f86e90026066c0bc812d045e04ac388422f84260fcc99081bf254a38341178879046a15cc17f8a1c846b0bfc50f422f845e15cc17f89e8845f0bfc4f5412d82f2017c35286b30dd204b40cd88150ec2468c009821307e61a9435988150ee64c840df92a502ee383496690b325aa08bc2b982ff149908be6b28ccb0a36123c167861c82f3017c35286b310361ba4009812d0336204c3d987d9102a1dcc007834f045e06d411a8573178a2fcc4fe8d2d02a605e211ac00f18022f9c00a8c0d0a8a4932117c21307e61dcc0df8177036a34b45e48573178906d65948573165904b60cd805f0dd2004c35286b310261ecc3b488150ec206d400792c906be4e2409691a3040f084c1f98773037e05dc9658df90267081c666412d86be1d842e28ba91382369c5368d95230e04b409981530a5e44546a78551101608f424684850b5d081e2b98cba8337017c3748013097a084c0da86a50d66206c3708815001e1fc428981f90256066c0ac866d0c6e033c349938302ee1c4440d86e1102a1dcc1a78f67179a161465f419b8ee61d848c3819a83f3084c3f89321059602aa0cdcb35069e2f441b382b307ca066c1fe8177028a26320facc951926325c9748c9a836b017c41b83f3036907ae1a2933d0b1e416a0f2c20d0671075e7ba829480bf06d483c81b500be4924317924b06aa31a48cd80518516014202fc1d70dd206d40f2805f148507960eb81b50dd2003c85c86ad249a3e942df88c51cd221fc30c82930d723aac40a87610341075e0da86e903ae42e4356812f249a1aec2df88c51cd221fc4aa82930801075e37481b500be07565b781ca80bf01a429a85892706062c24c805f005a00640178863219a142c06387f10d9a45742188435086e0dfa0e5c15b03960b8c15792310569072e2bb8573004a2c1c31c8b08837315d462e8bf50432291a0dac6e90025068659a8a871692213c4f9419b891e0fac1b38bc082fb2d3c2bb8a7682d332f425f8cce82c30bcc16440218d5e008406d841b07a9055652e84bf14a1051628285030d99050e2dc81a0827f33ec68e84bf1a1d04ee330865f01b504e63528367075d04be29a89090335045e07e801280bf266c183805e822310640c5406981aa035c20c845c80bf035406b841908ad007e034844d24c1003e00f800f0d620dc402f8289079a453c0f5937b1b9206d425385bd0163009c2dd401f80be02c412e8ab7003d03f632e8df300d6499415f9148803f007c02f80b1134a07240c440b18182003c30d860901620fdc07e86bc8163007c060800f0c3602c2057d1af17d9017e02f83f7001e0f6435680c102220dd41c580ae8223017c6e0805f0182003c1ec861b07ee1af430480fd82aa18d202fc3d901fa0dcc1c480c1003e003c30d805f01620724324816903ae3e941ba874707161a6c35685470a86097c0e58309006a11bc738858f057a0bc417380c5083e499431b8571022233ec68787c91a39044603381c70b864b0c1ff842702a6155c256405f801e03f40e48389003e3d1c26b924d00be146207ec00f07b2007c060861b01fa097405840fd801e0f64060801f01620fd43568e811e623a340dc40b19f4a1ab430480b10b1226347da8fd881632b34521806702fe071c4a0849c815f150c4b081be814f43a48718139066d014602882a480b7384c366400f801e016c1ee800f0222003c02d80c1014e098c0a183f7073a478434a837501620e12053c00f00b62ada04fc50b0d8d024e11a803280bb189430f86611ef9003e02e800f013e0dc43578093052a1d0c3da409f8126003c02e80c10b12016c29a8295028a118401884771336045c06a86bd05160e6407e409380b6003c02e81c9073e0994097405f9386223c49a88b7132204ec4d7400f83ca017402d801f0182017c88192c3006a003c04983710d5e0a9c31181c3093e3e9c253809f05220c0c2948217080d027e1408371028a05f435d809f1e1e457204fd1ab003e030404f80db042e21c444788b7132226dc23a81d4813f02fc294855b08be0bb2049c0c1003e003c0f2805b00ba017c88192c309162b348d5803508a60ea411c822123f215142cd8454801f079401a801f00b6) (ReplayFast.packedGroup 6 0x1c444b4406583861abc09d86c71f9a163438d404f801e050c027806503461abc0c18185050605fc35a8575102a048c4094143809e01940bc862d034606843578183038e03c4432865d0512050a0d0cabb0d5e060c07881a115e105e60d186af030605e20d1c6af03060692091caf31526375455d41178d5e070c3288841022d013e00780650246013c3578573030a05fe13b819f1bae352a091c065024618b40bf86af0aee15cc0c280f10d5e060c58381a18cba46e48aa903c830b071c0c1c535121206120bfc1230c5a019402f81a5038605f635e8589043d048e02f804f25524a9c09180f10aee05fc09786da82474aa40be404f809e044c0d2812f0839013e00d805f08ea013a08bc1a7049a1b1a032c1230036060c0d086a50d6a1ab409780650036045a0d0c12f00cd060e007818316de1ad440a88130ec2068495381a302263184578884f1119068e3b0846f0b8e40548c9880b06be30aa0d0c05f0036004c5fc81a5022614d4132846f0a8e129401a83df014d060e00785730aee006c02f803508ea044c5578b070b12118457e83df111a38342ac4179a55205fa091c01b0026003c09189130c9206940e380f1055d048e00d801300be048c1a5803508ea05e448985770ae63c620bcc6290f85048e00d80130c52003c42d40bd812e12fc76d401b8036017c0de801b07b64dbc758822d0179039620a86af1d62018c41f83db0cc20a140bc8182817b162483880bd048a05fa05ec5890349018e1ed82891bbe2382020c00f0349006e02f8041036a006a020c01b0082018c80d812f1a960a0c2d18f5b0d6a37a40e34063a55204bc0bf4051825e0692020c00f034a04bc00dc05100be006c80d800f00822dbc09481ca808304a4521401b8246014402f803520e2006c76380bd1d8e010421081a121e6083410a859b02c643c47e080e509de018c0ec81a3054610f40f886cd0cbe18d205ec595017a165c1a4833683474ac4865873d21ae42a20d0cec72082167400180e11b9e0f040b180a71f823d340d182008247014435c881b0dc2017c0ea81a116de18dc007803507a6006c12f8123267a16740f6858d0d7e07c40bf8eab22860bcc3938a43004a19b40dc83ef00ce15a415a41a18876083410a809504a5048e00d881b0dc220543b08637001e144c2828dcf0a5619b40f880ff0342048c152425f8b12118412f84771b9e1eea12fc3e30fe2219c21d821504a704ec93741f186a60d0443f80da83ab07541a98341086621fc366858f118d075602f8051001e075421a84970c6a07c42c4817f19ca4aa40d241f18832105c363859d0d2207c412980c701fe0a9439e828b00623b4a129cfbf0c4e1cf4725913083e3075c23b87ba83ab003c36686c90b12165c22286bb03e2075452141f18d221a4c036861f006200bc00e884c80a30d5402881f10c620fc483e8c8f247a193c42a41f183e2195402841f186aa094c33e86810c5215fc0f891ad080107c61aa87190d02166c222405184a6017c12f805103cb1964362826280a3196c1aa887f03ca111435d87770a52165439a86cb0d2601442a387530be607c2028c72700a1098e74784eb0f2e1d2212fc35504b71c6434085290a4e13ac36685990889094e02f800f04a6194409442538b121b340eb84190316266c4108884808b1a9c022418d8d360632126c631067d08f635582b0845f0234376421f88c23e0c3dd420784b643320fcc19b05d645120fac6670872142c28887e483af440436341bd882a476c67241b5825e33920afc65d24c904ce25e84030b5904a629a81d70a9a07e2093c37b0e85017e02f802100e31ac414488c524990196566817f1056290a010c05f040e097c135827f038601c403280cb018a03640a8802123f21294094406583c6097c103901304d6017c0e1800f04fe1ae4357806500e2206c3708813102a16fc0ca854f07fa3ea439b81f30166163426986c5024e023400b8027011602fc131915d02be149429585df0b3e087c0da81331056190c27088a282674b2480a8132836b022c1b183831c223f9c3d082d51145019640d86e1102a1fa456e8281036a15cc0328d08836b32545ae8fc519e9049e80986af0b7e05442ef86bb0a9e09fc05980bd09a61b1409381298d360ddc1bc824d0a8d049e357869d045e14e409380531b9901c6237826b0d72206c3d188150ee6017c103825f04fe003c0f190130d5e01c4046808b0196153c1fe81f51f5207cc8ca407188fa11fc103901304d6017c0e186af04be3c0c03880c50836012c36583d5119a129c2cb81bc80e311fc23e805f1e061abc103901303c6003c135825f04fe1ae48ec846f10361e8c40a87730b7e153c1fe81f51f521cdc0f98327045e3734019869d027a167c05986c5043e159c1dc83bb054a04a403892a502ee3aac0da92d725964d1425b851b169d087e40a87730ec2204c1a7821f0d4208f41b0923507ca0f9c8b482cf0aba2e5a11ecb55105604ca059c6c7016616720fac1f504a608f4993828084ff0f8c29a824723b6162413f856b0836142c3a5426b840e017c35781c303c649240d3828f03861abc0d3826b052207cc7d483fd0b2e086a148c08b011a4652135c26b200a0a3e24f8f61081e0b82140ccf70ae6342a13fc24723b61fc420d80b284d70f8c2c48f6084bb1e742d986af04b9094e1298b5e84cb))))) (q (q (q (ReplayFast.packedGroup 6 0x5942ac41798382097c1318b1b0aea36940bc83b684c7097c6bb82630ae609fc6d2426382f2070212fc40b04b707040f9c62d228d070600781c11b5e4b0460f8d4d1f9611d46bb41c1801e015c0e08dbb106e0fec4df8d770ae636942c485351226126497c896d03e6483c8f741c1974e003c60f80571a360cbc6bb85731b4a162429a856d02ee3a2c02b8d1b07fa0ffc8ed8c8a82f318c48a3840a80af015c83c8057203605e467185351aee003c6d78265191616249c18d931c1a29ac0948d4d02a646c423a890d1f9d05e61318da480af102c12f80571b260df46d792c104ca322c1af8ba714d6054c88b875f0ed220341fe81c10ef209d470682991f2d015e5d381851b72015c3ba825b19b5015e1328c8b14d60d7c4df87630eda44548c3823b02564c846c9880d07fa451413a89bb0032015c0bc85dc84d70f6c4d84265937e0392131c5731aed097e0078c1e84b70d841598df907ca05dc1fe81c184260fcc13a81c101ee014c735424d9dda22da04dc44f09be13d4379809a832312540c842339c6a0392047c41507b61de423383db001e03940468029011e005c71a827100363dec49a421fa1de136c7634219846645ca010c24d12ba0084670821901ca313210ccd37043e34bc0efc239216503861598f2922e50086010821f1a5e25740c980e10842004c69b402181c234cc10c8d311a6a00845b6832f109234da010c21f1a5e098410c802081c3077c69a82191a6234dc07086a10d6a206c370925f16da087c697825384c2017a0efc65104a5038610f8d2f043234c44ad89570c6e4d9415682531a6a190431f825b16da34dc19786a10d6a1b7c0d98815103e1d3c3c682d91c2a038427281de84b7087c4cb8d2e84a7087c69793650b661c1410f8d2f03da1ba2010c0211a6d09360078be4843300d4690825316da086432e8d33049a1ac42d88ca308b20acc1449329263e231423190bb09ba42c2129c24d0b62257431988d30eaa1762126cd37189a003c02f937f17c908e611d805e8433003c5f28d370432087c69791ed2166313210fc5c50069086669b823b00be00d2100cfa50386258c06d41f787660f7a0ccc26d04b200ca092c69d045604947d84077a19a243423540398dca36f40cc803900ed042631781f32576194428485170cf619f47f28593021107ce8b684d124b6142c36641ef84e607bc35881f184e607bc14481f10caa17f20f8c00f0b8a1a5c0f8932d12963bc40f985470256236495482f7113907ce2e28e7083e31a5c60b854708de167c6fa41ef800a004a0f6c22905863dfc98386530c5219f20f4c229001e09c203fc07f22dd079673f8fe483b3165c279856c83ab1d0c86641cb8e86133a0dec4a50946031c3d841b99d82370c2558ebe819b033401592b7011e26fc4d08977098606a625989c283470d847e141938d5e070c45041858c5645120bcc84702a1050690a863710523fe2068c74309a9024e4428141027a034404941598d5e010a072c83f082a173c0e1850f026a039406d414b882a476a0a1c08f19e103a63b0877301d100160078004822b1a4c201409f9e76027a025c5910cc63bba002c0050d72204c3b488150ee61d84028804b022a0d1c1f9821304ea0ff40748a1d18560d7c4068cb0822b012c00286b9102a1f543b0877310261da41a3805107e61714109827507fa03a480d80351d4e4b3c3458a250de2203466140e9a2e62a749a2404b830a1ae440a80051c0a01442e2804b167a0d7c3528b830d72204c3d98769228a18d44f48b79101a054c1fe83b104ea057c193835306822dfc59981a30bce2dec2978550809706142e28051000a451431a804b006a1a9430386b9102a3814409876910361b843d187d5084211d48f88f6301d2146c46e85e9036612dc27d8305035201d432687a7066903a61af89f3171e050c0bc880c8097014425e81850d722054702881b0dc22d240288b370ae603c45a081591689001635c88150faa01448a28005068e18b41a785a3201e3b940258bb50d4a11bc0249145059a14344098769102a0fcc5e28367206614b4228854713fa03a422283fd02720eb408a8fda81d304ac0f98bdf17e5012e35c88150faa01448a280050c5a0d3c2e292cf0069001602881850b8a00145da8bfd0d72204c3b489fd17e6054c5e28bcf006a0ff43bc8275053e0c9c1a983410c3a08d402581a30a26064c0f7400580a2061435c81b9244212f48a285c50c6a181c28688130ed2206c37087a3102a1f542108195037a00d41f084751d4e47c428d88dd096212dc7b1868b0b4e06cc27d80e900760c9c13a83fd1e2e0eb40e58305029600120e5c8150f5a0ca43bd864d0ae613a43f987a9098906f640d86e1102a1f542e28573177205640de8bbc837345142e281b90c6906f68f8803483732f046048a0910261da45e892c9179e1f7413283fd03e209d2025c54500964c820dac1e91eb9068e29a8132834308d411c9188830b01441aa827503ca096a0bfc5a1216d05e61fe815e80a3003c0278051003608ec8b1841c82874aa45d241238e4e4df2027c1f70037003c027805f19ca048c027805f00362fdc5778c5f0432292200dc00f0036013c02f8ce502471abc0c1401b8aee017c00d804f0026316454c8afb19ca06d44898b0f16261ad4091881b02561e8c442803508de4ba2091c04f00be) (ReplayFast.packedGroup 6 0x1d743e285810b0640fc05d83348137162429a856b23623ac404680c11212406c38b409786f61342046c115194d00be2c48077011615ac1f884d1005e062c27980c310ce23d417d408b8d2614f408886ca80ef16249c1856f03ae14ec285901b09a101ce13a8145067901862c8850b0931016611d801a809b14d42b6888522f2415a01cca0b009a280c02c8039141101660018a031416013602c8005009901660b88a010296013602c804d1409016635680590cba09ca026c9fb13f2178c4fe91f10faa1ffc0268a0902e6244c02c404d8a3644d402689e280b3282c02c8a0504f61954504863700c21a8c4ff4061869e168c13f86b5102a206c3f486e11fc227f202cca0b2342206c37088150fd20d3c2d186a1227e08ec13f826d00b237ac4fe40599412089c00d404d940a282c9438253140500e602689fb13fa1ae440d86e111ba18dc4fe851b00be19c401c89f9030a0d3c31c8a050d5a09ca01cc32f04c2278a013c20700e5000e0018535004e15ac2c3858b265a407c2ca88de804f18bc7fa808b0212496c866859c800700e4317810900ee14a4001821f0346022c334802700b2449c82a8e53039e0184046809723362ba41aa8283015a435485d8edb05a2055c5c8857d1735025e013808b0c5e042403b805920aa087c729808d0a52000c00783df15d202b405e8192811b000c007862f228a02d41ef816b10ba064a02cc027043e000c00781090c5e025c02c9013106e451412d83df1c5206a40c94059843e025c0458e0f0212000c046862f019a07ec09f809b22e2016204dce0f0256065c17f811f1c0d025e0848003011a009c007821f0346022c04b812b02da490c17f9059016a047c0668fef0262388a04bc10900060234013821f0346022c04b90591e3602a40ca8837016a06ec0d881491d4a3fbc2a281c501be00dc04d40a98116025c78d80030c5e3ebc2a28e851f7a41242a58d2b0956413a04bc10900060234013852902d602d406681fb027e18bc41b842d1e460fc40668061011219a4056825b012e2e146bd8d69197a0acc25484c101da428a04bc061011202a46d48bab0976025c25480ed1d7902a60b484bf01522e6a066cb1f161a12fc57b40598212000c29480ad0c5e01dc05e8027001e01640c983de80b304240018529015a18bc03b80bd0a4e068c04582fd0d2217642a28058816b000c00781a3021218bc8098837228a096c1ef821b03260eec0d48fac804f087c317810900ee000c007808b1c764104877808d02da3d342a280271d0a176480980cd02a102360aa8a6e804f3dd47d78ec70a8a1d6487180a709be34aa001c05f04c2017c11d8109001e068c045862f050e009c00180130d5e1b1c31b80390a5204d4046801713061a8477a85150a8a1764359859f102a206c3b087d9041617ac464848d11ad00e60d1808b0b39009e32c85270cf5000e045821f00be18bc0849145223602d40d18eb108420a1411d800f0cd213ac36586cd0d221a7c2ec846f0b3a144c33b85450d66016440a881b0ec21e8c001811f0072056c2588205096d000e0138002816b14a41ac81068007017c3178109228a446c0d18eb1050e0a14045859d10fe149c2948f8505fa1b3434893810bb2151402c80031d723abc74180b51d95000e0018efd16e9016678d80031cdd009e0d1862f043e451402f800f01160bfc2038059028e009c08c8827106a31a424b86590a5208c201cc039139244544e54205a316018403a816d1d4a416481690451fde081427c92f484df1b2c137869c843f068c045862f0a3a49248a6859c834718bc2ca868306960d5c33d8511106a0424143858f0d7e1b140d1901f05320a340668de30025082e1c092350d16247449290b71259048640a8761070e0692048cd2b17c632843519106811718bc2cd808b0cf6165c048820b0f010246317859b0d06048441b810905be23a41aa800f07f5022e317859b0d06165c09088c105320244045808d21e643c4877900d043e15844be40bd916e223c4e18991017a26ba126cbd90ae62f520d1c73500be4c8a090c59b02420a2421f800f0baa042408083df068609341a5934b0d22167c2cb805f0cb218dc3a586cb11da270c49a81a907fa068a126c1c3042d04862cd85d50512492c31785db24921af42db834b0e82217c3e081210326017c126428985120a2c92488df229a0aaa145c43b106d0a26317867d00be196432d81090c5e0a24903874b2026450c75588b68513227c10b858f03c21b2c348934a82131ba44a288e30b6618bc37481090d7a2294868428584520a0e16291fb06350816706908b0ea60812140c6c7034204ce349813284ff3d6c1a7423d811e0d3a0bbc177258e30445e08d85121216242738c0909322fbc504874502a61acc40987690f6609fc1fe880d047a0d7424687850d5a307213fcfd9183a12347ea4177a58e304429a86b9102a1dcc484938323b61abc0bb83fd0f0a0cc45e8427b80261abc139c0cf02e509b635a88150fd20d3c2d189e304da184415989f684db0d3c7ad84dd13f9099624985ab0bd50076018801d04e1098e3a5825f8b12033c19286ca826f04dc1d590e681db1fec076875684b7450c18941c1848a0f1a0bcc2d710ae1d420b2c02f10422214267405799b6015c00781791916102c6bb857304b6369413d85890a6a364c97c8a6b07be)) (q (ReplayFast.packedGroup 6 0xe48b98060811718848d2862480fb10541ed8e6680f3082479e4077979e03a43b5407382421ae2037c00f009901b600783de80c3001c0b7405b8d4e0992026c1771849012e348806c808f18a4244403d847248d201bc6b5102a206c3a780318dc200be897806f24bd009e119834e804709142d18361056648d472f88ab0eca1d7c02384a10fbe48543f782d70c1a18447fc80e3033a137c18884f703a647da00ec2b322e603840a0875e802301f44029308800f001c0978010800f001c008858900d60adc00e869b005d00766718011056e162403586ad03a9001e2c48499002216240358fd90d5a001c15b801d03aa141c1e18700803b004400382b70b1201ac3568022800f004400385b10d5a07243c24007803a14d40034023800e1a6c0ea4007802216247ec86ad000e3ed49c1401d8b12004403581810cca0f8c04e8277032a00d4484820101f203fc2cd801d01ba0e940078fd90d5a178c0038535093215143c2826f18de1d140fb83c3093642441da81b90fda0c0404181cf04fa204439d84f90dea38cc04c90a4803b040408287f08023003c01180110fe2009c00e800707c6162401881c30d5e476c2fa825f1212036c07f853508c212644428785024a07dc4284031800e003c011801d00221fc41f1858907be00c41918037110a17d48a68f06806300443f8801d0b1200c401bc0c308c2126444281e7121a4aec7004031801e001c1ef802300221fc401383e30bea00c498d80da8063008c00e80110fe2162412f86610d2600be2b5890d0a8d008e00887f1004e001c1f18589048e033c366800f0d2615ac9c1892b03ce0f7c011921300ae004c48592910b121b341238007019e1a4c9c189bd0d22003c1ef856b12560f8c00887f1004e079c011921300ae004c31086bb126e00bc00e861320e6048c026402380460c847df80ff203900be2c48247000e1b340678693270626f42b580110fe2009c00e936510b1009e2c484ff0a0a25c200ec58900221fc408e801d000e009c485812d08c1009e00e80110fe200bc0678505004e2632017c7f10b121a4c2b5800f1eea4332013c0110b121b2c12f80cf03ce08bc333401d80221fc477b80070b12009c34986af0ad64e0c7bb84ff03621af401784d10062202400e80030a5500c600887f10b121a4c2b584ff1eee0f8c3608781252207d200ec00f000e16243668809049e0c5c1908f6b003a0a92017c00f000e1624485861520021b34404824f1c260c841ef82a8804f00443f8858904be033c28285350ad64e0c7bb81b1045e02cc30a86bc80230f8c2c48011004e08440d593830ade1a4c12f809f04c5009e2c48011023a001c0138d530d260762013c5890022070c4cd846080230f8c00886af004e098c0c14027802201841234011800e00444898589004e078401780cf0d2615ac20f80d910c500be01381e1000e4702013c0070022244c1f185890d961b3434986590cb615ac9c1874b016d00460088027005e162400386cd0d961a4c9c181dd07c604ec009856b1ee6383425c8637001e00d401883df1bdd00c602b86f1192231cc00a87e1085500be01385890d961a4c2b5892b001e0044003810301f60f7c2084027804e00bc06280fb000e003c1ef901c805f078400391c103c2009c00380cf0d264e0c0178321042e06b4003800f07be0aa4067869301a6151a017c589000e0942013cf690202162436586cd0d260c642b5850b005d004600385890006004408080271ed21b3418c9013044200ba013c46d00b500462c484990b1200443668007019e1a4c9c189bd26ca216406c82508023000c1f1850b0022009c3a586670c2a00bc07a800f000e1af442983fa805f0f8c2c485651e86053c9c140278a161984431400787c616240258007042608343cb821511fa036c36586cd0cc21a4c05b9382800f012c01785890fe2001c01880cf03ae1b3434984190ad6062c4cd802d004e44c49b281648063001c3f8804b0b1200c4061803700d6009c4c64037806e1fc401880070b12030c07f8eb109ce11840c1899b0d3e0bfc06080390882078c11d91070bf100de2c480070062030c47e80c500961fc429486670c2a05f2018c0070fe2012c2c483e305fa1a4c9c1803101aa1984013403180960f8c3f880db0062000c6e740318b12012c275800f000e1fc429592bb0251001e3f88589000e09d436586cd0632041409940078cf20fcc0ca87f1009600bc2c48eb108420f8c20c84eb082e41cc06e810501fe03e44b592290a8a338c03981810bc21af403b84d1058e49bc018844b20be1714045803d006e01e4375879508f6444c8858007212d022e72c8e4d1c5e396c6e38e291c3e48b427c8083044501de303862b0c2e00d401e8e2f1b8e2094714403d806e00f407387a10af2071201ecef9209d00de01b803d1d9d01ce671804b0b1203044848eb10d8245143c28615012d012e017858901b2031c06b804b0fe213fc282828111f9012e02580d7018e03642c48eb1042623f4285809f0d9a1a4c0ec8435086e00648af901c805f16241f8906f00ee01cc045856b005e132c0078128805f01cc1f183f1200200ba039c07707e241bc16685891d6210841f18555032a084c8d8818700e6105c01a808d20e60cf47c28ef71c1a03742a2809b0d5a1784224922d0152080c82790490956383a054c72d0e4a) (q (ReplayFast.packedGroup 6 0x12e133805e8067070c003809b00c900ae0028007033e1ad4954882b1a0d00a63d9876906be3a740a983b10bca154200bc75f222900260098005800a094c0048005000e003c02f8029002e18ac2d9805d079e049c1158161234d005e014887f000a017c004800700560fcc109805500a608ac00b402b800a001c014805f0476003c0d290b300cd00a60028063082a000c004807d0196039200bc00f228a37342eb85d30a8e046c97340098012005c002805f00061ab400383f3030a1af402a80691e6e02ac4dd91b10d8609d2004c005001e00a400280030d5e1ab4003800f0012469c034818f02c621fc02f823b00e604ac99588728013001402f80071efa4c1c114831f082e18ac004401784260014007801700533dd49884017800a017c13382550d5e08340b18213000e005c095805f0476003c039401790fe063c99580328013012c3664005802e0fcc00384bd0426002401580052362163419e820f0889001600b8009005612f400385950136001465382fc800b00a40028017097a00242ca802b000e084c04d88f5180e3cfc05283f3001e1a4c35e81f303f21c2417282fb0da611142828501247a00d4152905f0e4e151c1a6812b069e467c669402b88320ae2004c017042612f4004841900f2163c0f58080801300a400b8007005606840cd80f923621b0c06392a50142003c03f8009077900ae10984bd04ea02542c680828053005c20a8a06802f001c0678017000a001c214802b002e001460386b5102a0014003800f186237943b080cc802f003c0728029002e09c400d407d811e153a015c0d101ca03447d2802b22de01f2067c22d019d034600380cf800a339204ac3f31e7a110c04a8f928047445491a8c2a803b008c00e40c18d46154a031c6b9102a1d84031805f04761c8c2d89311265102f634d835d0e15018e05e8eb1082a1ac403140bd801e1ac435c881b0dc2195c7a391ed02ee18dc00392d111ba2f544158b28817719743d588fb0786072a059c1cd09e203bc20992b3016501ee166807b04521abc0b0407ba6ca01ec357850b0b6618ac71a825504ce17647d8837903c900060008478816f00040a640b580024712059c001248102a68df8c0c813f146c5fa409d98222e649548d9e813703140638e9281332c142bb8d60812f1bf48974089865e067c5994087833e00da042c0851a7e32941b0803500be08ec1c08767103e067c35a4085801e2f9a041c6cd0bea1672040d1b104263cf408281450a5501be10980f3036a066a029c21307e61a4c34d80d100de0744029406f8a72084c1f98541032206fa011c0010045009e00392c28003025c000800b902a1ae2000c00f00021dcc04b86b50d4623543fc89228003003c04180890ee601bc01380970102021404388bf22fa0fac45d835d0d5e000405485b300be386434e82591b99000604280870ee6009c1f4917d07d61a1c34580891176025c1fe806f0d5e44fc166881b0fb2002c0008ddb0496103439891cb092217b431b86c8810702243b9874f00de009c0428083010e003c44888bf0e4245f41f488e711760ff43578d8281131dcc3fc809706fa022444d8099254e094c04f40998ee61fe4044889b012e08ec00d81f300dd02261be87730e9e025c04180870fde02ec11c809e80df026c40a87ad0faa01bc04c8985012e009c21080130112020c4b791f108ea10342bb84e90d62222428d81f1138102660378097090e3c443f5406f80de103404d88150fd21dcc0078089010e02dc2d4861080df026c40a87e90ee61d3c0078097004e10840098081013e3e440378e3d00be14e429b823b0332026404e88b28133025c01380890106021c3908891115e42147e3406f812e026c40a8773001e0214043835d013e017c11d8fc707d622fa013c0970d72026440a8773004e02d4037800f0ee64d7404f87e90ee61d3c04b8083010e001424380b30fde08f2037c9330ff201ba05ac815016a24cc3179171012e017c44d874f0106021c0fe40b5801e20543b987f900060132013c099004e205405a80bd012e0014060901b1365033602c91148183025c12980b4817b1fa404480870c22488c1a886890d16103431b87b90ee6021404480870d5a3bbc364857b07fa158c1f68007124d02d604b8005102a1dcc04280b5017a240c4548d2d125102f604b805f0476003c3b980bd11221fe444d40bd8e9e02ee041808705b502d604b8005016a22a43eb889700be20543b0823b0fce445444840b58176003c05a40bb902a1d3c043808305b608ec3b987f9012e001402f8928816b025c00288150e9e020c04388db03fa017c04b4027812e20543f48099004e121c05a92a9001e08f205ac8150132009c3b980b3102a1dcc3f48027090e1f5405a901b016f0d3c3fc892e816b02040428089010626541eb837126de3cb412b823b1372172c206859f0d621a7405a900b1d8606bc0c640b58d62046c2348032816717140428083010e226c3fc8891132a0f5c9b78f2d03d23acc7fe8647035e200a013c00f102a02cc05a8027102a02dc059409d812e020c043809c816f1dcc3fc8233125d02d63f48097010e120c1a88bfb081902ce3b980a9801e027e42588da8133026404d409d84720b6a04cc8150ee6003c04c409b8d72025a04cc8c30ff2245a04bc097000e26b204bc573131d02360a985fe80c3) (ReplayFast.packedGroup 6 0x4c02881f3000e01b40108059003e00b405383c1037a0cb201ac0210052001435c88150ec2004c028806d0d7a0164016812b0ea606dc2a28061080e06f4053402d8052001401a802d016100d6003802500da014400987471f8200d4089846f0a8e1a4c1e7896121de157c80640359ab2292c0a98c60805f001c0078005005200949088051002607cc35988150ec215cc61d8bd5222e2d72014c005005e31040078bdb06be004c003802519fe28b40a980291a224a540af40298a5e1a94014922e805f00bc00389d0805f003c0178c03007202345e5402f8d4a001401a801303e61adc4098769000e00941af802f13da2e24297880d00520ff40af8b9c805f001400990b30d4a1adc40f878d102a1dcc4098007004a3b640178cc100b214bc0148cd0805f001c780401f9042151400f402b88fa11fc7814025808200ec0128085001e000c113802b005e1a8401b8c0b134631d45c986b9034e205440d88130ec21f643d981591b3a16a40e1896d0b1a29646bf857b01b6123410e9199008a14c406e85ef2126030432282250702090c05b4037810a00ec01786a1001e1ad440a87d523e22fd4017808500761a8435a88150faa47c40208025044e4aa45bd402f8082009401d8227001e00bc0f78b9525523032017c041004a00ec1138003001e013c6058d071726366c35c876f102a207c1fe87610ee61e34212930f198d00ae012803b0006013c1d28013108200ac017899f1b3500be0158041004a00ec113800f03de02a48598c0c80570104012803b009e0e940098651044e02142f180470056010c348806d21a20ab439e81ed212241b40178775006e044c8998475196500de0208025044e003c0278efb16c100be8dd803a80570104012803b009e1a941138003001e06546058d071726331c1b090b307fe04e48ce8243101e1bec0b3810b026d009601d802b04a600bc01d80250d7220543ea800f010a0d3c60592cf17e900be01d8085008200ac027802500261ae440a87d5005e36744d48d6523e200fc6d1402f807600bc012802b0082021402780130d72206c3ec8037134635fc00a8d9b007f070c04d8200806f00ec04286b9102a1f5440985a31dca4b3c2378d550d464054659402f8076009404286b9102a1f546d38d9f259e359a015c025005600dc01f802f172e00ec35c88150faa2e4c2d180851d4e2dea017c03b009e1ae440f878d10361b849548d071b3a482448d808907fa00bc6cd403f806e0df4015803b0d7220543b08055010a00fc029923516a500fe020803b0d7220543b0923510361b840ca86710a36147c5a987610e9e0b741c3803f06d1014e197805280ab08e401d4037805600ec02780250d72207c3c6881b0dc2003c5ec834f165a482448d925f07fa3034017c63724c900ae015800f182100ae01d837d013a08e401d86b9102a1d8401b40258076003c017802500560272012c03b001e013c042802517b200ac596832f033e027c0d9402b83e60102012c041007600ac02792a9004a07cc5b04025807600ac954804100aa092412081f3010a00ec0cf86b513d62e1c5bd88151036204c40f80250a3611d43ea87a30dc21ecc3c686711b7e172425883e106660cac5ca868909f602dc935806a80b3376c304402b807600bc007804f0082341c6058cc703e62e4c197802b18ea1a941ff86de80571abc0154055807600bc95386b9102a1d8491a8cc6805f003c027803b04a600bc5ec8b6100aa08ec03d90b3187d00be01d805f007600bc35c88150ec2003c608823b006f48d4666402f806e00ec2d9804b1c6a094c0178055047609546e6805916821ae4357881523d21a7202cc0870075015602f803a805f094c0078b2d0d72205440d874f0dc208e401740378076094c00786a500be08ec02a803721662cb202ac03b03be3042029c04f17b248d464c404f800a00ee02080531b0e015463e86ab07f2003c6098ccf06c235a40278da11356021411386bd08ea36ac3168da9004e05d42d18ee50a6214cc73182ef0fa63f2c31e863b00ea00ec3b4824101d602d202ac053009e36846b489af008202141138033038636ac6d4809b0b460804731863900ad014e0108d69009e368423a800f18262e6c1228fcb199d013e0278633228e0102027c0531b52003c6098b9b199e000c6d580551a1e013c63e86af065e0d846b480850a3626bc03280c700b2015c7ce91350fb61ffc40083fd0ec21edc3658d87004e15ec24686a7102d016635780bb02bd014e0078c131736333c0018dab00aa343c0278c7d065e05e411d807100a501560018dab135e01040c2806f00aa373c07c81a080ab2e6c6678da905664a9402082131ad2021428d800f18264cf40d080c501ee0b1c13a8e2520560ff410c816d004d014e3e68056809f0cbc1ff8edd077e47542128da9055a36843c5904b26c9010602089d70aee291c020c0210312013c0208131033e0164301404f80aa2c340078a9700a6018c0278b0480ab2be45868b0700a60e94246819f0d6e206c3ec88150ec21f540078a9700aa2c142d08ea702fe1e44187822504f21b7439d405580a6000c58580151612017c130807b1501014e0078a9700a6077c555405380a2026201ac01b0476003c02890b322fd00c63b284a10061008601a8053001e001c02f8085004208ec2b9809080a734ac2b980071a7d)))) (q (q (ReplayFast.packedGroup 5 0x17c13382551b9a00242b980110d5e1a72008c05f0476094c00486b9102a1d84002800f005602f40bb834f00222f52006c05f04a6003c00681508023002435c881b0dc21f6401080630022005408740118d7220543b0800f002100a601280090d72206c3ec8021000a000400d857319e635b43578d57105600545be803f1ad5004e012800500261ae440a87e90ee600040078573196a2df45fb8d6d1bf20d8498482b30abe0ff430786371f99007e1d286b91036207c370878d24be44d470a9209062202ca00dc0011fd5002e6728001806a001402885c5003e001c014800106e20d74012800b007600cc65c400b8d722054005801b00822fca019c00b005200ec0788d73130e00fa014c1f300150006000800b07f2003c00d92a7047600a40198cb901e2001c01f8d728067000400583f9001e006c953823b006600a605f80cb130e076c7d1814280370d3c467803280031ae440d87d9102a1f54409800b0036168c8078ee50476012439c803b178a233c4658bf3000e1a8c01280290a5e08043df8bf906da0dbc000403b80361ae440a87d5201e3b94024846f0b46206c3ec87611026002c12091930076247c6588921000e1a8c01487bf04020d9465b8001802a18e4000403b8d7220543b08813001640548b980f10d4604ac6ac897b110a00fa000c05b0001006e00d800b1976089c028401b80a2002c0f9803b06c2002c35c8fc7102a204c11d87d50036089c6ae8d790d46168c6e58ee48077002c007804d000e089c0d240298186026a008ccb7246a2fe2005c005001e00a4008800b00761ae4954881b103e05dc370878d04d100a6014800f000e0932014d2a90023001c012800f0d722054409857300222ca45c0804716f2168c35181fe8023001c01286b90ae6205402c800f1652011c078802880170144005800f00220f8c012857311b238144514011806a003c027804503de00ec35786b910261ecc00587e90ee61f5401480f11b7e458c594834f1196012411f801102ba25b4346836f089e2fcc2bd91990001013e007800b006a011e5a78e051789011642086290076002c3ea86510d5e069c0ac81ef0a6a08dc05c892b21a2167c2e085f101250106351852f1c3900ee2e2801e805f41e41a3827507fa084c135800f07e610840178027000e00942b980399abe32f4633807717fd00de0038570806b001c2b98024805b001c0124009800a01b401a801f001200b401b847d007200ec9b28f7f1efa1d3406292b0807718ac2d9831f000e022a01ccec9003d00de00f8517001100d6129801e805b017c00fc00f000e00942b9801e80532dfc9548bf8803f00d435d8029000a) (ReplayFast.packedGroup 4 0xcc05689bb003a0064006403386a60d5400b801d1a7a00360068023005900062b98000804b451400b401f8ae6007a008c035002100862468020804715548c4401d805e08d2006c0c90369002e01a801a800f002400d81c1003d000e0198003006e002c00285a3006a001c012800f001a006c00f801500120074004852f048a168c01486ab22d21d7c0114033844e005e00380328017000c01b801726ba045c07e803b0b4207cc0078035000e009400d80150026002c014852f00120d7c940817b07fe23ca00bc035000e00940018037001e006c00a8159003e14bc014824500861ab401d8dfd002d00f635580ae8073006c122801e8003000401c4037800200da013c001004d00ee0008056806700040c4402b80022642014c00118cd007e0008b84803700045ff40158002357a009c00119f500460008d7c801b00044c5400b80022bda004c001197900160008007257d000600280070002002a002c6b9102a1d84000800f000e069401e81c68003002400686af0002017c71a85b3009609546e6869d0056145a000c0090d5e003435c80050002001c01281f302b215cc00d8cf310562df2006c007001a000c0068227002500360128001001a25fc00482530ae6001435c88150ec2003c49d89891146233c417803d003d00360128029001a)) (q (ReplayFast.packedGroup 3 0x1d9c347803b040208440518524803300b429785a30032080401d86390d4e0084947401984223c52005d013002d00060038001005a007c005800500120acc1b0802d001e15cc0098097126208ec01c8029006e01c43e6803a800f001c0f98016800f0004003800b801e002a003c017005a0064003801d005a002402c803b0ae6005417a8021004a08ec0189234804b38d43ce847f04ba009c00a806d005204348c7401d803e00b2003c02d001e00dc02c803b0ae6001a004c035001100662b98012801b00bc00b400180320f6c006800f004e00b400b821307e609d41fe8000803300344b58016801b00941a9834706aa) (q (ReplayFast.packedGroup 1 0x6000800d0002001c002802d001600dc2b985a3005a003c004802b0036004c1b0801707f21af400a80270a5e00f401481c3003204ac09e91730046) (ReplayFast.packedGroup 0 0x80030021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33839 : (runProg 6 (evenMask 217) (s33839,get4 s33839 0) p33839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33839 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,Z7337,(R u1 Z4 1)⟩,⟨(R Z780 u48 48),(R Z4791 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1555,(R Z5382 u107 107),Z1555,Z1555⟩,⟨(R Z2663 u116 116),Z6773,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z194,Z4099,(R (R Z7555 u52 52) u116 116),Z194⟩,⟨(R u84 Z945 84),Z4929,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5495,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6912,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4346,Z7784,(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5026 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z5620 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩,⟨⟨Z621,(R Z4535 u102 102),Z621,Z621⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5264 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2424 u48 48) u63 63),(R Z5791 u107 107),(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,⟨Z3611,(R (R Z7186 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7413 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z821 1),(R (R Z4820 u76 76) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1606,Z5412,Z1606,Z1606⟩,⟨(R Z2767 u125 125),Z6821,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z284,(R Z4208 u100 100),Z7637,Z284⟩,⟨(R u84 Z1017 84),(R Z4952 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1814 u100 100),(R (R (R Z5521 u93 93) u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3020 57),Z6938,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4380 u93 93) u102 102),(R (R Z7832 u52 52) u116 116),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z5054 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u48 48),(R (R (R Z5654 u100 100) u102 102) u107 107),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3446,Z7088,Z3446,Z3446⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4616 u107 107) u124 124),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1339 u122 122),(R Z5301 u124 124),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2509 57),(R Z5826 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R (R Z7225 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3992 u76 76),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z873,(R (R Z4846 u76 76) u100 100),Z873,Z873⟩,⟨(R Z1654 u128 128),Z5437,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2832,Z6857,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z319 71),(R Z4260 u93 93),(R (R Z7687 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1062,(R Z4973 u93 93),Z1062,Z1062⟩,⟨Z1885,(R (R Z5553 u93 93) u107 107),Z1885,Z1885⟩,⟨(R u127 Z3255 127),(R Z6994 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z484 106),Z4440,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1213 84),Z5214,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5693 u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3505,Z7122,Z3505,Z3505⟩⟩,⟨⟨(R Z702 u110 110),Z4711,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1377,Z5324,Z1377,Z1377⟩,⟨(R u121 Z2551 121),Z6716,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3743,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,Z7504,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z4890 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1695 65),(R Z5459 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2866 127),Z6887,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4298,(R Z7743 u28 28),(R u7 Z336 7)⟩,⟨Z1107,(R Z4994 u100 100),Z1107,Z1107⟩,⟨(R u46 Z1935 46),(R (R Z5589 u100 100) u107 107),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3335,(R (R Z7036 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4484 u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u57 Z1242 57),Z5239,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z5726 u102 102),Z2310,Z2310⟩,⟨Z3564,Z7157,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4749 u76 76) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1461,Z5349,Z1461,Z1461⟩,⟨(R (R Z2612 u116 116) u122 122),Z6752,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3786,(R (R Z7290 u52 52) u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R Z7355 u28 28),(R u1 Z9 1)⟩,⟨Z787,(R Z4796 u76 76),Z787,Z787⟩,⟨Z1564,(R Z5387 u107 107),Z1564,Z1564⟩,⟨Z2735,(R Z6783 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4107,(R Z7590 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R Z4935 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1770,Z5500,Z1770,Z1770⟩,⟨(R u57 Z2945 57),Z6919,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,Z4350,(R (R Z7796 u52 52) u116 116),Z387⟩,⟨(R u7 Z1143 7),Z5032,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5627,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩,⟨⟨Z632,(R Z4544 u102 102),Z632,Z632⟩,⟨Z1316,(R Z5279 u107 107),Z1316,Z1316⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z5802 u107 107),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3616,Z7196,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3895 u76 76),Z7428,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R (R Z4827 u76 76) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5419 u93 93) u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2800 126),(R (R Z6827 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4231,(R (R (R Z7650 u28 28) u52 52) u116 116),(R Z295 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4957 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1819,(R (R Z5527 u93 93) u100 100),Z1819,Z1819⟩,⟨(R u57 Z3033 57),Z6953,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4399 u93 93),(R (R Z7846 u52 52) u116 116),Z436⟩,⟨Z1186,(R Z5197 u102 102),Z1186,Z1186⟩,⟨(R u112 Z2076 112),(R (R Z5660 u100 100) u102 102),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3471,Z7095,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z670 46),Z4636,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1358,Z5307,Z1358,Z1358⟩,⟨(R u57 Z2518 57),(R Z5833 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7232,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4006 u76 76) u102 102),(R (R Z7466 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z884,(R (R Z4853 u76 76) u102 102),Z884,Z884⟩,⟨(R Z1658 u128 128),(R Z5441 u124 124),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2849 u63 63),Z6863,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4268 u100 100),(R Z7694 u28 28),(R u71 Z324 71)⟩,⟨(R Z1074 u93 93),(R (R Z4977 u93 93) u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1909,(R Z5561 u93 93),Z1909,Z1909⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7003,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z493,Z4455,Z493,Z493⟩,⟨(R u84 Z1220 84),Z5219,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2207,(R Z5698 u100 100),Z2207,Z2207⟩,⟨Z3521,(R Z7131 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R Z4735 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1386,(R Z5332 u93 93),Z1386,Z1386⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6731,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3754,(R (R Z7263 u52 52) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,Z7516,(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z4895 u76 76),Z907,Z907⟩,⟨(R u65 Z1703 65),(R Z5473 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2878,Z6892,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),(R Z4306 u124 124),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 Z340 7)⟩,⟨Z1116,(R Z4999 u100 100),Z1116,Z1116⟩,⟨(R Z1947 u54 54),(R Z5594 u100 100),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3351,Z7041,Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4492 u100 100),Z548,Z548⟩,⟨(R u57 Z1250 57),(R Z5245 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2336,(R (R Z5730 u102 102) u124 124),Z2336,Z2336⟩,⟨Z3572,Z7162,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4773 u76 76) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5357 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2633,Z6757,Z2633,Z2633⟩,⟨Z3803,(R Z7297 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7367,(R u1 Z17 1)⟩,⟨(R u112 Z799 112),(R (R Z4802 u76 76) u102 102),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1578 u63 63),Z5394,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6798,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4191,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R Z4940 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1777,(R Z5506 u124 124),Z1777,Z1777⟩,⟨(R u121 Z2955 121),Z6923,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4359,(R (R Z7815 u52 52) u116 116),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5043,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5638,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3425,Z7068,Z3425,Z3425⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4548 u102 102) u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1322,(R (R Z5283 u107 107) u124 124),Z1322,Z1322⟩,⟨(R u127 Z2441 127),(R Z5808 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3623,Z7208,Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3955,(R (R Z7442 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4834 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1635,(R Z5425 u93 93),Z1635,Z1635⟩,⟨(R u126 Z2813 126),(R Z6840 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4240,(R (R Z7665 u52 52) u116 116),(R u7 Z302 7)⟩,⟨Z1025,Z4962,Z1025,Z1025⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5533 u93 93) u102 102) u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z3059 121),Z6971,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,(R Z4408 u93 93),Z452,Z452⟩,⟨Z1198,Z5203,Z1198,Z1198⟩,⟨(R u57 Z2097 57),(R (R Z5675 u100 100) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3488,Z7106,Z3488,Z3488⟩⟩,⟨⟨Z684,Z4675,Z684,Z684⟩,⟨(R Z1365 u28 28),Z5314,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2535 121),Z5857,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7242,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4026 u76 76),Z7474,(R u65 Z65 65)⟩,⟨(R u84 Z891 84),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1668 1),(R Z5448 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u127 Z2853 127),Z6871,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4277 u107 107),Z7712,(R u71 Z328 71)⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨(R Z1920 u102 102),(R Z5572 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3317,Z7015,Z3317,Z3317⟩⟩,⟨⟨Z500,(R Z4464 u124 124),Z500,Z500⟩,⟨Z1224,(R (R Z5226 u93 93) u107 107),Z1224,Z1224⟩,⟨(R Z2213 u44 44),(R (R Z5703 u100 100) u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3530,Z7138,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4739 u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1391,(R Z5337 u93 93),Z1391,Z1391⟩,⟨Z2592,(R Z6738 u28 28),Z2592,Z2592⟩,⟨Z3773,Z7272,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z141,Z4072,(R (R (R Z7529 u28 28) u52 52) u116 116),Z141⟩,⟨Z915,(R (R Z4901 u76 76) u124 124),Z915,Z915⟩,⟨Z1713,(R Z5478 u107 107),Z1713,Z1713⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6900,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4315 u93 93),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u7 Z344 7)⟩,⟨Z1123,(R Z5007 u102 102),Z1123,Z1123⟩,⟨(R u7 Z1987 7),(R Z5600 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3357,Z7046,Z3357,Z3357⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4502 u100 100),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),(R Z5252 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5741 u102 102) u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3589,Z7173,Z3589,Z3589⟩⟩,⟨⟨Z754,(R Z4780 u76 76),Z754,Z754⟩,⟨(R u126 Z1541 126),(R (R Z5361 u100 100) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2651,(R (R Z6762 u52 52) u116 116),Z2651,Z2651⟩,⟨Z3818,Z7308,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7385,(R u65 Z21 65)⟩,⟨Z811,(R Z4810 u76 76),Z811,Z811⟩,⟨(R u127 Z1589 127),Z5405,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2757,Z6810,Z2757,Z2757⟩⟩,⟨⟨Z268,Z4196,(R (R Z7616 u52 52) u116 116),Z268⟩,⟨(R u84 Z1007 84),Z4946,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R Z5513 u93 93),Z1788,Z1788⟩,⟨(R u121 Z2962 121),Z6931,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4372 u93 93),(R (R Z7821 u52 52) u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z5048,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z5643,Z2036,Z2036⟩,⟨Z3437,Z7076,Z3437,Z3437⟩⟩,⟨⟨Z654,(R Z4599 u107 107),Z654,Z654⟩,⟨Z1331,Z5289,Z1331,Z1331⟩,⟨(R u112 Z2489 112),(R (R Z5814 u107 107) u124 124),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3644,Z7214,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3982 u76 76),(R Z7446 u28 28),(R u1 Z37 1)⟩,⟨Z859,(R (R Z4841 u76 76) u100 100),Z859,Z859⟩,⟨Z1643,(R Z5431 u100 100),Z1643,Z1643⟩,⟨Z2826,(R Z6845 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),Z4253,Z7675,(R u7 Z314 7)⟩,⟨Z1047,(R (R Z4967 u93 93) u100 100),Z1047,Z1047⟩,⟨Z1871,(R (R Z5538 u93 93) u102 102),Z1871,Z1871⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z6980 u52 52) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4424 u100 100),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1207 u20 20),Z5209,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5681 u100 100),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3498,Z7112,Z3498,Z3498⟩⟩,⟨⟨Z692,Z4695,Z692,Z692⟩,⟨Z1372,Z5319,Z1372,Z1372⟩,⟨(R u121 Z2544 121),(R Z5864 u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3735,(R Z7250 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4038 u76 76),(R (R Z7486 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z897,(R Z4877 u76 76),Z897,Z897⟩,⟨Z1680,(R (R Z5452 u100 100) u124 124),Z1680,Z1680⟩,⟨(R u127 Z2859 127),(R (R Z6881 u52 52) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4284,(R Z7735 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4988,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z1926 46),(R Z5577 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3325,Z7024,Z3325,Z3325⟩⟩,⟨⟨Z515,(R (R Z4478 u100 100) u107 107),Z515,Z515⟩,⟨Z1228,(R (R Z5233 u93 93) u124 124),Z1228,Z1228⟩,⟨(R u46 Z2299 46),(R (R Z5720 u102 102) u107 107),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3546,Z7146,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z4745 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1422 84),Z5344,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6743,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3780,Z7280,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4076 u100 100),Z7540,(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z4924,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1734 u42 42),Z5484,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2920,Z6906,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),(R Z4326 u102 102),(R (R Z7774 u52 52) u116 116),(R u71 Z364 71)⟩,⟨Z1127,(R Z5021 u107 107),Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R Z5605 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3380,(R (R Z7051 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z602,(R (R Z4518 u102 102) u107 107),Z602,Z602⟩,⟨(R u121 Z1277 121),(R (R Z5259 u102 102) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u46 (R Z2370 u42 42) 46) u48 48),(R Z5747 u102 102),(R (R u46 (R Z2370 u42 42) 46) u48 48),(R (R u46 (R Z2370 u42 42) 46) u48 48)⟩,⟨Z3596,(R Z7178 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z769,(R Z4786 u76 76),Z769,Z769⟩,⟨(R u126 Z1546 126),(R Z5368 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2659,Z6767,Z2659,Z2659⟩,⟨Z3824,Z7326,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R (R Z7341 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R Z782 u48 48),(R Z4793 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1556,(R Z5384 u107 107),Z1556,Z1556⟩,⟨(R Z2664 u116 116),Z6774,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4100,(R (R Z7564 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),Z4932,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1766,Z5496,Z1766,Z1766⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z6915 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4347,(R (R Z7785 u52 52) u116 116),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R (R Z5027 u107 107) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5621 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3388,Z7057,Z3388,Z3388⟩⟩,⟨⟨Z625,(R Z4536 u102 102),Z625,Z625⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5265 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z5792 u107 107),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3613,Z7190,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,Z7417,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R (R Z4821 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R Z5413 u124 124),Z1614,Z1614⟩,⟨(R Z2769 u125 125),Z6823,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z287,(R Z4212 u102 102),(R (R Z7641 u52 52) u116 116),Z287⟩,⟨(R (R u84 Z1018 84) u116 116),Z4953,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3021 57),Z6940,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4387 u93 93) u107 107),Z7834,(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5193,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R (R Z5655 u100 100) u102 102),Z2053,Z2053⟩,⟨Z3447,Z7089,Z3447,Z3447⟩⟩,⟨⟨Z663,Z4628,Z663,Z663⟩,⟨(R Z1340 u122 122),Z5303,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2512 57),Z5828,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z7226,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3996 u76 76) u93 93),Z7455,(R u1 Z42 1)⟩,⟨Z881,(R (R (R Z4847 u76 76) u100 100) u124 124),Z881,Z881⟩,⟨(R Z1655 u128 128),Z5438,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2837,Z6860,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z320 71),Z4263,(R Z7689 u28 28),(R u71 Z320 71)⟩,⟨(R Z1070 u93 93),(R Z4974 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1893,(R (R Z5555 u93 93) u107 107),Z1893,Z1893⟩,⟨(R u127 Z3256 127),(R Z6995 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 Z485 106),Z4447,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1215 84),Z5216,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u106 Z2171 106),(R Z5694 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3506,(R (R Z7126 u52 52) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z703 u110 110),(R Z4716 u124 124),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1378,(R (R Z5328 u93 93) u100 100),Z1378,Z1378⟩,⟨Z2556,(R Z6721 u28 28),Z2556,Z2556⟩,⟨Z3749,(R Z7256 u28 28),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,Z7506,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z4891 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1698 65),(R Z5460 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2868 127),Z6889,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4299,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u7 Z337 7)⟩,⟨Z1109,(R Z4996 u100 100),Z1109,Z1109⟩,⟨Z1937,(R Z5590 u100 100),Z1937,Z1937⟩,⟨Z3337,Z7037,Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4489 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u57 Z1244 57),Z5242,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2321 u61 61),(R Z5727 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),(R Z4768 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1464,(R (R Z5352 u100 100) u102 102),Z1464,Z1464⟩,⟨Z2613,Z6753,Z2613,Z2613⟩,⟨Z3789,Z7293,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R Z7356 u28 28),(R u1 Z13 1)⟩,⟨(R u112 Z788 112),(R (R Z4797 u76 76) u124 124),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1565,Z5391,Z1565,Z1565⟩,⟨(R (R Z2740 u54 54) u61 61),Z6785,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4108,(R Z7591 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4937,Z969,Z969⟩,⟨Z1771,(R Z5501 u124 124),Z1771,Z1771⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4351,(R (R Z7801 u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5033,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5628,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3415,Z7063,Z3415,Z3415⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4545 u102 102) u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1317,(R Z5280 u107 107),Z1317,Z1317⟩,⟨(R u112 Z2431 112),(R Z5803 u107 107),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3617,(R (R Z7200 u52 52) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3911,Z7429,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4830 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5420 u93 93) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2803 126),(R Z6829 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4235,Z7654,(R Z296 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4958,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1822,(R (R Z5528 u93 93) u100 100),Z1822,Z1822⟩,⟨(R u57 Z3034 57),(R (R Z6957 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4403 u93 93),(R (R Z7852 u52 52) u116 116),Z440⟩,⟨Z1191,(R Z5199 u107 107),Z1191,Z1191⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5661 u100 100) u102 102) u124 124),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z679,(R Z4641 u124 124),Z679,Z679⟩,⟨Z1361,(R Z5308 u124 124),Z1361,Z1361⟩,⟨(R u57 Z2521 57),(R Z5835 u124 124),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3671,Z7235,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4014 u76 76) u107 107),Z7468,(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R (R Z4854 u76 76) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1659,(R (R Z5443 u100 100) u102 102),Z1659,Z1659⟩,⟨(R Z2850 u63 63),Z6866,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4269 u102 102),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R Z1075 u93 93),(R Z4979 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1911,(R Z5562 u93 93),Z1911,Z1911⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7007 u52 52) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z496,Z4456,Z496,Z496⟩,⟨(R u84 Z1221 84),(R Z5220 u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2209,(R Z5699 u100 100),Z2209,Z2209⟩,⟨Z3522,(R Z7132 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R Z4736 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1388,(R Z5334 u93 93),Z1388,Z1388⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6732,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3756,Z7266,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4068 u93 93),(R (R Z7520 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R (R Z4896 u76 76) u124 124),Z908,Z908⟩,⟨(R u65 Z1704 65),(R Z5475 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2888,Z6895,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),(R Z4307 u124 124),(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨Z1118,(R (R Z5000 u100 100) u124 124),Z1118,Z1118⟩,⟨Z1977,(R Z5595 u100 100),Z1977,Z1977⟩,⟨Z3352,Z7042,Z3352,Z3352⟩⟩,⟨⟨Z551,(R Z4494 u100 100),Z551,Z551⟩,⟨(R u57 Z1251 57),(R (R Z5247 u100 100) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5738 u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3574,(R (R Z7165 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R Z4776 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5358 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),Z6758,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3805,Z7298,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7377,(R u1 Z18 1)⟩,⟨(R u112 Z800 112),(R Z4807 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1579 u63 63),(R Z5395 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2746,Z6800,Z2746,Z2746⟩⟩,⟨⟨Z247,Z4192,Z7599,Z247⟩,⟨(R u84 Z1001 84),(R Z4941 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1779,(R (R Z5509 u93 93) u100 100),Z1779,Z1779⟩,⟨(R u121 Z2956 121),Z6926,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4362 u124 124),(R (R Z7817 u52 52) u116 116),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),Z5044,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5639,Z2030,Z2030⟩,⟨Z3427,Z7070,Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),(R Z4590 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1325,Z5286,Z1325,Z1325⟩,⟨(R u127 Z2443 127),(R (R Z5809 u107 107) u124 124),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3632,Z7209,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3966 u124 124),Z7443,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4835 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1637,(R Z5426 u93 93),Z1637,Z1637⟩,⟨(R u126 Z2816 126),(R Z6841 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4243,Z7667,(R u7 Z304 7)⟩,⟨Z1032,Z4963,Z1032,Z1032⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5534 u93 93) u102 102),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6972 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z454,(R Z4411 u93 93),Z454,Z454⟩,⟨Z1202,Z5204,Z1202,Z1202⟩,⟨(R u57 Z2099 57),(R (R Z5676 u100 100) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3489,Z7107,Z3489,Z3489⟩⟩,⟨⟨Z686,Z4679,Z686,Z686⟩,⟨Z1368,(R Z5315 u100 100),Z1368,Z1368⟩,⟨(R u121 Z2538 121),(R Z5858 u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3716,(R (R Z7246 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u76 76),Z7476,(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R (R Z4868 u76 76) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1672 1),(R Z5449 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2855,(R (R Z6872 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),(R Z4278 u107 107),(R (R Z7716 u52 52) u116 116),(R u71 Z329 71)⟩,⟨Z1082,Z4985,Z1082,Z1082⟩,⟨(R Z1921 u102 102),(R Z5573 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z3318,Z7016,Z3318,Z3318⟩⟩,⟨⟨Z503,(R (R Z4470 u100 100) u102 102),Z503,Z503⟩,⟨(R u84 Z1225 84),(R Z5227 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2214 u44 44),(R (R Z5705 u100 100) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3531,Z7139,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4740 u76 76) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1392,(R Z5340 u100 100),Z1392,Z1392⟩,⟨Z2593,Z6739,Z2593,Z2593⟩,⟨Z3775,Z7273,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z152,(R Z4073 u100 100),(R Z7530 u28 28),Z152⟩,⟨Z917,Z4921,Z917,Z917⟩,⟨Z1715,(R (R Z5479 u107 107) u124 124),Z1715,Z1715⟩,⟨Z2907,Z6901,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z361 71),(R Z4316 u93 93),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 Z361 71)⟩,⟨Z1124,(R Z5008 u102 102),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z5602 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,Z7047,Z3372,Z3372⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4504 u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),(R Z5253 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5743 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3591,Z7175,Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z4781 u76 76),Z758,Z758⟩,⟨(R u126 Z1542 126),(R (R Z5364 u102 102) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2652,Z6763,Z2652,Z2652⟩,⟨Z3820,Z7309,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R (R Z7386 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1597 127),Z5408,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2758,Z6812,Z2758,Z2758⟩⟩,⟨⟨Z269,(R Z4199 u93 93),Z7618,Z269⟩,⟨(R u84 Z1008 84),Z4947,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,(R Z5516 u93 93),Z1791,Z1791⟩,⟨(R u121 Z2963 121),Z6934,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4374 u93 93) u100 100),Z7824,(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z5049 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z5645 u124 124),Z2042,Z2042⟩,⟨Z3441,(R (R Z7080 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u46 Z656 46),(R Z4603 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1336 u122 122),(R Z5290 u124 124),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z5823,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3645,(R Z7217 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u76 76),(R Z7447 u28 28),(R u1 Z38 1)⟩,⟨Z864,(R (R Z4843 u76 76) u100 100),Z864,Z864⟩,⟨Z1644,(R Z5432 u102 102),Z1644,Z1644⟩,⟨Z2828,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z316 7),Z4255,(R (R Z7676 u52 52) u116 116),(R u7 Z316 7)⟩,⟨Z1049,(R (R Z4968 u93 93) u102 102),Z1049,Z1049⟩,⟨Z1873,(R (R Z5539 u93 93) u102 102),Z1873,Z1873⟩,⟨(R u126 Z3208 126),Z6986,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z472,(R Z4428 u102 102),Z472,Z472⟩,⟨(R u84 Z1209 84),(R Z5210 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),(R Z5682 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3500,Z7113,Z3500,Z3500⟩⟩,⟨⟨Z695,Z4699,Z695,Z695⟩,⟨Z1373,Z5321,Z1373,Z1373⟩,⟨(R u121 Z2547 121),(R Z5866 u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3738,(R Z7251 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4042 u76 76) u124 124),Z7495,(R u65 Z70 65)⟩,⟨Z899,(R Z4879 u76 76),Z899,Z899⟩,⟨(R u65 Z1689 65),(R (R Z5455 u102 102) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2860 127),(R (R Z6883 u52 52) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4291,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4989 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,(R (R Z5579 u93 93) u124 124),Z1928,Z1928⟩,⟨Z3326,(R (R Z7025 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R Z4479 u100 100) u107 107),Z519,Z519⟩,⟨Z1232,(R Z5235 u100 100),Z1232,Z1232⟩,⟨(R u46 Z2300 46),(R (R Z5721 u102 102) u107 107),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3547,Z7152,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R Z4746 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1425 84),Z5346,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6745,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3782,(R (R Z7281 u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4080 u102 102),Z7546,(R Z165 u20 20)⟩,⟨(R Z940 u20 20),(R Z4925 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1736 u42 42),Z5485,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6907 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4328 u102 102),Z7776,(R u71 Z365 71)⟩,⟨Z1128,(R Z5023 u107 107),Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R (R Z5606 u102 102) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3382,Z7052,Z3382,Z3382⟩⟩,⟨⟨Z609,(R (R Z4520 u102 102) u107 107),Z609,Z609⟩,⟨(R Z1282 u93 93),(R Z5260 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2401,(R (R Z5748 u102 102) u124 124),Z2401,Z2401⟩,⟨Z3608,Z7179,Z3608,Z3608⟩⟩,⟨⟨Z770,(R (R Z4787 u76 76) u100 100),Z770,Z770⟩,⟨(R Z1547 u93 93),(R Z5369 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2660 u116 116),(R Z6769 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3825,Z7332,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7347,(R u1 Z6 1)⟩,⟨(R Z783 u48 48),(R Z4794 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1558,(R Z5385 u107 107),Z1558,Z1558⟩,⟨Z2665,Z6776,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,Z7572,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),Z4933,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1767,(R Z5497 u124 124),Z1767,Z1767⟩,⟨(R u57 Z2939 57),Z6917,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4348,Z7786,(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z5030,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5622 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3390,Z7059,Z3390,Z3390⟩⟩,⟨⟨Z626,(R Z4539 u102 102),Z626,Z626⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5266 u102 102) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z5793 u107 107),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3614,(R Z7192 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R (R Z7421 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),(R (R Z4822 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5415 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2770 u125 125),Z6824,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z290,(R Z4218 u107 107),(R Z7645 u28 28),Z290⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4954 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5524 u93 93) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3022 57),(R (R Z6944 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4388 u93 93) u107 107),(R (R Z7835 u52 52) u116 116),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z5195,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u48 48),(R (R Z5657 u100 100) u102 102),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3469,Z7090,Z3469,Z3469⟩⟩,⟨⟨(R u46 Z665 46),Z4631,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1341,Z5304,Z1341,Z1341⟩,⟨(R u57 Z2515 57),(R Z5830 u124 124),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3658,Z7227,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4002 u76 76) u100 100),(R (R Z7459 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z882,(R (R (R Z4850 u76 76) u102 102) u107 107),Z882,Z882⟩,⟨(R Z1656 u128 128),Z5439,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2838,(R (R Z6861 u52 52) u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z321 71),(R Z4266 u100 100),(R Z7690 u28 28),(R u71 Z321 71)⟩,⟨Z1072,(R Z4975 u93 93),Z1072,Z1072⟩,⟨Z1897,(R (R Z5556 u93 93) u107 107),Z1897,Z1897⟩,⟨(R u127 Z3257 127),(R Z6996 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z486 106),Z4451,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1217,Z5217,Z1217,Z1217⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5695 u100 100),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3517,(R Z7128 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z704 u110 110),(R Z4724 u124 124),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1379,(R (R Z5329 u93 93) u102 102),Z1379,Z1379⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,⟨Z3750,Z7259,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R (R Z7510 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z4892 u76 76) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1700 65),(R Z5461 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2869 127),Z6890,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4300,(R Z7748 u28 28),(R u7 Z338 7)⟩,⟨Z1112,(R Z4997 u100 100),Z1112,Z1112⟩,⟨(R u46 Z1939 46),(R Z5592 u100 100),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3339,Z7038,Z3339,Z3339⟩⟩,⟨⟨(R Z545 u107 107),(R Z4490 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1245 57),Z5243,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,(R Z5728 u102 102),Z2332,Z2332⟩,⟨Z3568,Z7160,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R Z4769 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5354 u100 100) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2629,(R Z6754 u28 28),Z2629,Z2629⟩,⟨Z3792,Z7295,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u112 Z794 112),(R (R Z4799 u76 76) u93 93),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1574,Z5392,Z1574,Z1574⟩,⟨(R (R Z2741 u54 54) u61 61),Z6787,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4114 u124 124),(R Z7592 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R Z4938 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1773,Z5503,Z1773,Z1773⟩,⟨(R u57 Z2947 57),Z6921,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4354,(R (R Z7806 u52 52) u116 116),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5034 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5629,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3417,(R (R Z7066 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z647,(R (R Z4546 u102 102) u124 124),Z647,Z647⟩,⟨Z1319,(R Z5281 u107 107),Z1319,Z1319⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z5804 u107 107),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3619,Z7203,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3927 u100 100),(R (R Z7432 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4832 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1633,(R (R Z5422 u93 93) u107 107),Z1633,Z1633⟩,⟨(R u126 Z2807 126),Z6833,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z297 u102 102),Z4236,(R (R Z7658 u52 52) u116 116),(R Z297 u102 102)⟩,⟨Z1023,Z4960,Z1023,Z1023⟩,⟨Z1825,(R (R Z5529 u93 93) u100 100),Z1825,Z1825⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6965,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z443,(R Z4404 u93 93),Z443,Z443⟩,⟨Z1196,Z5200,Z1196,Z1196⟩,⟨Z2083,(R (R Z5672 u100 100) u107 107),Z2083,Z2083⟩,⟨Z3473,Z7100,Z3473,Z3473⟩⟩,⟨⟨Z681,(R Z4643 u124 124),Z681,Z681⟩,⟨(R Z1363 u28 28),(R Z5310 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2524 57),Z5854,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3672,(R (R Z7236 u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4018 u76 76),Z7469,(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R (R Z4855 u76 76) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1663 1),(R (R Z5445 u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2851 u63 63),(R (R Z6867 u52 52) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4271 u102 102),Z7699,(R u71 Z326 71)⟩,⟨Z1076,(R Z4980 u102 102),Z1076,Z1076⟩,⟨Z1914,(R Z5563 u93 93),Z1914,Z1914⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7010,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z497,Z4457,Z497,Z497⟩,⟨Z1222,(R (R Z5223 u93 93) u100 100),Z1222,Z1222⟩,⟨(R Z2210 u44 44),(R (R Z5700 u100 100) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3524,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4737 u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1389,(R Z5335 u93 93),Z1389,Z1389⟩,⟨(R (R Z2585 u54 54) u58 58),Z6733,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3757,Z7267,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4069,(R Z7524 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z4898 u76 76),Z909,Z909⟩,⟨Z1706,(R Z5476 u107 107),Z1706,Z1706⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6896,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4308 u124 124),(R Z7756 u28 28),(R u7 Z342 7)⟩,⟨Z1119,(R (R Z5003 u102 102) u107 107),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R (R Z5596 u100 100) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3353,(R Z7043 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z557,(R Z4498 u100 100),Z557,Z557⟩,⟨(R u57 Z1253 57),(R (R Z5249 u100 100) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5739 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3575,Z7166,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R Z4778 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1473 u61 61),(R Z5359 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2635 u52 52),Z6759,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3806,Z7301,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R (R Z7381 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u112 Z804 112),(R Z4808 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u127 Z1586 127),Z5403,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2748,(R (R Z6804 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨Z262,Z4193,(R (R Z7603 u52 52) u116 116),Z262⟩,⟨(R u84 Z1002 84),(R Z4943 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1782,(R (R Z5510 u93 93) u102 102),Z1782,Z1782⟩,⟨(R u121 Z2957 121),Z6927,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4364 u124 124),Z7818,(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R Z5045 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,Z5640,Z2031,Z2031⟩,⟨Z3428,(R Z7072 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z652,(R Z4592 u107 107),Z652,Z652⟩,⟨Z1326,Z5287,Z1326,Z1326⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z5811 u107 107),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3633,Z7210,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R Z3974 u76 76),(R Z7444 u28 28),Z35⟩,⟨(R u65 Z854 65),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1638,(R Z5427 u93 93),Z1638,Z1638⟩,⟨(R Z2821 u102 102),(R Z6842 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4246 u124 124),(R (R Z7671 u52 52) u116 116),(R u7 Z305 7)⟩,⟨Z1044,(R Z4964 u124 124),Z1044,Z1044⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5536 u93 93) u102 102),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6974,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R (R Z4416 u93 93) u124 124),Z461,Z461⟩,⟨(R Z1203 u20 20),Z5205,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5677 u100 100) u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3491,(R Z7108 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z689,Z4683,Z689,Z689⟩,⟨Z1369,(R Z5316 u102 102),Z1369,Z1369⟩,⟨(R u121 Z2541 121),(R Z5860 u124 124),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3718,(R Z7248 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4030 u76 76),(R (R Z7477 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),(R (R Z4870 u76 76) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1674 1),(R Z5450 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2856 127),Z6873,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4279 u107 107),(R (R Z7721 u52 52) u116 116),(R u71 Z330 71)⟩,⟨Z1088,Z4986,Z1088,Z1088⟩,⟨(R Z1922 u102 102),(R Z5574 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3319,(R (R Z7020 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z509,(R (R Z4472 u100 100) u102 102),Z509,Z509⟩,⟨(R u84 Z1226 84),(R Z5231 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,(R (R Z5717 u102 102) u107 107),Z2295,Z2295⟩,⟨Z3534,Z7140,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4742 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1393,(R Z5341 u102 102),Z1393,Z1393⟩,⟨Z2596,Z6741,Z2596,Z2596⟩,⟨Z3776,(R (R Z7276 u52 52) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z159,(R Z4074 u100 100),Z7533,Z159⟩,⟨Z928,Z4922,Z928,Z928⟩,⟨Z1724,Z5482,Z1724,Z1724⟩,⟨Z2908,Z6903,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z362 71),(R Z4322 u100 100),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u71 Z362 71)⟩,⟨Z1125,(R Z5009 u102 102),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z5603 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,Z7048,Z3373,Z3373⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4506 u100 100) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1271 121),(R Z5254 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5744 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3593,Z7176,Z3593,Z3593⟩⟩,⟨⟨Z759,(R Z4784 u76 76),Z759,Z759⟩,⟨(R u126 Z1544 126),(R Z5365 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2657,Z6764,Z2657,Z2657⟩,⟨Z3821,Z7314,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7387,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4815 u76 76) u93 93) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1598 127),Z5409,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2761,Z6813,Z2761,Z2761⟩⟩,⟨⟨Z270,(R Z4200 u93 93),Z7620,Z270⟩,⟨(R u84 Z1010 84),Z4948,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1803,(R Z5518 u93 93),Z1803,Z1803⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6936 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4376 u93 93) u100 100),(R (R Z7825 u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5051,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2043,(R Z5648 u124 124),Z2043,Z2043⟩,⟨Z3443,Z7081,Z3443,Z3443⟩⟩,⟨⟨Z657,(R Z4604 u107 107),Z657,Z657⟩,⟨(R Z1337 u122 122),Z5298,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z5824,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,⟨Z3647,Z7220,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3988 u76 76),(R Z7448 u28 28),(R u1 Z39 1)⟩,⟨Z869,(R (R Z4844 u76 76) u100 100),Z869,Z869⟩,⟨Z1646,(R Z5434 u107 107),Z1646,Z1646⟩,⟨Z2829,Z6850,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z317 7),Z4256,Z7677,(R u7 Z317 7)⟩,⟨Z1050,(R (R Z4970 u93 93) u107 107),Z1050,Z1050⟩,⟨Z1874,(R (R (R Z5540 u93 93) u102 102) u124 124),Z1874,Z1874⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R Z6990 u52 52) u116 116),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4436 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1210,(R Z5211 u102 102),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z5683 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3501,(R Z7118 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z700 u110 110),(R Z4703 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1374,Z5322,Z1374,Z1374⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,(R Z7252 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4044 u76 76) u124 124),Z7496,(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R Z4881 u76 76) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1692 65),(R Z5456 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2862 127),Z6884,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z334,Z4292,(R Z7741 u28 28),Z334⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4991 u100 100) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z1929 46),(R (R Z5584 u93 93) u124 124),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3327,Z7026,Z3327,Z3327⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4480 u100 100) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1235,(R Z5236 u102 102),Z1235,Z1235⟩,⟨(R u46 Z2302 46),(R (R Z5722 u102 102) u107 107),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3550,Z7153,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R Z4747 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1431 84),Z5347,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z6746 u52 52) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3783,Z7282,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4088 u107 107),(R (R Z7550 u52 52) u116 116),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),(R Z4926 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u106 Z1746 106),(R Z5486 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6909,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4334 u107 107),(R (R Z7780 u52 52) u116 116),(R u71 Z366 71)⟩,⟨Z1129,(R Z5024 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5617 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3384,Z7054,Z3384,Z3384⟩⟩,⟨⟨Z611,(R Z4524 u102 102),Z611,Z611⟩,⟨Z1288,(R Z5262 u102 102),Z1288,Z1288⟩,⟨Z2412,(R (R Z5750 u102 102) u124 124),Z2412,Z2412⟩,⟨Z3609,Z7182,Z3609,Z3609⟩⟩,⟨⟨Z775,(R (R Z4788 u76 76) u102 102),Z775,Z775⟩,⟨Z1553,(R Z5370 u102 102),Z1553,Z1553⟩,⟨(R Z2661 u116 116),Z6770,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3826,(R Z7333 u28 28),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3832,(R (R Z7351 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R Z784 u48 48),(R Z4795 u76 76),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1559,(R Z5386 u107 107),Z1559,Z1559⟩,⟨Z2719,(R (R Z6777 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4104,Z7582,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),Z4934,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1768,Z5499,Z1768,Z1768⟩,⟨(R u57 Z2941 57),Z6918,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,Z4349,(R (R Z7789 u52 52) u116 116),Z386⟩,⟨(R u7 Z1141 7),Z5031,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3412,Z7061,Z3412,Z3412⟩⟩,⟨⟨Z629,(R Z4540 u102 102),Z629,Z629⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5277 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2429 112),(R (R Z5794 u107 107) u124 124),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3615,Z7193,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7423,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R Z4826 u76 76) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5418 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2771 u125 125),Z6826,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z294,(R Z4220 u107 107),(R Z7646 u28 28),Z294⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4955 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1817 u107 107),(R (R Z5526 u93 93) u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3032 57),Z6950,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4391 u93 93),(R (R Z7840 u52 52) u116 116),(R u65 Z431 65)⟩,⟨Z1182,(R Z5196 u100 100),Z1182,Z1182⟩,⟨(R u112 Z2064 112),(R (R Z5659 u100 100) u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3470,Z7094,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z667 46),Z4632,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1355,(R Z5305 u124 124),Z1355,Z1355⟩,⟨(R u57 Z2516 57),Z5832,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3661,(R Z7228 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4004 u76 76) u100 100),Z7462,(R u1 Z44 1)⟩,⟨Z883,(R (R Z4851 u76 76) u102 102),Z883,Z883⟩,⟨(R Z1657 u128 128),Z5440,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2848,Z6862,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),(R Z4267 u100 100),(R Z7691 u28 28),(R u71 Z322 71)⟩,⟨(R Z1073 u93 93),(R Z4976 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1908,(R Z5560 u93 93),Z1908,Z1908⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z4453,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1219 84),Z5218,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5696 u100 100) u124 124),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3519,(R Z7130 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z705,(R Z4734 u76 76),Z705,Z705⟩,⟨Z1384,(R (R Z5331 u93 93) u107 107),Z1384,Z1384⟩,⟨Z2570,(R (R Z6729 u52 52) u116 116),Z2570,Z2570⟩,⟨Z3752,Z7262,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4062,Z7513,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R Z4894 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1701 65),(R (R Z5462 u102 102) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2874,(R Z6891 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z339 7),Z4303,(R Z7749 u28 28),(R u7 Z339 7)⟩,⟨Z1114,(R Z4998 u100 100),Z1114,Z1114⟩,⟨(R u46 Z1942 46),(R Z5593 u100 100),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3341,Z7040,Z3341,Z3341⟩⟩,⟨⟨Z547,(R Z4491 u100 100),Z547,Z547⟩,⟨(R u57 Z1248 57),Z5244,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z5729 u102 102),Z2334,Z2334⟩,⟨Z3570,(R (R Z7161 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4772 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5355 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2632,Z6755,Z2632,Z2632⟩,⟨Z3801,Z7296,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,Z7364,(R u1 Z16 1)⟩,⟨Z798,(R (R Z4801 u76 76) u100 100),Z798,Z798⟩,⟨(R Z1577 u63 63),Z5393,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6791 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4116 u124 124),(R Z7594 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),Z4939,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1776,(R Z5504 u124 124),Z1776,Z1776⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6922 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),Z4356,(R (R Z7810 u52 52) u116 116),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),Z5042,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5630 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3422,Z7067,Z3422,Z3422⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4547 u102 102) u124 124),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1320,(R Z5282 u107 107),Z1320,Z1320⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z5807 u107 107),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3620,Z7204,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3930 u102 102),Z7438,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4833 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,(R Z5423 u93 93),Z1634,Z1634⟩,⟨(R u126 Z2809 126),(R (R Z6837 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z298 u102 102),Z4239,Z7661,(R Z298 u102 102)⟩,⟨Z1024,Z4961,Z1024,Z1024⟩,⟨Z1831,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1831,Z1831⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z6969 u52 52) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z446,(R Z4407 u93 93),Z446,Z446⟩,⟨Z1197,Z5202,Z1197,Z1197⟩,⟨(R u57 Z2095 57),(R (R Z5674 u100 100) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3475,Z7101,Z3475,Z3475⟩⟩,⟨⟨Z683,(R Z4644 u124 124),Z683,Z683⟩,⟨(R Z1364 u28 28),(R Z5313 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2530,(R Z5855 u124 124),Z2530,Z2530⟩,⟨Z3689,(R Z7238 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4020 u76 76),(R (R Z7472 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),(R (R Z4856 u76 76) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5446 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2852,Z6869,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z327 71),(R Z4272 u102 102),(R (R Z7703 u52 52) u116 116),(R u71 Z327 71)⟩,⟨Z1077,(R Z4982 u107 107),Z1077,Z1077⟩,⟨(R Z1919 u102 102),(R (R Z5564 u93 93) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7014 u52 52) u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z499,Z4459,Z499,Z499⟩,⟨Z1223,(R (R Z5224 u93 93) u102 102),Z1223,Z1223⟩,⟨(R Z2212 u44 44),(R Z5702 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3528,(R Z7136 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R Z4738 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1390,(R Z5336 u93 93),Z1390,Z1390⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6737,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3763,(R (R Z7270 u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R Z7525 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R (R Z4899 u76 76) u124 124),Z910,Z910⟩,⟨Z1712,(R Z5477 u107 107),Z1712,Z1712⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6899 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4313 u93 93),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 Z343 7)⟩,⟨Z1121,(R Z5006 u102 102),Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R (R Z5599 u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3355,Z7044,Z3355,Z3355⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4499 u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u57 Z1254 57),(R Z5250 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5740 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3579,(R (R Z7170 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R Z4779 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1539 126),(R Z5360 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2637 u52 52),Z6761,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3809,(R (R Z7305 u52 52) u116 116),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7383,(R u65 Z20 65)⟩,⟨(R Z805 u76 76),(R Z4809 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u127 Z1588 127),Z5404,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2755,(R Z6808 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z267,Z4195,(R (R Z7610 u52 52) u116 116),Z267⟩,⟨(R u84 Z1004 84),Z4944,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,(R (R Z5512 u93 93) u107 107),Z1787,Z1787⟩,⟨(R u121 Z2961 121),(R (R Z6930 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4371 u93 93),Z7820,(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z5047,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2033,(R Z5641 u124 124),Z2033,Z2033⟩,⟨Z3433,Z7073,Z3433,Z3433⟩⟩,⟨⟨Z653,(R Z4598 u107 107),Z653,Z653⟩,⟨Z1328,Z5288,Z1328,Z1328⟩,⟨(R u112 (R u108 Z2487 108) 112),(R (R Z5812 u107 107) u124 124),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3642,(R (R Z7213 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u76 76),(R Z7445 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,(R Z5428 u93 93),Z1640,Z1640⟩,⟨Z2825,(R Z6843 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4248 u124 124),Z7673,(R u7 Z306 7)⟩,⟨Z1046,(R Z4966 u93 93),Z1046,Z1046⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5537 u93 93) u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6976,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4422 u100 100),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1205 u20 20),(R Z5208 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3495,Z7109,Z3495,Z3495⟩⟩,⟨⟨Z690,(R Z4688 u124 124),Z690,Z690⟩,⟨Z1370,(R Z5318 u107 107),Z1370,Z1370⟩,⟨(R u121 Z2542 121),Z5863,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3719,(R Z7249 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4036 u76 76),Z7478,(R u65 Z68 65)⟩,⟨Z895,(R (R Z4872 u76 76) u107 107),Z895,Z895⟩,⟨(R u1 Z1675 1),(R Z5451 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2858,(R (R Z6876 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),(R Z4280 u107 107),(R Z7734 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4987,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R (R Z5575 u93 93) u124 124),Z1925,Z1925⟩,⟨Z3321,Z7022,Z3321,Z3321⟩⟩,⟨⟨Z514,(R (R Z4477 u100 100) u107 107),Z514,Z514⟩,⟨(R u84 Z1227 84),(R Z5232 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2296 46),(R (R Z5719 u102 102) u107 107),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3545,(R (R Z7143 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z4743 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1421,(R Z5343 u107 107),Z1421,Z1421⟩,⟨Z2605,Z6742,Z2605,Z2605⟩,⟨Z3778,Z7278,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4075 u100 100),(R (R Z7537 u52 52) u116 116),(R Z162 u20 20)⟩,⟨Z932,(R Z4923 u93 93),Z932,Z932⟩,⟨Z1728,Z5483,Z1728,Z1728⟩,⟨Z2914,Z6905,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),(R Z4324 u100 100),Z7770,(R u71 Z363 71)⟩,⟨Z1126,(R (R Z5010 u102 102) u124 124),Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R Z5604 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3378,Z7050,Z3378,Z3378⟩⟩,⟨⟨Z599,(R (R Z4508 u100 100) u124 124),Z599,Z599⟩,⟨(R u121 Z1276 121),(R (R Z5256 u100 100) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5745 u102 102) u124 124),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3594,Z7177,Z3594,Z3594⟩⟩,⟨⟨Z764,(R (R Z4785 u76 76) u93 93),Z764,Z764⟩,⟨(R u126 Z1545 126),(R Z5367 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2658,Z6766,Z2658,Z2658⟩,⟨Z3823,Z7320,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,Z7405,(R u65 Z24 65)⟩,⟨(R u1 Z819 1),(R (R Z4818 u76 76) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1600 u93 93),(R Z5410 u124 124),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2766 u125 125),(R (R Z6816 u52 52) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z271,Z4204,(R (R Z7621 u52 52) u116 116),Z271⟩,⟨(R u84 Z1013 84),Z4949,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5519 u93 93) u124 124),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3018,Z6937,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4377 u93 93) u102 102),(R (R Z7830 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5052 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2049,(R Z5650 u124 124),Z2049,Z2049⟩,⟨Z3445,Z7083,Z3445,Z3445⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4614 u107 107) u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1338 u122 122),Z5299,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2507,Z5825,Z2507,Z2507⟩,⟨Z3649,Z7221,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3990 u76 76),(R Z7450 u28 28),(R u1 Z40 1)⟩,⟨Z871,(R (R Z4845 u76 76) u100 100),Z871,Z871⟩,⟨Z1649,Z5435,Z1649,Z1649⟩,⟨Z2831,(R (R Z6854 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z318 71),(R Z4259 u93 93),(R (R Z7685 u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1053,(R Z4971 u93 93),Z1053,Z1053⟩,⟨Z1879,(R (R Z5551 u93 93) u107 107),Z1879,Z1879⟩,⟨(R u127 Z3254 127),(R Z6993 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z476 106),Z4437,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1212,(R Z5213 u107 107),Z1212,Z1212⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5685 u100 100) u124 124),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3503,Z7119,Z3503,Z3503⟩⟩,⟨⟨(R Z701 u110 110),(R Z4704 u124 124),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1375,Z5323,Z1375,Z1375⟩,⟨(R u121 Z2550 121),Z6715,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3742,(R Z7254 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z88,Z4055,Z7503,Z88⟩,⟨(R u84 Z902 84),(R Z4889 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1694 65),(R Z5458 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2865 127),Z6885,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4295,(R Z7742 u28 28),(R u7 Z335 7)⟩,⟨Z1103,(R (R Z4993 u100 100) u107 107),Z1103,Z1103⟩,⟨Z1931,(R (R Z5587 u100 100) u102 102),Z1931,Z1931⟩,⟨Z3333,(R (R Z7029 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4482 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1239 57),(R Z5238 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2304 46),(R (R (R Z5723 u102 102) u107 107) u124 124),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3563,(R (R Z7156 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R Z4748 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5348,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2611 u122 122),Z6748,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3784,(R (R Z7285 u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4092,Z7552,(R (R Z189 u76 76) u100 100)⟩,⟨Z943,(R Z4928 u107 107),Z943,Z943⟩,⟨(R u106 Z1758 106),Z5494,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2928 u128 128),Z6911,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4335 u107 107),Z7782,(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z5025 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z5619 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩,⟨⟨Z620,(R Z4532 u102 102),Z620,Z620⟩,⟨Z1296,(R Z5263 u102 102),Z1296,Z1296⟩,⟨(R Z2423 u48 48),(R Z5790 u107 107),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3610,Z7185,Z3610,Z3610⟩⟩,⟨⟨Z779,(R (R Z4790 u76 76) u107 107),Z779,Z779⟩,⟨Z1554,(R (R Z5371 u102 102) u124 124),Z1554,Z1554⟩,⟨(R Z2662 u116 116),Z6772,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3827,Z7334,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33839 ok33839)
