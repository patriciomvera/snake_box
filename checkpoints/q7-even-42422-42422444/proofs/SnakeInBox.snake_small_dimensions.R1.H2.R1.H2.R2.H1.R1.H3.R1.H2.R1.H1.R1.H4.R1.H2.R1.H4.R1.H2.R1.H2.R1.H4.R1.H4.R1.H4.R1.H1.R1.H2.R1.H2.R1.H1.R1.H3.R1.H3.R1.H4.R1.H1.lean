import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s41738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 1279039888305635340) (lf 126454307012636) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1482909) (lf 7231889363602151653384) (lf 1482909) (lf 1482909)) (node (lf 139653010899158) (lf 7010555471708161441828) (lf 139653010899158) (lf 139653010899158))) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229502117) (lf 139649520484396) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 7010501415318493364236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023721) (lf 8781587036667273412678) (lf 15504023721) (lf 15504023721))) (node (node (lf 11879456909) (lf 128652189450312) (lf 11879456909) (lf 11879456909)) (node (lf 8633859947400709554314) (lf 8855464078357723643962) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 7969759133148945661972) (lf 5302214727) (lf 5302214727)) (lf 16175194321)) (node (node (lf 118209782161559) (lf 7822257240352062128152) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 7010483408616565243930) (lf 1761367) (lf 1761367)) (lf 3260687))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 4228112407) (lf 918826688061177896) (lf 4228112407) (lf 4228112407)) (node (lf 139650796044470) (lf 7674737322161552801800) (lf 139650796044470) (lf 139650796044470)) (node (lf 6913040483) (lf 7674701309857208188966) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 954846693215076376) (lf 1155085) (lf 1155085)) (node (lf 100616656707747) (lf 8412670159695316156468) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933703852101) (lf 8781442889593360089100) (lf 48933703852101) (lf 48933703852101)) (lf 130857656139978)) (node (node (lf 14161191059) (lf 1080989264223535204) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 15301640264) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192781) (lf 8781541973183208931348) (lf 62128917192781) (lf 62128917192781)) (lf 1859763)) (node (node (lf 5972893719) (lf 9371927857734559154200) (lf 5972893719) (lf 5972893719)) (node (lf 3557072917) (lf 5903588682303826657288) (lf 3557072917) (lf 3557072917)) (node (lf 14430134423) (lf 7969786158045244817434) (lf 14430134423) (lf 14430134423)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837687255184) (lf 98967589650476) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235326147) (lf 7969660049559096819724) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 8781623050071129653290) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980775231620) (lf 774711504212951080) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 22542605918217) (lf 128654940913716) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 7305586274501646270484) (lf 129207314784459) (lf 129207314784459)) (lf 62129856929895)) (node (node (lf 83417800140907063963435012) (lf 6641530511643681980440) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 131955086458956) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 6125057705276382412822) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1144050110474928310)) (node (node (lf 88520954912905) (lf 8855211860285916020764) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322647) (lf 6051207670890045292552) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 7010510433512864399392) (lf 48933972287513) (lf 48933972287513)) (lf 3326247))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 8855392013067104190508) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 7231817308207136849932) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 7674728344649111994430) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695879) (lf 954862086377865268) (lf 1695879) (lf 1695879)) (node (lf 11342749833) (lf 8412724203990356328502) (lf 11342749833) (lf 11342749833)) (node (lf 44535388872717) (lf 6125039689778361270292) (lf 44535388872717) (lf 44535388872717)) (lf 140203773485287)) (node (node (lf 7822230220957885309074) (lf 8412490000317058220056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7583703081) (lf 126458199326806) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 8781505945485701529622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293443)) (node (node (lf 85232590831888008332066826) (lf 112160655638556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 7305631303900850290696) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558295504352788506) (lf 8781532972581023940640) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3457353) (lf 155659) (lf 155659)) (node (lf 10805813403) (lf 774711499716657192) (lf 10805813403) (lf 10805813403)) (node (lf 4228341815) (lf 7674638242969750470664) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 7969849213937586257956) (lf 1843297) (lf 1843297))) (node (node (lf 684626317392527492) (lf 3506559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412490009117514285188) (lf 7822257255745224917044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 7969741114352389636108) (lf 127008023109831) (lf 127008023109831)) (lf 131956832239784)) (node (node (lf 14026940553) (lf 1026932874555457612) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 7305703368091958116372) (lf 14027448519) (lf 14027448519)) (lf 132507124760752)) (node (node (lf 7896026202252887867526) (lf 10201137176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550840499) (lf 128658162139236) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 7674566195271317061658) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 2214830105) (lf 11274879016) (lf 2214830105) (lf 2214830105)) (node (lf 516145) (lf 5534689831825006821388) (lf 516145) (lf 516145)) (node (lf 15772459235) (lf 7969885243834116915238) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017446539126980612) (lf 10201653272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875314855) (lf 117659824472116) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101460473106039095364) (lf 7969849200743446724620) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1071985919098699946)) (node (node (lf 12013756563) (lf 15435874315) (lf 12013756563) (lf 12013756563)) (node (lf 97318390243469) (lf 16107044936) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 8781623037976501747732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523800679)) (node (node (lf 48929945329673) (lf 8634103130781108699160) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148056213) (lf 7969624018563054534664) (lf 12148056213) (lf 12148056213)) (node (lf 16577650839) (lf 7453376403172240179226) (lf 16577650839) (lf 16577650839)) (lf 3178785))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 8412553061706957799468) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 6493929530858903093260) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 8781505959779352690736) (lf 15369543845) (lf 15369543845))) (node (node (lf 253963) (lf 11275395112) (lf 253963) (lf 253963)) (node (lf 3288670245) (lf 8412553067204515938358) (lf 3288670245) (lf 3288670245)) (node (lf 129207314768067) (lf 5903651739295679725588) (lf 129207314768067) (lf 129207314768067)) (lf 69826438324303)) (node (node (lf 117108525670547) (lf 8633778871607937433624) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 6494019608349008805910) (lf 5839167571) (lf 5839167571)) (lf 210015244697662)) (node (node (lf 720660063086346376) (lf 8412526031313100505116) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161174) (lf 7231799291609604079624) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509721) (lf 8781415878990712094752) (lf 123709622509721) (lf 123709622509721)) (lf 3260715))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 8855419034664868462636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276964839618) (lf 7969687071156861091852) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781959) (lf 7969885257028256448574) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957193) (lf 12080734260) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 125356540198966) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 7231844334202947633172) (lf 114912724082829) (lf 114912724082829)) (lf 140203773485231)) (node (node (lf 1237015) (lf 6862999526919656341528) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 123159932829786) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531272257522515988) (lf 7969876227838769135638) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3383707)) (node (node (lf 120409073868947) (lf 116558702215196) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 6272631650169745866760) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410617757850) (lf 7969903254934091546656) (lf 120410617757850) (lf 120410617757850)) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 10805813389) (lf 98967321215016) (lf 10805813389) (lf 10805813389)) (node (lf 8523341879) (lf 7305766411889671651336) (lf 8523341879) (lf 8523341879)) (node (lf 193520556703776) (lf 7969930278730879074340) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 106507) (lf 702645114081869848) (lf 106507) (lf 106507)) (node (lf 56627600613411) (lf 9371783757939645825076) (lf 56627600613411) (lf 56627600613411)) (node (lf 1035945575865442438) (lf 7674611223571009454092) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16107995304)) (node (node (lf 7674638256168252833928) (lf 14228217940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 24741897609229) (lf 1080976068271767624) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 7231979442191768993812) (lf 1695947) (lf 1695947)) (lf 811091)) (node (node (lf 18143619768341) (lf 8265096191712208519192) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388643) (lf 128658296356966) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 7010510430214329516058) (lf 119311441748119) (lf 119311441748119)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 2214797329) (lf 117659019165736) (lf 2214797329) (lf 2214797329)) (node (lf 175926021586976) (lf 6124985642184786214924) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504007363) (lf 7674638261661448142890) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 810733703893778460) (lf 112710479126669) (lf 112710479126669)) (node (lf 6715398561535624495238) (lf 123157382692916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 7969885229540465754124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 876589)) (node (node (lf 15944596496403) (lf 15704612970) (lf 15944596496403) (lf 15944596496403)) (node (lf 1433647) (lf 119860458373196) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 7674539171474529533974) (lf 132505178595533) (lf 132505178595533)) (lf 7986798647)) (node (node (lf 5972959257) (lf 8855491081263790243864) (lf 5972959257) (lf 5972959257)) (node (lf 4228309015) (lf 6124985639985762959368) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348821) (lf 7969930273233320935450) (lf 53332287348821) (lf 53332287348821)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 918828887084433452) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 7674521151578461880332) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 8781532981377116962864) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 963864887586111532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318121824421) (lf 12214403126) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058123378647646346) (lf 6493947549655459119124) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 110621361574202983892762670)) (node (node (lf 117108525703317) (lf 7822176175558769311768) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 7305703369191469744150) (lf 14698586323) (lf 14698586323)) (lf 17114783935)) (node (node (lf 972865490711134344) (lf 6863008536317934354460) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 450613) (lf 5903651732698609958920) (lf 450613) (lf 450613)) (node (lf 1008925627905638552) (lf 8781442900588476366880) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211569))) (node (node (node (lf 22541666164741) (lf 3506547) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905424130211) (lf 123156845821996) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670172895966150788) (lf 6493974566855176880140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 7674737355146901635140) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 12214919222) (lf 2214731785) (lf 2214731785)) (node (lf 96218878664867) (lf 131953610063926) (lf 96218878664867) (lf 96218878664867)) (node (lf 936861435992506508) (lf 7969714097152671875092) (lf 936861435992506508) (lf 936861435992506508)) (lf 8855513644349823500462)) (node (node (lf 47830836371475) (lf 8412526029114077249560) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030800529) (lf 131956025983066) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307530389) (lf 7674755344256643710998) (lf 119311307530389) (lf 119311307530389)) (lf 3293449)) (node (node (lf 8043618171440365453450) (lf 8412724189696705167388) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550758555) (lf 7453223270889304653832) (lf 12550758555) (lf 12550758555)) (node (lf 15101255887) (lf 6272640672762163413028) (lf 15101255887) (lf 15101255887)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1138821) (lf 1138821)) (node (lf 2214846487) (lf 9371765736944066543656) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866551) (lf 7453367386077380771848) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101206689) (lf 7453277330577507614758) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155211) (lf 810731505138958360) (lf 1155211) (lf 1155211)) (node (lf 88859811120682653817520134) (lf 8412634130898297126964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 7231916387398939181068) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962059)) (node (node (lf 1812127763) (lf 14630871130) (lf 1812127763) (lf 1812127763)) (node (lf 3020201997) (lf 1035945568885194824) (lf 3020201997) (lf 3020201997)) (node (lf 1958095) (lf 7305793440084505690132) (lf 1958095) (lf 1958095)) (lf 2023651)) (node (node (lf 2214797335) (lf 9371900836136794882072) (lf 2214797335) (lf 2214797335)) (node (lf 6863008549520194945170) (lf 139653681234026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415303) (lf 7305676349792728727578) (lf 135804250415303) (lf 135804250415303)) (lf 3244315))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938201) (lf 126455112319016) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033746499) (lf 7231790286609372577804) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 8781505956480817807402) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 954848892238331932) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 125356405981236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 5903633724897170210836) (lf 113813212455107) (lf 113813212455107)) (lf 827469)) (node (node (lf 46731190542357) (lf 17046757502) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 125358016593996) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 7231844335302459260950) (lf 132505178579089) (lf 132505178579089)) (lf 17114783927)) (node (node (lf 119307280507029) (lf 8264898035527627112476) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841239) (lf 7453151213295266594824) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 7969732118148251156512) (lf 53332287348761) (lf 53332287348761)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 8633995055385167888428) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 6125012663782550487052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400238163494748198) (lf 7969930285327948841008) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695889) (lf 11543830572) (lf 1695889) (lf 1695889)) (node (lf 11879653543) (lf 8412670160794827784246) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 7453178241490100633620) (lf 44535388921869) (lf 44535388921869)) (lf 132507192090799)) (node (node (lf 117108525670533) (lf 9371702677753190219800) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 7231979443291280621590) (lf 14430134467) (lf 14430134467)) (lf 3187075)) (node (node (lf 32437539397651) (lf 7822257242551085383708) (lf 32437539397651) (lf 32437539397651)) (node (lf 434217) (lf 6125039683181291503624) (lf 434217) (lf 434217)) (node (lf 1794139) (lf 7969849211738563002400) (lf 1794139) (lf 1794139)) (lf 3424565))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692598437) (lf 126455380754476) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687883331) (lf 7453205258689818394636) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 8781587035567761784900) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 7969741118750436147220) (lf 1695823) (lf 1695823)) (lf 1974385)) (node (node (lf 84023517546408279848181766) (lf 6863008534118911098904) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080961229026328720) (lf 125359358771296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708308) (lf 6051252716781923729434) (lf 118761551708308) (lf 118761551708308)) (lf 3244301)) (node (node (lf 18143888236557) (lf 8634103132980131954716) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532085) (lf 7010510420318724866056) (lf 1532085) (lf 1532085)) (node (lf 17114554583) (lf 7969741127546529169444) (lf 17114554583) (lf 17114554583)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 1279038238836817932) (lf 128653330300956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1417373) (lf 7231916385199915925512) (lf 1417373) (lf 1417373)) (node (lf 139653010899150) (lf 7305703376888051138596) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 92919001325701) (lf 3408255) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905692565637) (lf 8264961099116549947444) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 7305649320498383061004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175128745) (lf 8781623065464292442182) (lf 16175128745) (lf 16175128745))) (node (node (lf 14026940557) (lf 131948912115719) (lf 14026940557) (lf 14026940557)) (node (lf 8633913991695816810634) (lf 125356808634426) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 8781415872393642328084) (lf 7449731147) (lf 7449731147)) (lf 16175194289)) (node (node (lf 118209782145171) (lf 8633913979596758794264) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 7231844337501482516506) (lf 48934106488855) (lf 48934106488855)) (lf 3293455))) (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 963862685005971496) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 7969885227341442498568) (lf 139650796044462) (lf 139650796044462)) (node (lf 7181475939) (lf 8781505954281794551846) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 981868290979348504) (lf 42334217805837) (lf 42334217805837)) (node (lf 127004935774371) (lf 8486457135990288580660) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535120437257) (lf 7231979437793722482700) (lf 44535120437257) (lf 44535120437257)) (lf 130857656139946)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (node (lf 95119232770189) (lf 1144039658134208584) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 7674755343157132083220) (lf 62128917192777) (lf 62128917192777)) (lf 1728691)) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 6051162634893771505672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 7231979445490303877146) (lf 118211661586583) (lf 118211661586583)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 123156108116120) (lf 6863008545114027376684) (lf 123156108116120) (lf 123156108116120)) (node (lf 13624729795) (lf 8781316788803793485836) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 7231979457584931782704) (lf 15369789637) (lf 15369789637))) (node (node (lf 253969) (lf 92368305455144) (lf 253969) (lf 253969)) (node (lf 3288670247) (lf 131953475846196) (lf 3288670247) (lf 3288670247)) (node (lf 120410416439491) (lf 7453160227091591118868) (lf 120410416439491) (lf 120410416439491)) (lf 69826572574827)) (node (node (lf 86321931657363) (lf 6862891440528599253016) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 139651667968076) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670224) (lf 6493992586751244533782) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2089087)) (node (node (lf 119307817394325) (lf 94568469331996) (lf 119307817394325) (lf 119307817394325)) (node (lf 135801968320663) (lf 6124994647185017716744) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 7969741125347505913888) (lf 53332287234073) (lf 53332287234073)) (lf 3162411))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 116559775957036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 7305604284502109274124) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 7969876249829001691198) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695919) (lf 981883684142137396) (lf 1695919) (lf 1695919)) (node (lf 11879653513) (lf 8634085132875273601078) (lf 11879653513) (lf 11879653513)) (node (lf 5436448781) (lf 6272613642368306118676) (lf 5436448781) (lf 5436448781)) (lf 131407411994831)) (node (node (lf 7822230218758660702340) (lf 8855211858086892765208) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494582086001678942224) (lf 128657222615126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1744981) (lf 7305793441184017317910) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 8043735265026314502172) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 7674566185375712411656) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569931) (lf 7674737335355692335136) (lf 14698569931) (lf 14698569931)) (lf 3440955)))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 86322065875085) (lf 7822194198753371848744) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 7969786148149640167432) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 8781505953182282924068) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 756683911430455428) (lf 3539327) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526037914533249156) (lf 8264979113515059462196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963883583311200390) (lf 6494019602851450667020) (lf 963883583311200390) (lf 963883583311200390)) (lf 131956832239784)) (node (node (lf 11879587985) (lf 1053954472319729740) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 131953878499386) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712335) (lf 7674638249566820237332) (lf 1712335) (lf 1712335)) (lf 974947)) (node (node (lf 963870386017198214) (lf 7822338305145354944536) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12148170915) (lf 131956697071716) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713690646) (lf 7969714100451206758426) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3211543))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 53328528777241) (lf 112161460944936) (lf 53328528777241) (lf 53328528777241)) (node (lf 516129) (lf 5682263784414951669772) (lf 516129) (lf 516129)) (node (lf 15369789635) (lf 7010555475006696325162) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017453136398098442) (lf 10201686040) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 100617059360931) (lf 119858847760436) (lf 100617059360931) (lf 100617059360931)) (node (lf 12101460473106039095304) (lf 8781505939988143390732) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 925803)) (node (node (lf 14161240211) (lf 15436177510) (lf 14161240211) (lf 14161240211)) (node (lf 11879686285) (lf 17046683720) (lf 11879686285) (lf 11879686285)) (node (lf 101553901350691461298487312) (lf 5903651740395191353366) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523800663)) (node (node (lf 5972893717) (lf 8855464059666025971736) (lf 5972893717) (lf 5972893717)) (node (lf 99517749035156) (lf 5534689829625983565832) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804116066455) (lf 7674737332057157451802) (lf 135804116066455) (lf 135804116066455)) (lf 3211553))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 8855274919476792344620) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 7231799293808627335180) (lf 15235375299) (lf 15235375299)) (node (lf 125909249589412) (lf 7305793455477668479024) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 385055) (lf 11275427880) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 8633913996089433210934) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 6051225691885624573972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 110620845065368920025317422)) (node (node (lf 117110136283283) (lf 8855139800492854706200) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 8855464092651374805076) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 8781415873493153955862) (lf 6107603027) (lf 6107603027)) (lf 210015244632126)) (node (node (lf 7969714099905612644488) (lf 8486313007608072929308) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107986125593821334) (lf 7305586267904576503816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622493337) (lf 7231916398394055458848) (lf 123709622493337) (lf 123709622493337)) (lf 3309867))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 88255274414891845003001860) (lf 119858310889516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954875284410613892) (lf 6051252709085342334988) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781927) (lf 8781541996272953114686) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 2214731789) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 9371972910223507357750) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 7305631310497920057364) (lf 112713566560397) (lf 112713566560397)) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 7822230218754297856024) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318390276241) (lf 8855464095949909688410) (lf 97318390276241) (lf 97318390276241)) (node (lf 1531270608053633044) (lf 8781532967083465801750) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761)) (node (node (lf 837755303000948874) (lf 9371900838335818137628) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819325099) (lf 6493992579054663139336) (lf 12819325099) (lf 12819325099)) (node (lf 15101288663) (lf 7969930276531855818784) (lf 15101288663) (lf 15101288663)) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 10537312397) (lf 6863008542915004121128) (lf 10537312397) (lf 10537312397)) (node (lf 69823216705591) (lf 7674701293364533772296) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 8781623046772594769956) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 221195) (lf 756688302966505483) (lf 221195) (lf 221195)) (node (lf 56628540153895) (lf 963869282075738164) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 7969759128750899150860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1925227)) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 13690830920) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 7305766418486741418004) (lf 16040714443) (lf 16040714443)) (lf 811059)) (node (node (lf 13745439023113) (lf 8412670144302153367576) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388627) (lf 131956831289446) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 7969741122048971030554) (lf 14564384967) (lf 14564384967)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 119858042454056) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7969786166841337839658) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 810733704162213916) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 8486529193584326639668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291179273090748661770) (lf 8781541968785162420236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 925797)) (node (node (lf 29139004465171) (lf 16107233392) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 123158993305676) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 7969687076654419230742) (lf 132506252353743) (lf 132506252353743)) (lf 7986667575)) (node (node (lf 5972893705) (lf 128653061865496) (lf 5972893705) (lf 5972893705)) (node (lf 3691307031) (lf 7010429355525432049672) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603593) (lf 8781623041275036631066) (lf 48934106603593) (lf 48934106603593)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 1053936877918814252) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 7969669056758351577100) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 7674737344151785357360) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187979) (lf 1026915282369413164) (lf 1187979) (lf 1187979)) (node (lf 92919941079177) (lf 8412634131997808754742) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 7010456383720266088468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192090855)) (node (node (lf 99516071190661) (lf 7895963151853741735960) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7674638250666331865110) (lf 14295916739) (lf 14295916739)) (lf 17114718399)) (node (node (lf 972865490711117960) (lf 8412535038512355262492) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691421737) (lf 6493947543058389352456) (lf 3691421737) (lf 3691421737)) (node (lf 119311374647448) (lf 7231979448788838760480) (lf 119311374647448) (lf 119311374647448)) (lf 3309873))) (node (node (node (lf 40133852209157) (lf 3539315) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565667) (lf 8634103141776224976940) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 7010483400919983849484) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127008828350631) (lf 7969885260326791331908) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 12214951990) (lf 3288473609) (lf 3288473609)) (node (lf 129204361732267) (lf 139650191573046) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 7010501419716539875348) (lf 114362968260748) (lf 114362968260748)) (lf 9372026984762365821102)) (node (node (lf 84022336846697872777953286) (lf 8486313005409049673752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 797232803100295312) (lf 8486529217773582450784) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112149942421) (lf 7969903249436533407766) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 981886983751221386) (lf 8486511165991677591580) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 7969732104954111623176) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114603735) (lf 6494001601647080685604) (lf 17114603735) (lf 17114603735)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 4228128799) (lf 8264979106917989695528) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866543) (lf 7674728314962298044424) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709622460577) (lf 7969786164642314584102) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 837753102903230488) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952419553286) (lf 112162266251316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852103) (lf 7305703363693911605260) (lf 48933703852103) (lf 48933703852103)) (lf 131407411962027)) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 14362001480) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 7969876226739257507860) (lf 1712209) (lf 1712209)) (lf 2023635)) (node (node (lf 48930482233367) (lf 117657945423896) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 7453250302382673575962) (lf 119311441649815) (lf 119311441649815)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938193) (lf 128654135607336) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 7305577262904345001996) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7674737340853250474026) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 1053928084040663068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1384489) (lf 9371972909123995729972) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 6493929535256949604372) (lf 129206509478091) (lf 129206509478091)) (lf 827437)) (node (node (lf 46732801155093) (lf 17046790270) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 126457528238156) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 7305631311597431685142) (lf 132506252353681) (lf 132506252353681)) (lf 16577781975)) (node (node (lf 88520954929289) (lf 8412471988117571960860) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 7674512142180183867400) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 8781388857392947822624) (lf 48934106505241) (lf 48934106505241)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 8855355984270085161004) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 6272586616372495335436) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012120989734) (lf 8781587024572645507120) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433739) (lf 11543863340) (lf 1433739) (lf 1433739)) (node (lf 11342766217) (lf 116560447045686) (lf 11342766217) (lf 11342766217)) (node (lf 42336231399437) (lf 7674539170375017906196) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735783)) (node (node (lf 117110136283269) (lf 6715389545532692463640) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 7305766419586253045782) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (node (lf 434201) (lf 6493974564656153624584) (lf 434201) (lf 434201)) (node (lf 190221619183690) (lf 7305793446681575456800) (lf 190221619183690) (lf 190221619183690)) (lf 3506485))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517145063557) (lf 8855491092258906521644) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 7674566187574735667212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 7674755370644922777670) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 12483387450) (lf 5436219409) (lf 5436219409)) (node (lf 129204361715875) (lf 117660227125306) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 8781397857995132813332) (lf 5436465227) (lf 5436465227)) (lf 7584211025)) (node (node (lf 84023517546408279781031942) (lf 7822239225953552613400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026295952) (lf 9371972933313251541088) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 972894631594852500) (lf 6125039693076896153626) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162383)) (node (node (lf 15944730714125) (lf 8855464061865049227292) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532077) (lf 7305658325498614562824) (lf 1532077) (lf 1532077)) (node (lf 17114554575) (lf 8781397866791225835556) (lf 17114554575) (lf 17114554575)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 286725) (lf 286725)) (node (lf 1279039888305586188) (lf 131951865233436) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 102266662387868) (lf 7305703361494888349704) (lf 102266662387868) (lf 102266662387868)) (node (lf 139653010866382) (lf 7969786163542802956324) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 92919001391241) (lf 3441023) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 8412535051706494795828) (lf 125906229436549) (lf 125906229436549)) (node (lf 118211393151171) (lf 7969732107153134878732) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175112361) (lf 7969930299621600002122) (lf 16175112361) (lf 16175112361))) (node (node (lf 10805715081) (lf 1105992) (lf 10805715081) (lf 10805715081)) (node (lf 8633913990596238000266) (lf 9371972912422530613306) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 7010555462912068419604) (lf 7449731143) (lf 7449731143)) (lf 132507191877809)) (node (node (lf 819738705199775878) (lf 102264782405656) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 7305631313796454940698) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326223))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 18144022470681) (lf 1026913080728682536) (lf 18144022470681) (lf 18144022470681)) (node (lf 139650796011694) (lf 7969930263337716285448) (lf 139650796011694) (lf 139650796011694)) (node (lf 7181492323) (lf 7305793449980110340134) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 1026904287253135384) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059377319) (lf 116560312827956) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166948361) (lf 7305766414088694906892) (lf 48933166948361) (lf 48933166948361)) (lf 130857655943338)) (node (node (lf 12013723795) (lf 15301959780) (lf 12013723795) (lf 12013723795)) (node (lf 11611234445) (lf 15435874376) (lf 11611234445) (lf 11611234445)) (node (lf 53331750363153) (lf 7969903248337021779988) (lf 53331750363153) (lf 53331750363153)) (lf 135255098540210)) (node (node (lf 2214797333) (lf 8486511163792654336024) (lf 2214797333) (lf 2214797333)) (node (lf 12148170917) (lf 6272523563778688778248) (lf 12148170917) (lf 12148170917)) (node (lf 16577650887) (lf 7674701303260138422298) (lf 16577650887) (lf 16577650887)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 123156108116112) (lf 100067101294636) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161600707) (lf 5682272791614206427148) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 7305766433879904206896) (lf 15369789605) (lf 15369789605))) (node (node (lf 385041) (lf 1035920282600914984) (lf 385041) (lf 385041)) (node (lf 26940786663433) (lf 139650057355316) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509461699) (lf 7674521155976508391444) (lf 129206509461699) (lf 129206509461699)) (lf 69826572574823)) (node (node (lf 99516071190675) (lf 8412417942723020161048) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898653840) (lf 7969732112650693017622) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 210015244697710)) (node (node (lf 119307280490633) (lf 8043591149838238384156) (lf 119307280490633) (lf 119307280490633)) (node (lf 855784546461073558) (lf 6493929528659879837704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 6494019613846566944800) (lf 123709622509781) (lf 123709622509781)) (lf 3195179))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 7453178237092054122508) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 8781532989073698357310) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837190414745734) (lf 1053941278180196404) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 792726454291169416) (lf 123157516910646) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5167947789) (lf 6493974571253223391252) (lf 5167947789) (lf 5167947789)) (lf 131407411994799)) (node (node (lf 7822230220957683957892) (lf 94568200896536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 131955757547606) (lf 97318524526761) (lf 97318524526761)) (node (lf 46734814781461) (lf 7453367393773962166294) (lf 46734814781461) (lf 46734814781461)) (lf 3350935)) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 7969714090555602108424) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698569883) (lf 7969885240535582031904) (lf 14698569883) (lf 14698569883)) (lf 3473723)))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 10537361549) (lf 7895981175048344272936) (lf 10537361549) (lf 10537361549)) (node (lf 4228341791) (lf 8781442887394336833544) (lf 4228341791) (lf 4228341791)) (node (lf 193520556769360) (lf 7969885242734605287460) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 756688309476966532) (lf 9060286475) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526040113556504708) (lf 8412553066105004310580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177349128326) (lf 7305676342096147333132) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15436906664)) (node (node (lf 14027071633) (lf 13691347020) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 139650460008506) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 7969786154746709934100) (lf 16040730831) (lf 16040730831)) (lf 974931)) (node (node (lf 963870385950048390) (lf 112160387203096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12148170899) (lf 9372026978707803340900) (lf 12148170899) (lf 12148170899)) (node (lf 14564384979) (lf 7010501423015074758682) (lf 14564384979) (lf 14564384979)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 2214830097) (lf 8265096200508301541416) (lf 2214830097) (lf 2214830097)) (node (lf 4228259873) (lf 5903624713299868942348) (lf 4228259873) (lf 4228259873)) (node (lf 15369789603) (lf 7231916403891613597738) (lf 15369789603) (lf 15369789603))) (node (node (lf 112709673787525) (lf 756690508633669660) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875298467) (lf 9371927873127721943092) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 7305793435686459179020) (lf 1663051) (lf 1663051)) (lf 876645)) (node (node (lf 7748434236364146507923) (lf 1080992562758418538) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611185293) (lf 116561923440716) (lf 11611185293) (lf 11611185293)) (node (lf 101553901350691461298454544) (lf 6493947550754970746902) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8523800631)) (node (node (lf 2214797321) (lf 125354526933016) (lf 2214797321) (lf 2214797321)) (node (lf 1499191) (lf 5682263782215928414216) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 7969885237237047148570) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 102266124582956) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 7305586270103599759372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7674728336952530599984) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 94567328710700) (lf 647199) (lf 647199)) (node (lf 2751766537) (lf 102266795671606) (lf 2751766537) (lf 2751766537)) (node (lf 8634004080183119200394) (lf 6125012668180596998164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110621361578709332567638062)) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 7010555464011580047382) (lf 6107619411) (lf 6107619411)) (lf 17114783983)) (node (node (lf 972865490711134356) (lf 98966515908636) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220062870) (lf 7674521149379438624776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123159866687700) (lf 7305703374689027883040) (lf 123159866687700) (lf 123159866687700)) (lf 3326251))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 8412724198492798189612) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026932878448541828) (lf 6125039685380314759180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 7969930293024530235454) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473613) (lf 1144013269854748683) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 126456051843126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 7453205263087864905748) (lf 114912724033677) (lf 114912724033677)) (lf 9372026984762366017742)) (node (node (lf 47830836387863) (lf 8043591147639215128600) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 125358956118106) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531272257522401300) (lf 7674737329858134196246) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227913)) (node (node (lf 981870491076804746) (lf 117658213859356) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819325083) (lf 7231862342004387381256) (lf 12819325083) (lf 12819325083)) (node (lf 15101288655) (lf 8781587015776552484896) (lf 15101288655) (lf 15101288655)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 819747495990444072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96114251522628260181950494) (lf 7969849198544423469064) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272273) (lf 7010555472807673069606) (lf 15101272273) (lf 15101272273))) (node (node (lf 352267) (lf 774702708119928856) (lf 352267) (lf 352267)) (node (lf 88858040197222780681601030) (lf 1026919677798449204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 8781415867995595816972) (lf 44535120453701) (lf 44535120453701)) (lf 7181262891)) (node (node (lf 1543675923) (lf 14362435670) (lf 1543675923) (lf 1543675923)) (node (lf 3020251149) (lf 1026937269984591944) (lf 3020251149) (lf 3020251149)) (node (lf 1695943) (lf 7674701299961603538964) (lf 1695943) (lf 1695943)) (lf 679987)) (node (node (lf 1677910037) (lf 8486457120597125791768) (lf 1677910037) (lf 1677910037)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 16577667287) (lf 6494019610548032061466) (lf 16577667287) (lf 16577667287)) (lf 3162395))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 87046200935750735069642768) (lf 123156577386536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 6493920523659648335884) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7231979454286396899370) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 85771235688476) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322021408760414342) (lf 8634103146174271488052) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385855918090) (lf 7969930265536739541004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 925773)) (node (node (lf 46731190509587) (lf 16107044875) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 8634103159368411021388) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 6493974572352735019030) (lf 132506252353741) (lf 132506252353741)) (lf 17114783975)) (node (node (lf 88520954929301) (lf 131951596797976) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 7231790284410349322248) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 6125057710773940551712) (lf 48934106603545) (lf 48934106603545)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 11543314476) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 8781325796003048243212) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 7969885249331675054128) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187975) (lf 1053936880133685292) (lf 1187975) (lf 1187975)) (node (lf 11342766245) (lf 112162400469046) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 7231817312605183361044) (lf 1679437) (lf 1679437)) (lf 140203907735787)) (node (node (lf 117108257235077) (lf 8264898033328603856920) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226791) (lf 131955623329876) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7969786155846221561878) (lf 14295916691) (lf 14295916691)) (lf 140204243271870)) (node (node (lf 1269787) (lf 8633895967397272535068) (lf 1269787) (lf 1269787)) (node (lf 450601) (lf 7969687068957837836296) (lf 450601) (lf 450601)) (node (lf 123159866687640) (lf 7305766425083811184672) (lf 123159866687640) (lf 123159866687640)) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436579) (lf 8855464070661142249516) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 7231844329804901122060) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 8781541999571487998020) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 102263910105146) (lf 5435957257) (lf 5435957257)) (node (lf 102815948431523) (lf 12482838586) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 7305649324896429572116) (lf 112713499443340) (lf 112713499443340)) (lf 9372026984762097385646)) (node (node (lf 84023517438318590189256710) (lf 98966247473176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026328744) (lf 8634103170363527299168) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307415701) (lf 7969930271034297679894) (lf 119311307415701) (lf 119311307415701)) (lf 3178765)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 8781388844198808289288) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603727) (lf 7305658340891777351716) (lf 17114603727) (lf 17114603727)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833775) (lf 7969876220142187741192) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709555343520) (lf 7231979452087373643814) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1400971) (lf 918817896196046872) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 8043735278220454035508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 7674638245168773726220) (lf 44535120453641) (lf 44535120453641)) (lf 131407411765419)) (node (node (lf 10403094675) (lf 15033524320) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 14630469704) (lf 11879686315) (lf 11879686315)) (node (lf 53331750395977) (lf 7674737328758622568468) (lf 53331750395977) (lf 53331750395977)) (lf 2023603)) (node (node (lf 1677910025) (lf 8634058094784834912280) (lf 1677910025) (lf 1677910025)) (node (lf 3557187621) (lf 5460866824533992112136) (lf 3557187621) (lf 3557187621)) (node (lf 135804250415255) (lf 7969759136447480545306) (lf 135804250415255) (lf 135804250415255)) (lf 3293467))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 123705863905425) (lf 131952670539816) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 7453151215494289850380) (lf 13624713411) (lf 13624713411)) (node (lf 6778806341) (lf 8781541985277836836906) (lf 6778806341) (lf 6778806341))) (node (node (lf 7527046280383705464964) (lf 10470088732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26940786663461) (lf 126455917625396) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 7010438369321756573716) (lf 120410282221763) (lf 120410282221763)) (lf 630829)) (node (node (lf 29139004465157) (lf 6198808653873847435288) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228243499) (lf 8855491109851092566092) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 7674566193072293806102) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16577781943)) (node (node (lf 119307817394327) (lf 92369446043676) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642742935) (lf 7969660047360073564168) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 6272640670563140157472) (lf 53332287332425) (lf 53332287332425)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 112161729380396) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 6493947545257412608012) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 8781623053369664536624) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695883) (lf 918833289358835764) (lf 1695883) (lf 1695883)) (node (lf 97318121808009) (lf 117659958689846) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996941) (lf 7969687075554907602964) (lf 5167996941) (lf 5167996941)) (lf 140203907735759)) (node (node (lf 6641530511650192507012) (lf 6862963498122637312024) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719405) (lf 125358687682646) (lf 3288719405) (lf 3288719405)) (node (lf 14698569923) (lf 7674701301061115166742) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 50031738740763) (lf 1026906483658915868) (lf 50031738740763) (lf 50031738740763)) (node (lf 335897) (lf 7010483398720960593928) (lf 335897) (lf 335897)) (node (lf 190221619183642) (lf 7674728328156437577760) (lf 190221619183642) (lf 190221619183642)) (lf 3522869))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229469349) (lf 128654404042796) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 7969714092754625363980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 8781560015069509140550) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 112159514787912) (lf 9731940489) (lf 9731940489)) (node (lf 129205167022243) (lf 119859250413626) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 6494019607249497178132) (lf 5436465223) (lf 5436465223)) (lf 62129856716849)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (node (lf 1080961228892078224) (lf 126458870415456) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 117112082825364) (lf 6272613645666841002010) (lf 117112082825364) (lf 117112082825364)) (lf 3211535)) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 1532061) (lf 7969741112153366380552) (lf 1532061) (lf 1532061)) (node (lf 17114521807) (lf 7305676355290286866468) (lf 17114521807) (lf 17114521807)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3424585) (lf 548869) (lf 548869)) (node (lf 88521223397517) (lf 139648446742556) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 7453277314084833198088) (lf 1564735) (lf 1564735)) (node (lf 139652608213198) (lf 7231979450987862016036) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 6198790635083801870468) (lf 3473791) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 100067638165556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 7453232280287582666764) (lf 127008023044291) (lf 127008023044291)) (node (lf 16108011748) (lf 8781587038866296668234) (lf 16108011748) (lf 16108011748))) (node (node (lf 11879456905) (lf 1138760) (lf 11879456905) (lf 11879456905)) (node (lf 8633913991695749628042) (lf 126456320278586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 7231916391796985692180) (lf 14027448523) (lf 14027448523)) (lf 16174948529)) (node (node (lf 963853893275631750) (lf 9371783742546483036184) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12282405043) (lf 8855491123045232099428) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419557713788950) (lf 7453205266386399789082) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3227925))) (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 2214846493) (lf 1053934678895558696) (lf 2214846493) (lf 2214846493)) (node (lf 1144019321196298414) (lf 8781623031379431981064) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15504023779) (lf 7969876236634862157862) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 1053925885017407512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338443943) (lf 9371900851529957670964) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852041) (lf 7674701295563557027852) (lf 48933703852041) (lf 48933703852041)) (lf 129207784521898)) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 15704342600) (lf 11879686309) (lf 11879686309)) (node (lf 101553310987325458780586000) (lf 7969930269934786052116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023543)) (node (node (lf 1677893641) (lf 123155503644696) (lf 1677893641) (lf 1677893641)) (node (lf 12148170901) (lf 6493884492663606050824) (lf 12148170901) (lf 12148170901)) (node (lf 14430036119) (lf 7969849208440028119066) (lf 14430036119) (lf 14430036119)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 123156108083344) (lf 9371765739143089799212) (lf 123156108083344) (lf 123156108083344)) (node (lf 15235342531) (lf 5903633720499123699724) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 7969849220534656024624) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647185) (lf 1053934681110429736) (lf 647185) (lf 647185)) (node (lf 2751782921) (lf 8264979114614571089974) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 7969669061156398088212) (lf 129207314800843) (lf 129207314800843)) (lf 69826438324327)) (node (node (lf 117108257235091) (lf 8486204919017992585240) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 6494001593950499291158) (lf 1728595) (lf 1728595)) (lf 1720444884563640382)) (node (node (lf 119307817394313) (lf 8264952078723155656732) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220161190) (lf 7010438362724686807048) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 7969759139746015428640) (lf 119311441764505) (lf 119311441764505)) (lf 3244331))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 8412697176895033917484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182341) (lf 7674539165976971395084) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 7674737351848366751806) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 8634103147273783115830) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 7010483405318030360596) (lf 114912724082885) (lf 114912724082885)) (lf 140203773485263)) (node (node (lf 7822230220957885309060) (lf 9371720692151699734552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522516036) (lf 7674728322658879438870) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3482023)) (node (node (lf 120409073885339) (lf 8486457122796149047324) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 6125057697579801018376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14698504347) (lf 8781541979780278698016) (lf 14698504347) (lf 14698504347)) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 88521223348365) (lf 94569274638376) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341883) (lf 7231979435594699227144) (lf 8523341883) (lf 8523341883)) (node (lf 193520556769312) (lf 8781541981979301953572) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 756688309946753158) (lf 702645113813434392) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 7453250294686092181516) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16108011688)) (node (node (lf 14027202705) (lf 14228185172) (lf 14027202705) (lf 14027202705)) (node (lf 3288703019) (lf 1053954470104891464) (lf 3288703019) (lf 3288703019)) (node (lf 13893198023) (lf 8781442893991406600212) (lf 13893198023) (lf 13893198023)) (lf 974899)) (node (node (lf 1253401) (lf 8043735262827291246616) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 139653278580836) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 7969732114849716273178) (lf 119311441748167) (lf 119311441748167)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 6509830173) (lf 116559507521576) (lf 6509830173) (lf 6509830173)) (node (lf 401441) (lf 6051198665889813790732) (lf 401441) (lf 401441)) (node (lf 15772475619) (lf 7305703380186586021930) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 774704907143184412) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875364007) (lf 8412724202890844700724) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 7674737324360576057356) (lf 58829979623499) (lf 58829979623499)) (lf 876621)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (node (lf 792728653582860428) (lf 117661435084876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 7010456384819777716246) (lf 123709085573325) (lf 123709085573325)) (lf 7986798679)) (node (node (lf 48930482233353) (lf 126454038577176) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309031) (lf 5903624711100845686792) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 7969903251635556663322) (lf 1777753) (lf 1777753)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 9371783753541599313964) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 7453160222693544607756) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 7969876242132420296752) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647215) (lf 918828891312324652) (lf 647215) (lf 647215)) (node (lf 3288670217) (lf 963870381587365942) (lf 3288670217) (lf 3288670217)) (node (lf 8634058124478226456714) (lf 6272586620770541846548) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 110621361578709332299202606)) (node (node (lf 99516339658901) (lf 9371648634557661675544) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 9371972926716181774420) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 7231916392896497319958) (lf 14430150867) (lf 14430150867)) (lf 140204310388927)) (node (node (lf 972861642219094152) (lf 9371756723147742019612) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653868811560468630) (lf 7969669054559328321544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638552) (lf 7969786161343779700768) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 8855446056262632734764) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276495052932) (lf 6272613637970259607564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 8781623061066245931070) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 1144013270727770164) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532267569981440010) (lf 128655075131446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 7674566191972782178324) (lf 114362968260804) (lf 114362968260804)) (lf 9372026984762366017710)) (node (node (lf 47832447000599) (lf 8264952076524132401176) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833297) (lf 128657491050586) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530437) (lf 8781541974282720559126) (lf 119311307530437) (lf 119311307530437)) (lf 3260681)) (node (node (lf 981886983818403978) (lf 119857237147676) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12550824107) (lf 7305649318299359805448) (lf 12550824107) (lf 12550824107)) (node (lf 17114603739) (lf 8781623044573571514400) (lf 17114603739) (lf 17114603739)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 2214846491) (lf 100066832859176) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 7305793433487435923464) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101272225) (lf 7305703377987562766374) (lf 15101272225) (lf 15101272225))) (node (node (lf 614411) (lf 810731504870522904) (lf 614411) (lf 614411)) (node (lf 88859811084653856798556166) (lf 12080185396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 7010555458514021908492) (lf 48933166964805) (lf 48933166964805)) (lf 61030076604459)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 14227767368) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7969849205141493235732) (lf 16040714439) (lf 16040714439)) (lf 1666396739890462770)) (node (node (lf 18143619768329) (lf 116558433779736) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 131957099724906) (lf 12550824083) (lf 12550824083)) (node (lf 14564384919) (lf 7010528444612839030810) (lf 14564384919) (lf 14564384919)) (lf 3195163))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 88521223381137) (lf 125355600674856) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033730115) (lf 7010429357724455305228) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 7674701312056231444522) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 954848891969896476) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486322024707362447494) (lf 8855464075059188760628) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291233317385788735498) (lf 5682272796012252938260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 925741)) (node (node (lf 29139004497941) (lf 16107266160) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 8855464088253328293964) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 7010483406417541988374) (lf 123709085556881) (lf 123709085556881)) (lf 17114783959)) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 7305577260705321746440) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 6493992592248802672672) (lf 53332287348809) (lf 53332287348809)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 8412634126500250615852) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 6051225687487578062860) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208364209366475784230) (lf 8781541988576371720240) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 1433745) (lf 1080958477897957420) (lf 1433745) (lf 1433745)) (node (lf 97318121824393) (lf 8265096208204882935862) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 7305604288900155785236) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090831)) (node (node (lf 117110136316053) (lf 92369177608216) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 8781442895090918227990) (lf 14698602707) (lf 14698602707)) (lf 3162371)) (node (node (lf 32437673631771) (lf 100066027552796) (lf 32437673631771) (lf 32437673631771)) (node (lf 450585) (lf 6051252706886319079432) (lf 450585) (lf 450585)) (node (lf 123159866671256) (lf 7674701306558673305632) (lf 123159866671256) (lf 123159866671256)) (lf 3391797))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119098552453) (lf 125355869110316) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687899719) (lf 7305631306099873546252) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 7969930296323065118788) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 3288604689) (lf 3288604689)) (node (lf 129204227498147) (lf 112162668904506) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968211596) (lf 7969732111551181389844) (lf 114362968211596) (lf 114362968211596)) (lf 9372022478413690945710)) (node (node (lf 84023517546404981246148614) (lf 9371756720948718764056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8855234388183685070992) (lf 8855464099248444571744) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761551708356) (lf 8781587010278994346006) (lf 118761551708356) (lf 118761551708356)) (lf 3195149)) (node (node (lf 18143888236565) (lf 8486529180390187106332) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 6494001586253917896712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698602703) (lf 7453232293481722200100) (lf 14698602703) (lf 14698602703)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 4228112411) (lf 9371783751342576058408) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192430) (lf 8781532959386884407304) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859683) (lf 7305766428382346068006) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 954846692946640920) (lf 1663115) (lf 1663115)) (node (lf 96218610196643) (lf 8265096207105371308084) (lf 96218610196643) (lf 96218610196643)) (node (lf 48933166964745) (lf 7969786150348663422988) (lf 48933166964745) (lf 48933166964745)) (lf 129207851638955)) (node (node (lf 12013707411) (lf 1053967666459263076) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292621) (lf 15033172040) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 7969885233938512265236) (lf 62127843418185) (lf 62127843418185)) (lf 1859795)) (node (node (lf 48929945346057) (lf 119856968712216) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187605) (lf 5682227753418909384712) (lf 3557187605) (lf 3557187605)) (node (lf 14430134471) (lf 7305703371390492999706) (lf 14430134471) (lf 14430134471)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 88521156264080) (lf 139649252048936) (lf 88521156264080) (lf 88521156264080)) (node (lf 14161584323) (lf 7674512144379207122956) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 7674755355251759988778) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 10470121500) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2751782949) (lf 8855491096656953032756) (lf 2751782949) (lf 2751782949)) (node (lf 129206375243971) (lf 7231799298206673846292) (lf 129206375243971) (lf 129206375243971)) (lf 1957999)) (node (node (lf 46732801187861) (lf 6346382606463792283672) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 128656551526476) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 7969714098252183502870) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577650871)) (node (node (lf 119307280507017) (lf 8412490002516081475612) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322663) (lf 5903633718300100444168) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332377) (lf 6494001599448057430048) (lf 53332287332377) (lf 53332287332377)) (lf 3309863))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 8412670155297269645356) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 7010456379322219577356) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007367) (lf 7305793463174249873470) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433735) (lf 954862086109429812) (lf 1433735) (lf 1433735)) (node (lf 11879653541) (lf 119858981978166) (lf 11879653541) (lf 11879653541)) (node (lf 5436448837) (lf 6051252713483388846100) (lf 5436448837) (lf 5436448837)) (lf 140203907735727)) (node (node (lf 7822122132367603810436) (lf 8043555118842196099096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 9371972927815693402198) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 7969849206241004863510) (lf 14698569875) (lf 14698569875)) (lf 3260675)) (node (node (lf 85231410240267290920763402) (lf 10469572636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 7231844327605877866504) (lf 1531963) (lf 1531963)) (node (lf 190221619118106) (lf 7969876233336327274528) (lf 190221619118106) (lf 190221619118106)) (lf 3359035))) (node (node (node (lf 79791760605869320014209030) (lf 3359103) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125905424130181) (lf 131952938975276) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 8781370831999322030092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175128805) (lf 7969930297422576746566) (lf 16175128805) (lf 16175128805))) (node (node (lf 10805715085) (lf 119856096297032) (lf 10805715085) (lf 10805715085)) (node (lf 6862972516324592599178) (lf 123157785346106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 7305676346494193844244) (lf 7449747535) (lf 7449747535)) (lf 1657386792661942320)) (node (node (lf 118207768879251) (lf 9371765728147973521432) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 128657893703776) (lf 1466419) (lf 1466419)) (node (lf 118761551593620) (lf 6493974574551758274586) (lf 118761551593620) (lf 118761551593620)) (lf 3244303)) (node (node (lf 1279039888305635348) (lf 9371972895929856196636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1482925) (lf 6494019600652427411464) (lf 1482925) (lf 1482925)) (node (lf 123159933796558) (lf 7969759141945038684196) (lf 123159933796558) (lf 123159933796558)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p41738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x403e28580e49f1f3e3c054478d85c6022a3bfc05f01a2017c3bd877f10f221d43b5878d00ee403c0b950138dfa14a2808c6170b59403e15d83ad0561403604a8f9ca0171fe43b5476580be025c3b28fec9fc710e47f1485f90be03427a3c33b1e8d40260879004a00f1fec406c87b1019401604e834701c9133e04f84cea0070ebc14e500180be03443bd88790ed601ec0028fde9fff0dbc0724ffd8b2e0f2a7b6c0d11eda05d23fec0d10ef61dfc43c88750ed61ff403c800708f5134e04f84d29ff701ac1a480e49feb087c0498ff49ff318242964ff7876a3d627fac1191fe70ed47ce4ff1806e02a27f6c4fb00be10e47f64fef80be3fb624e847c9fcf3f9c0684feb902614a27a9cf5301a13fa629c80e49fcf1dfc3b6807a8f0b1e140684fe580be065c0ba4fe38d2e12da7f0c77b01a13f7e7a582969fbb06747ac486b90fa21ac38b4a13881e284a7edc70706f53f6602f82c1007601da7ebc19701e20b1419a8f589ef71be41bd4f5980be3dac41e87bf052a003c0028f589ed7017c3b887911ef5217e7b5829a8fd7217c3f54fd58e0e0dda7e9c30906e53f467b787989ebf00540688f5f0eb51f2e41e87ca9f9f01a42cb81868fef21d43fb48038fda200a7e6c70306f53e3e7c780d09f97014c1918fc984a60a1a3bec77d01a13f1e12882869f8b1db43bc42eb87c60baa7e1c54d0bb93cf60358f3c9f830d2c2114fbf812a0baa7dec8830fc321f43f04f99813204041948f988ec71d8c40d4761907a1d827ddc34905613cf61a48f3c9f73220c41ac87d10691e0e3c180d09f6f20c44238888903f21f440f4fb5854a0f1a7d9c2a9078d3ec629a87089f5f1cac3a44fad870a104c1f34f4181fe3d027d5c1bb01193ea628680e49f4f14643014fa5809602323dbc0fd0f6d3e8e082823e8f8b03447af87c48f8721e43e14ee9809a3ba27d0c6150b593e7e127865105391eee43a87ba8edb21d43b64f9d80c203447b6817a9f3703ec06847df91021f7a7bbc10d0c36091a7a2c7c51eee0d8a3bbc87b0eed21fe7a283628ed31da443f87489f33014c05c4f81812a018c1278f8105da3e5e3dc8f9590f61f127b5cf6b0f753e4e0318f809f23085c0fc80d1014e3e3e3bd88790ee93d9e076831706c51ede04c804901711d96401876381a21d943c247598f6e1efc3ac87630ed620047b34f8d8efe03427b3cf6700f53e2e068847d0efe3e2643a87fc9f0f1efc41e88009f0b1f4c1b14f838a22181a7c0c24f052d3dfe0ce8f429dbf012c76f4f7d82323da23aec06101e60b3c0ce80d10ef61dfc3ac875d0ed61e347bdc077000605ca75dc04d1d753de63bb8f7790f61f427bac09f1ee7141c0724f719eda03427b4cf6901a13dbe43a878c9edb1e347b5c8750efd3da63c08edd02e51f4e3b187d29ecf001c23e4f418132083c7a0478990f21e227b2c061007603c40cb8f4380ee03447a1876a8f37217c3cd4f559eaa1eda7b1c21d02e5022603380889ec321e43db408780ce021a3cbc87b0f2d1fe643c87f89ebf21ec3be4f5d8eb21ea411a4f539ea61e0a0f7c09b03dd3d6e08d81848f1f1e3c42f87bc9eb305cc03b8f578f123d5643c876a9e9302747a44ecf813e3b3a133c3a1008a099a7a9c2951ea31d8c3df4f4f88463d361aa83ca9e971efc06887630f053d261a883029e8f093c14a4f4581a21f3c7a1c8790ef53d0602880b89e7f01ac1aa8f3d84a20ac2046c06701192196035835504a20aca3b3c76710c93cee00f8f3980620a1a79bc04f1d5d3cd628d84ee83e7026c0f94f338db61d52798c25b04ba1c92797c5230c193cb60c083ca9e5702c427b4f2983b607fa3ebc87d0fad3c9e26084f29e4b04341224f238e5e11dc2c24f218846038c3024f1f9da600ca78ec60f0a92210c78dc8210ad13c6639687489e2f183478ac81f10fa2102789c54f0b8e3c460a885789e1f1b1423b8e809e1b16dc23b8e8290db21b438b4f0b8a721c22784c7a3104321dc4104f0782521c92782c839108e1f9a781c81d106722044194f0182160dca77fc585103a20a644088288fb321dc3ec4efd805a00bc31c4efb84c20d4c1804ef986a20bfa77bc34f06013bd623084ee8a8b1304277453d8a7a03642a24ef38b663bc62a485669ddf006c017846a9ddb094c19082fe9dd7169c2cf812c85bb019c08382dd010d3ba603382e101193ad62218eb49dcf027c287844309a53b960da8ee382360572770c7b710f21f3a76fc067020a07040444edd90be1e3a76dc06d0a1e3b6624686698cbe19a43924ed78bfe1cdc3014ed581ba03840194ed384aa095c3924ed180da143c2454ecf8a22134a766ca7f07f62c2a765c105037608fa764c51901c93b1e09085609d8b041403381c70111070e0e185d69d8703541224ec18c323afe28585429d7b019c08382dd01153aee03382e101153ae608583789d6f1cd43434eb5813e143c2654ea7813e10f47534eb38a123ac6036843b09193abe033810901153ab630c850b0c053aae033850909193aa6033810901113a9e273850709953a96284848a9d470a1413a80329d430d4c1814e9f84b20bfa425c87d10953a76391871b05520f2a74dc6791d213a66440887e9d2f04ac0f64e958aa615540194e93870a10241f24e9184b20d3c15c4e8f8a9a176a746c5b70a3a3a22745c51f0a462cca744c4770951) (ReplayFast.packedGroup 6 0x1ddc3fd50d988fa402e805807aa1af14542cf90c10bca08ec2ff50d5821a403a868c03f00c203ac868887521a71e243ba50d183fa0292867c62f0d41433601e849908fa432e8058078a193432472a84a51c95432624c849f1c9d431e02480baa18b0d34382850d0de1430e09181eaa183179474b50bf8e6e1d527eac2df1fa942f61d88172a0f3029483c8234a17704a41c481eaa123041c0279090a173192423650b7830a06342cb81d2a06b03bc02184e101513d16185824d1e893d4e04980630682087c7a946758c6e40d2337c66f0cea1c926b9c6390e49330e6618193035235ca661ccc3033e349285ac34b06f142ce085823e888b111c2228724a163200c23d50af8802057a3e2c095067a0f8c3e250ad9f2a0bba855c3b5022a3d1c3c78172a1530b1c7a350a79fde11aa852c5090919428e2a78576a143152c2ed509f84963f647aa8294a13b145c2464fdb821e3f6a84dc6f90d95426600c808aa12f100c1b950958daa1a92849c3fd084540ce19d824f012a018c7c687830f761f2c819509185c6022a847c3af1e8d423603480e4a097412c296508b81c614fa844c61904893b5e7568ed70ea9421e1f1821f03bd42161a590149fc709341768fe304d1420e31786a6a103182c293507f8fda1f0283ec11b031941ee11a80a720f31ddc3d55077809a022a83acfef08dd41ce00d8088a0ab146482a50718876122a764c3591d9141ae28a906a8f0f18a43534141814a05043c38778a0df0ecc7b1906d8f1e0a6a835c5a7092141563a99054a0d30e0c1f2468b8df21a2a833c4e1014d41962d3848aa0c7182c11a40159dba0052830c5090a7d417e21d859309154176018846ca0af211c3c2876b1006415a82dc4a700fd41667698288a0af01ec003847a9fd7211c7f5505586b21bd2829c43b092540ce14a903305dd41463a98606a09f3b4c146504d8eda01ea825c609048d412621a847ca08f0d640725045823606127a2c3331e8a0bb2821c211017141063a98359084940fe7a3878f1ec540f6418886ea07703f404547958232085c3bc87751ede1e540b981df20670eb4813c3df083d406621d846c9feb040c27680bc9fe3069c03b4fef888210fc3924fe580ee3d5c7b14fe38f661f1a7f0c1050382012c0434fdf908a18327ebc10d0a7d3e7e029821120650f360c3873f078d0f161e2871d07993e467c3847c8eff01ac3bf4f8f81223e3a7c0c0631fbd217e031885e9ecb03ac7c84ed980da3b6276dc04b01111d9628087648eb301943ac488184323d9243ec4431db50bae04a82ea90f7025c7f1487986823fd243bc0651f3d21d610c90268f1b01b43c6487380da4062438c2191fc921b610c8fd690cf13f47f7486381223fc2430c33b1f0101ee02f807a80ef017c03b407d80be01f203cc05f00f101fe02f807e83bf024c0ef429580c60a52054c09101510bb604a82ec83c3024c0f041e38126078a23fc06508fd11f6032847c814b024405244b3812e12ca23dc06508f5120e032848289030194240429980c60a6214ec06305390a5e03182968537018c14d417b80c205ea0bac06102e905de030817682f301840bc417380c205ca258c097096112d604b84b4814f024405340ab812202aa177c09505dd12de04b84b690b721dc436485590ee2152416c8771059201e43b8806909b21dc42647a190fa1e823d9c8750f651e1e43a8786908f21e47f0475790f21d5a405c87910b51fce43c880a8fe31fcc3f847e98fe61fa23eec7f30fb91e9e3f987a6908b211c4224839908e20e2418c8471061209642388248f4b211c3d2485790ce215a404c8671011213e433884e8ebf22043af4851910221423f6c7ed10c5206e3f6881a907b20f443047b5907a1ed23adc87b0eb51ec643d87b08e2f21cc38b486f90e21c5a434c86f0e2d1d7e4348716802b1d7c00a475b8eb600523abc75700293d1e0318f469ec704640308f629f7701ac7dd4efb813a3bea77bc09d1ded3be604e8ef89ddb02747764ea580da3a92760c10d1d81132e04f84ca8183026406040bd813202f274dc06b1d350ac603582b0899b027c26644d1813e134215cc06b05710ad603582b4856701ac15942b780d60ada183c09d060d0bfe04e82fe860302741804303813a0c0a74fc09d1d3d0c1604e8304891b01b4246418580d206120c5c06903150636034818c811f019c04740bb813202ea05cc099017102fe04c80be831301a40c4418780d2061a74bc09b1d2d07b604d81ec83d7026c0f541f1813607c2247c06d091d12460368490891701b42454ed188863b4281cc1091d753b160278ec49d2301ac7485037809203f40444f5b80d206d47ad50358c6a00ca819c0ff01320cb405c4ced80d206ec0c24c7998f207e40fb8c3c98f331e40fd8ceca0630084017848ca05f186c2a142418c2e0902816c6170485124e03684929fbb0b147ee502b8c061814814c5570bd13f760798fdc9f3708747aec3b31eb120463f6881085bb013416e479590f21e523dfc50d09e51d8600a87610f7d1dee07b80971f36182c7ae877aa04f04540c88172a04b00bc238502381364052045c06701153af60268ebca04306dc2d6501f82fa04b280ec25105111f163e282ee9d430274750501b809e3aa2801c3530ded1e06031900281a31e040684f9b89f63e6a80cc10f202f14240725015821e)) (q (ReplayFast.packedGroup 6 0x2ede2a48f22976b2edc24a8bb4a42f01a40339216829f07440e7814f1d8535062c18d40a19b10d486652239bea0b2c70b5221857a0b04605521f845e379290dc0e100da01a4302921b0c05487603680690a9e16b290dc5570b592efe0d08bbea42f484c90b81a5243306645d5521780d2484c0339215977e06545d75213835a069c0ce8cb8a4230a743c7817a9fbf1d24458cfdf1111223e458888ea41f01ac0348419071e0f3a145c28b07fe0a2281ec72f207a3c8a906c5491e461834414883ea4170b8c0475209803a0ac2903c76f0ffe127423d800700f1481619a8f809ebb06747ae47598eb20a5a901c71f0e46098a900c30707f60c028ffc435092e11ea8fec24b23f70d0c14b504da09a205a8fcc04f01191fde3fb880ea3ef3b5424651f58cda461a8f9c0d901ae1d4c37b51f1887a132a8f7c5f9084d47b639c8754a3d717940f951e99e620ac28f3c21d023205ea8f2c55923c7112c39251e1836a061a8efc5e71d69477619d829ca3b7016423651d9844205ea700ce010d952cf61ee83db1421279659e86bd14f5264e2898699089613324b8c7e71072177246fc0b3116f437c279489f913e22dc4a2813b13c922de09b813f1325227e4b889c902722a82447c88f113e04fc44b48b191be22c409d88b691bf04e409b88dea3af01a40c3802701c9475603582b3005203928e9c54f23a31cfc392512d8c521e1c89686a0a39f130427a51cd8c520bcc35151cb840a3c242b55025803640928e4c5cb2249471e02a80c0a107027c04e90829e671cd4799484d909a1f8a8e2d1c518a2135c62551c589b2136c6b351c388723d7a8e0ce990e8d235604f809d0f0e0264015801911a946fe43788250acd46f62b4882510dd242635e8908a37711b42be4c458d7e1d1a46ac46f09e9234e04f809d0d721abc469878711a9242e48591a307c631128dcc5c52229380641e878299c7337c0fc8c2e988b026404d8c452345325e188830b192d3206640830d1c0131be04f80990a6a13ca485c09d121631bc0fc81fb19c531be4858099013a30cc0fb8c6e9213027c04e86b10d762422470c4af0bb522e62a585689143027c04d8cce913322e44708899027e2282470c139026e238245cc891116604ec45c51b788263c628dac7dd104d333e2a885e8988b333c1da8cb71a5607f462251a98a9e171c2bc4d978ede317e01b8076925b24b48d488fb004e063406d841f18be23ca32ec65d0e49317e45f8385013e026c62f87e907ce076c814891898bf222c6cb891903b6317c1e888db07fe23a26cbc5f91e3224ea62fc0990136317c04e83151b2d24b649688fa999f026404d8d7b199a07f462c492d881223ca485c099013a026c62d8d7d03fa333a484c90b0f0e2422490c09f013a425246bc8d7125a1adc46a48d78d561ac446b491f923e1acc356892c923f247c3558920a347026404d91a1a342468a8d9cd1703f632a28d0d1a119ce07ec63951a3a34636028d8c54309e546be6d38dd903f232a28d6c09f013640a28d5c03700f23f1443151a98802469e47983d111d1319e0fe81f718cd469636a8708a347334c0fe8c5ea34307dc0fc8c36a33f07ec63e519d869e0964159519b9eae05ca8ccc34904a20b44159519780aa02f28cac70b0e2216128c9c1810a9e15dc2d691918a2a3ac28c7c25f04c21c928c6c835231721043075189812a0ccc3c1518784a20b541595185a256100c05d50078a0210e42419007096d460e30b8604a303083419280c0a2ff140c21c8651090545f63288480a2f704647b651799ba607e46d1517781da03dc5d05175833e05e28b9c3f503d545c63948746a2df042c072516d8a2e12428b5c7070a1215028b4c3470636459e12982fea2cb00bc8a68e9502bd458e082804d010d458626c84d71871432e865847aa2bf31040cf8c289f733ee42ee515d821a03fc61f4cfb866a0ce467d47cd8fda1f328adc679057145667e280a4a2af02741a880e4a2ab1a8c7735153822a04646154f6d80c23db28a8c05b0065453e2f98420a29b18c48a5c73d0e49452606c80d70ea61bca8a3c333049a0c2c1764f799ef20d8a8a2c0e301b20acc00e808aa287048c0c651418b2644fe28a849088e7143c2394f7184323dc40bc437d87ea0d4420f437586fa035c1ba4e3985d21b0c71c513d8a9216c42b451358a9244d289dcfaf2273183c89bc845111144d62d88faf0ad220844424167823a07aa0b0c16700360582899c7a1108144c62278566a25f15442bb512d86a63bb2239c443091911a6234801f08e544ae08180bca2530154275843d08d5449e390864aa24b15442bc51238aa215f2890c7010d41447e2a8911d88c215f288dc27d075544661c3910aa22f1cfc1e4457b8a9e15ea88ac54f0af1444e1c383aaa22313042f4510f88c2192a886c5350c39442e39f81810791442641087e2a20f18a435051059082183278dc54b1e3620da881c40f0e9144061a88422a1ff05642be50fd8c5a18ac01950fb8a3618327ffc3671ffd43e636f80e4847708ec0724203827e080a87bc7df0f3d43d617c86a2a1e70e0c1f450f1845e0802877c50b0a760392876c54b0bc143ae03188011f123d447c6800b052d43a604c80ff01c9439e00d8286a1cb1954871c85710d1438602a80ba882b0f8c20a50df899e134c86ec43d09ed42260869088a1b7) (q (ReplayFast.packedGroup 6 0x112c21e864b0d0a0a1a9b4c46b0c954d5e9ab8aa4a6a74d4c4e6536787a22b929b2d34b13994d8e35786ad16714d8608180baa6bf112c31c535d87a22b529adc3d914554bee28392faa6b339b473484951cc54d5e1e88adaa6ab0f6451a535387a2275a9a8c3d115bd4d3e50883d5150d4d363948b84a6970f644de534986b21c229a3c7370e494c7606b80d926394d1606c84d2a68706fc17249a3845e08a44d153418e7619f299fc70906da1a3299ec4d30a0e13da99dc3db13594ce60a3901e8e1b1c343a450ff88c643fa782d2f911cd0fa678283e8a20b20d4882533787b228f299ac02d03e54cce1ed89b6a6630f6c4d9532f8ab200ca996c64b04f21a3a995c72d08221d1a994c44b09a54c9e4448744a64b3ffc38453238e6a189c33e53218a260d4c98e531f8e6a19f298ec3070062134a98dc12303d94c6638a8568a62f04342a151e5a3ca134a98ac22f04094c4e78d90a0a6231ca43628744a61f04fc09d894ea61b159c2c284950c194c2e7638724a61300cc1cb93078ab61c92982c54b21da3c0c2b3530380b611ba980c0fb1fd54bfe1ec8a3aa5fb20cc41f52fb8a261c2283ed07d03a14be61e888f0a5ef0c7438452f588ee194a979c72f10b54bc62078b02a5df115477952ed889e146c27b52eb891619f2935c5b1027e08bc935913ca5d3207474c92dca5cf16cc59352e587a22ba2971c46525c30a0c32552df940a04fc5aa52dd8d8a45c290bc46509ed3dc60308f70912f01a403392170392225a96dc5bd13bd4b662de8b20a5af08bc0ff494184662502899c22f0c2644cc0ff52d584b20d3c1834ce599ca10a467352d3827e08bc67852d181ae0c1c01681eaa59f16f42d88b1a9e1f148c78752cd8d561ab44fd52cb972e1acc5c4520786a61bca8c9cab9157f1ab45604ab5957e2ad43558ab6957f1acc3568abea173016c85c507981d641e23e2c21f0f893e6e1638f9a9fe312647f8507b81d641ea7aec0f5240d325e1638f5c9903325c640517d8b8e464a20ac33d082942ae11090aa9fbb0cd47ee4edb82123b6a3b2c0f50ec902a602080a8a0cf14148be40ef81de419a8b5c10f22d54b261a5916e9fab043c7ea50bd844242f2175c33d05d521ee280887a90ef0cfc43b4fc785a63f1a949c05b25254a1e27d9286a58f071c941431f82020c7a929c03f24a545de0799176a2b70d5c8ad52c588223c628c2c103230921d603088748f1b041c3c6486381d2218a93dc66124f53bb61a88eec91a71af4469503b809240ea77dc69b1df53a7e1a78e9ea5871a0c24652c1899e13342a8843d0af94afe3288758a57b146495dc35301c9417e28a905ea5730e3c1e352b786920ada3fec7fd00020034865525582024952821c0ff20854ad61d992a6a1b3436414c52a981e61d627f8c435007a0b1c1d992a90ed61fe47b0847d019e0a6a01cc3b3033a0b1c08a80391fe205cc06580c325670a6c7aa80769fe300e416387911dba3d443b7829b018a3fc2958c72307953f1e0268fc69e7b0b4479e52af886a11fa83ec18b20fa074a956c103017d4aae28983530d3a1bc23acd0d90eb14aa60ce807ca54f092c15f8294a54b14643a98602a3bb093c8ee52a380ae059292ec81f0ad146ce8d98da6a33f49748cf8d8aa543484c5e7819517792c56397872b172906ae0d58baa93bb2a5458a813f13b94a7e09f9134a53b1cfc2d383caa2b300dc8ac51eb825647aa94dc0cf019a0a5494cc78f02f14a5e12583410529431e07e90c6a52b012c08d81b702bd4a4e16f831b0c924a461298288a51f03bc27f8f8ea51b1c947f7928b8c6600ca944c43b1d494a1e21b84d709614a16332909c9def096477b525786820ebc42f515981d2456403b5223a4460b1492b5283820a023a940c1ad01e201da93fc5110bce180a93ec635097e1a8284bc10b212e08fa377c25105711bb637680e30ddd49ee38c871f05b23cc493cc34905653f467e881e2a4ef092c14a826b0f621ee218fc31f24eb015405c5273977a067466352718b6a16e45a4526f809e0222905c107241547ee32891fa8f671de43d98268a4db152c2b3526b903e2104309507b807e41ea91fc24b247d49a630a85d90bfd499e2f381ec9ddb0fac7765265843203dc7b652639f7e1f2c8c45261875a0df292fc5610e4949760fe81f718d1496e2e5823ea4b30d0c19d8e3ca4af0b04701525586560dca929c1fd01d6029a928c73f079d0826010820907da07aa83dc1fd20f52f8e38f857c97c3153c2be4bdf97be2f8c24a8be0979b12545e6524f876a21b2054c31701511d8e3bb80a88a571d8c295524d87fa07b2925c0f3058a0cd44238f6d0ed6000c03b5249893a349a923c021002e0ffc201815ca48b093c7c04f9386763e4a84fc2c1213d464e39f91928fa31ec43e85243892e3012920c011090548fe15e9204a41f1ce4907523da32a194a91dcddb093a377291cc7ff1f123b747c6800902e93d962828343012601047b252378e3e1c642d65235845e22f2919c6910d1e48c6313864aa45f20343dc522d86823fda915cc2d043230a2914c00d0905318e6318d8503f631da631c1fd03ee318a913c78902e544762a7911ca2f713043504ba1843a45ea5cfcb9f175e2e740fc8bac973f2e7c5d081fb17a12e7e0fe81f7173d485e06a818f048e485a912c3a10c814366009800521b1) (ReplayFast.packedGroup 6 0x1cfc9834ff58d4e1b6417f420b88063fd402a80990c86082c894843d09d6465c06a80d901fe10049a7949d23a6181430e85cb1679082e200820a9e9f0e2c1c680328417527c8c086490c86100c7fa8055013252ac887845d269e5174a4e820b0e12410c30e8f4f0a32174c37b949306ae098a105d4af041a082aa57cff50e1152b621191169e9f1cfc39285a11e9e445aa4ec3912939517603580df28b952ae8c084031fea465ca54d4a10e113fd602a8ff4a94f295453885bd14c516762ce85910e494f7e9ef8606a94b0e0c8df54a382fe0722a50c0d701b21bdaa4fd1810806015418180d706a602f42768708a303190c2018099220e1a9c36b86d905fe008c8c093db816203928c0c2ff04be00c4016919d00aa40ec8cb846b01fe108c200918104264d3c1e391d327b61c6c0e985e90b961802a49d49929261bdc76a817d28b5524e06f8359292600caa4ec3930065526e285853ea9330d5c159420b8a3240aa103c2070416074aa4bc7450e961ca42078b06a497018c9255409a2020f1a9f5c51d0c254f869f593e128122d22a4acb090d8e2c1a9aad3551561524e0be83c4a9232b141ec8a3ea91f1cfc2ad83930e4952362a68f22a9173a5401981490af152262de8af4a90f4f94a42d46d26aa0f642de8a28a9070f44566548183020f12a3fc723078d51f69f283d127d34fa456d547b96562d5c2de8b82a8f31ca4576547795fa3a4c56f547581120b92a39c4290856373aa38c409130d1ff603287fca89b1d0439253df8abe17a259ed44d167a4f7aa37d46f07aa0f5c4ab546f92fa0f7450b546d945e0f64552546b8822103c5665469881e0f947de874aa8cf047c0908724a8cb08dc072546387060e045635461849e1f12a2fc40f25b9515e28e9456a8bb01a4a2dc4230789515e22885bd1ced4d3e9e6934ea8ab115459445b5a8ae51542e085b51635516627990df09723b3aa2bcb45132e16ec58b5455931216cc4cd4bc99ace2f2424e8d62a8a706142d654518542480aa27c72916c1513659e8974a8974bfc5605333a6662b12a22c43b091d115e22b9444a5eb1b0497a544987b62a92a19c72b28661d12396c72b0e5a2b727dcc72b0a9a3ee43a2544781b2181aa22c4551625510e2a5854d1689510629b852f01c950fe1ed89a6a87b1cec392928b8c624a2aa1dd3ab006550e622d857ca86f153c2be943580b611b40188288a8673edc2c347158e2a17729ebc5c3152d4f3e9e793d6a75f4ebc555543184de09ec019542f895a176aa16cac507a22bcaa15c73f1e5950a62ac914ca84f1aec3568a7ca84b4d9c558535da6ba2a6aa11d3511555498e199926290ff03ec37e833910fd5086399838110dd507e395854d1f721d2242dc3810e66216a89cd1390e9150761e88aea94e729cc35586b10d5a29d2a0dc3db1341506628885fea82f144c8f184d2a82b00c42b05413a7f24fba667c1e7199d50462228492a81f16b428a8602a81b0364302540b950244d453254098b862c5aa03c5591d45501639a8754a80715649a34f35895a3cd28e0d1c11039441688285daa803156439253ff906617729fec5bd1e2f3c5c77953fb88a214742de8f1724d94fe641b882124d92c663948b18a7ef144426653f588a23bca928c18124a14fce2579304a7e30074018846aa297189c8a553ef8a9617729f5d3eb27c14fb631682710c95485e05a9216a7d716fc2e08b1ea7d32b942de8ad0a7cf2da42a58b48a7cb2a5c55885bd15494f8e54b83db13114f361e893cca7c3269c4c485bd132d2ebe0d981b1175d4f7e1ec8956a7bb144430251b18132027c06980dd23614b3e9ef92cf27b949c69ef92cf132e49c45a253df96922c7c2d98b5aa7bb2d142db8b16a7b7061c1e253d9a20a3f0a9ebc97507ae2a1a9d6c577275a15f29eac54f268d4f4e06c85fe872f0e541cb8032a7a318b413153cf87a20f6c4be53cd87b2285a99ed33d09e94f2e07185fea7931c8c38d841907914f1e21e84cca78b0e543168724a787441474749e593ca1abc35886ab14b53df60308f7c94b3296435886ab14fd4f069e086af0d6229729e0ca7d0d7a2cfa7d9c73d1f654efe316862723ed4ef628b848aa7773b4c1434f1d8b623c7252ccb970d6e29f24f2c9e50d6a1adc52c4b878b0a29ee416883694e729ec35b86b314e529ee5c386bb14f54ee602880b8a76f08bc30753b586d20b929d9c2ab082e0f129d8c6af15354ebe1ed899ea75b05442ea53ab8e7a4ea63198724a74f014408080b8a7471c7c38d93a2a74b147430653a3855a19f28edc55123b54e86119894ca73f0f44522539d8e761c928edc577224a10f48ed539b935a171c5ae53998e7a4a329cbc55100b6015c2be5395871e0fda9c9c54b16b315245ac53918b7a11542b344cf8a0e133a9c7c6ad13f94e363568ab8a7171b1c3948744a6db0aa49b6538987b228ca267c535099d4e1e07f80b8a70b04e44bb5383803a3eea9c0c8570ca54dfe1c087310ebd4df631286c725e94c364228831104a1cac2a4930ca6f70e3c9bcc73d07954dde08a9264a6334c641d1537586e20da4072496f845e08a44b7536b87a22b9a59ad36b16694dce02980c0a3c711248f1536b8d5a4daa225c031003e112a9b8c10f06e54dbe28980e4a6db1cf495c4b35966a1aec35c8a58966b29cc35e8b34a6d71ac43578a568897)))) (q (q (ReplayFast.packedGroup 6 0x547e21183c8aa3b060ca6985acaa3752748c055198e7e4f3aa8bc09b013e40aaa8ac17d0795544e38d871d0259058e342816281fb22ac1ed88e8817b03f405e551196ce2cac2d98b56aa1f37fc2f45473a8e6391c2178dd8aa1b103c21854fb8e421c641e454f38c5a09c4a6ec2a104c5521e21183c6a8f319dc3925433802e00942354979881e25e20b1c40302c550062a8855503e5465e3169478a12705fc096444b871e50aa103c73f2801058e33f840102c6081c9a794dd08c213d4225909308c213dc38d871f0e46154499e870107fa1a8c8ce94089927054411c85cb042a47ac2bc41638cfe10040b185af290e2cf411c861d0a6a53720b1d34f2922081c64983fd28ba537429a9217167a51b411c861d0b9244aca19919728961afc0b18708a9bb4ec4a63c6bd25db4d6c54d4c93840e4d54a368c93289e53cc25684c127f2152c7e592ed22094fe69c48aaa9f974fe48504c93a78251b459e934f2922081c31494dd27620ff4a2e94c708963f2ca8685cd19263ce41ec835f152e2a6c2288e4e9e731af45154c939e7253eca3c8c85081e3be4649550d898e027ca7b927f029a0854a328fd72a09542e143950984a250aaa83c3872299541636c94e50e11540e36c86a29f9753747e550e7a9d24bea11dc47716cd058e29a84f30976130446a840107fa18a4a72870304761a8c873861d05fe0854303802d0b92058aa80c45f0aa615f2a7fc6d30d4553f63878748a9f71af457b53078e764c1aa63d4c9298d532e1ea8a44a66b1ac457750e7898218a435190e7068e4cd417f4dff813e532a649ce091c8e0c5c6544c85990a38cc64f83111c093216642830b062e324a642cc85061a37fa521c411081e290aa7cc40f07cd53dea4e91d0a9eb142c30254f3a20e1c0427950e7898218a438484e70c96439c0f954f181a6036c1b954ef868e0c0a8e8c55723a153a607194e8a9cb0d1c1a686a2a9bb18a41fe840129ba531c225870326d21a8c00e94e3868e0bfa7e5d4e529c63f2ca634f3980b63ce423554eda93e53ae1a58372a9d303641b940ef808603baa73c25306095396a648fcb29c71b5c97d9106a4e749cc0d38195179d53860918184a9bf14fc38454dda2d2536e31494cd8e061a8a873c02d21cd532e21e803289a31344315843d0c95531e88386291fea51e600e803126d13f2e22584ca84271a5c176420b8892132a103c40107fa081c10580991f964d3ca2e82130afa1c7c3258053280f15f48dc857f0e361c8c2aa8e950b9609449edc18707953f2e103820b1f96192c38f90938afa054459e4fcba69e5174103820b0132014c7e590930c52100ca6486a3050e112c36b86d928f24f6c2655093840e082c59e81510afa1c8c029934f28ba52449aa8207041619fc04c857d0afe1c6c2a785511d2a16bc1398251280e0f1c203909306961c2428d912b1fbd51e62a8857d0aee05449ef85d4a80f5284a6680bc840f0ff41034b599f3609568c0940684231d2478c9478840f10041038403207608442d78b3d047218740e9814d16b10846201820b207602649a7945d04220954325862b0c5a18a459e8213039205f401980b527810956105867f040e08442018053050e2d6431682550c3a2cf42e49447017a3e0c277425580a60a1c5ac8fcb29224d3c2f582550e4e513c35186bf28da465ea4b8883110a20b48cb94cb07b2531c5188a39145211dc8ca54cb95522a5c5db8abca98f0f641c18a310a9221aaa27d44b28671ac49d8540b94720f6455e53b1941e0f64520512b962a513a12ac25104aa014c76983c70bc644aa8cbcafb160e2edc57a512b89de527c05e4b598a6a44aa103c2070802521a103c401298e100c105903b01324d3ca2e8b590c52192c02994c9050e3f2ca4e802d04a21a8c36b86d9040e4f6ca654207898202f4a4f83c7079a465c38d873f040d2d669a7945d298e100c105867f20760264a05864b0e3e1c8438c862d167a5364a1993b116b202d41598355006605f41e454d9830250ac88b94d786aa0acaa19d03b29b1502e9a7945d298e100c33f903b0132014c143949d005a18b412894d729b647445acc5cd269e52449aa8b3d28da2d64a058407081e0f1457d949502d250caa6dd34f0e3615847968b3ca9af014c1438251005a4d3c81d94d71da61cfca6cc5cd167a081e10393dda7ba17a2a6bd34f26aa1c6c2ab83c707961734203818728175244a36944b281604bca6b81d3044644eaa6bc6b114c9502e358940aa9ab0d6437b54d38a2a1232a68cb0d08122bcaa67c33f1fc55336380941709dd532e05e80d90995532631491070d4e094c7fa54c78806082c018801f0c56192c20082869f370e1c8e84e4d833a3e6a1e6c3cd078930266048e4d0932394aa21d3f70bd12d66a218b58a98b510c5ac8b46a6ef025c2819376a763512ca6283d9276153163578a2a84170ff410554c3945228d428e8a2a841719fc10554c18e7a527439254bf9e9e1c92a5ec3d9145152ee21d91f6943f07242e94a199432102450f4a138822284aa5cd0b7039152de1828ff5220d52d655494b387b228c2a58c40f15f152be1e594ab824e1c92a4fc0d70845524e36b86d901c94f7e2c685951da5465e2e692510bad082e20180550416040405e84eb06e60d241a380e301be117404c86430c921004106934f293a098c01993df2303) (q (ReplayFast.packedGroup 6 0x31ae6358d7903f6337a0ecc5012385075e0eb81d91ebd318e0fd8c6c974f58cc4654ba598c657125d1cba52c6e2e8c1858ba6ac6f0c341888beaac6b036c20f563387b223a284cc0d3213158c604e809b08324e52b17c09f013a1a9ab16c54f0b8a16b2b15c1f9046958a62ba846eac4f1f7caae4ba5974a2fa418b8bfeac4b11cc85284f297c711845f1910ea7531cd49d45623805e1574b10c1eb0bd1587e22d84bd09e9587604e809f0f0d4b8623392e0ac3718b4139910eac33467493d86a2ac2f19f476886a09f8b3f1443147138e261902b0ac5e70bfd584e08a81768533092c1608298ac231dac03b47f58ff21fd2870c4ed21c1583e15c82e4ac1b14ecb0352d9969a4b645bc560b93d204ec4e65609827e2af2b03c23d0c39581639e83ceac0718bc35156018c5e57fe37086a2a3d319f48f483b70e4957f62c98ed0a3d30d548f455fb8892178c26955f9a8ce00caafbc3cb295e474c0c355f58aa215e4af9c1670bd1417600e905cabe3014406055ef88c215daa8dd51b006554b628c952cabdb146428890cea73352749cc55eb8952201493653398aa20e3c0f49338abd3153caf3c73f030216b2af2c5cb0afd1fde21b84b30fee116205ec049017908c61f185030d2e1f141188982abc746e42e280590aed3bfe77885491dfd5786209838507c923862a688e0abbf06040e755dd86e20acca7fc62f29fd576e29a84eeabb31b4c86755d7875e575262cc1fd03ee3162aeac341053551fe38d947eaba70b4c12883bd06aa0ac295fc505257d5746074807aab9f146437855cd86a60c1aae5c5090921318663081fb03ee31d2630cc6103fa360aae2d5c5187533866708c30ab93310466e81f919e1571e66a81f919d1571667581f919ad338666681f919c1570e61c8c31187614141258435092e3e423d9c697120102a602083170f6602a2ad5c03b2b552f3e01d8078836306640d681b1179d5706ae081af032e3552ae0d5c317893516ae081af1a89570e0cd8c0aab832fcc0cd8bc0a1970b1486555bf805611b2adec11902e956de31495b6ab77519c0ae55b98dca0bec35155b7a9ca4052adad18f05fd56ce28891f0ab63199c15955af888211b2ad6d18f1df134be10d8d2eab570b2c03b53c78a0e4f1aad2c01b2b4956a61c283e6a433069411192132431569e27f8505195d0a36323828cab4b00bc23655a3806200bc1cc8feeab43092c14b4e1f8766387aacfc109011d27ce4f98233128d56760848543207614f428384f4a0c703e4831559b99da006c7d5559984b20d3c1585597820e56561a4837aab27048c0c34ee380963b8aac8c105048d563e287844309255636875847d2b1700340098f80ab1349ec8cc864aa103126c840558782360622ac2c357056d560e0c081d0ab0313ec294428d80b60a32a84c3872a125362abfc5f92afb144426550e3a1c6194aabdce950aed55e627b8543097613d2abbc2e720d155d697d86d70d41221e42b8886a1e30e1487884090f3e1f7c1f3557380b637fa954c335255155c65c48b3f8d722cfaab7caed07a22af27b9c09b021a3dca809c0fb20253f9e02f8fe69183027404c832f118155b63368eb0aad70a1c1fc8ef8a1530ecc854556589fa160c8ff500f8212019c8075253820a1872903c09d069e0392869c501087211ea130c30305fe09843504e898246499a404d25321a621d23f2c69d240d1f76081850709d202ec00f84ca8ecf18a435146ffaaca239c48987dd2ad64be4035806907a20f6447888c907961c8cab685af0dfe24bc3b386ab12651d9e356868512451bfeaa8920f1236038406f80d500461bfc49986d52ab21a8417f85ff06da1304a6f46ffa41e23e4aa8806b00d20f144828523080e1bfc3f2906905ce1d4c35146ff8df22414036806b10121d9c35b88d90dfe1afc98f89271d121a1c22782790c951bfe03580670dfe1acc1ad892304f20b92aacc6d50d451f76473956b25f2246c035806900ce17340e881cf044604bc78283c50796101c1bf891300d6019c1ec890f119244f441387f10fba10c4aac83a2900b207c402556d80d2019c0e88f111d8555ae47383db115135160cb8d44aad303cc03d55678c5e43d2ab2c0e10c09558e3d292d6a5f3239cab192f901c2160430252f991ce244c39f92f8aac71ce497c55618a0a092c7c8555f895a1a827e1c1db1f8555761c183e6aab71a4c378555984ca0d6c17255578a92161270fc3b11c3d55560b281ceaaa704fc2b6555180d601a4390954f8e320f2aaa6c3830ebd552e06f806b00d20e1c1fc83c507961ce42115549903e3bc286fcbe30c95133e26790de8ec3092c3b09296882b087c20a4fdd87663f72990c69d264102a607680a8a3c3046c8f05165806245927b4c0611ed148e60309238aa8f0ebc94b55458ca245fc7c3829a9f2319447c891faaa87128c01e8078a1971ef43b78077000a0a5a7aec1971eba127476e88710022000c8654ba181262e82aa0c0b128b154fe02c8eef02bd54f6114952eaa770ffc9e746eb8e6a1bac3aa553982ae43e2a9bc05908d554d604280e4aa6704347d455318e9a1c2287cc5cb0af11b7636e90f8aa5f152c09c85691e123ca2a96c34d22dd54aea958b970d6a2cfaa95c6ab0d5e2d02a94c6a31d3e19f2a93c099013e13d2a92c09b013e17a2a91c473214a13baa90c183246d) (ReplayFast.packedGroup 6 0x5dc0078294941b0ecc0d0824b254e4a6c3e0880323fd173e1ad84d71886041403383570cce0b6c8ce82b3056e461c9638c33003a00a41c88c2f065e31040438fab061630a41648583141a3b2488544d78d7e173c7c38c29209630d4754818f248230c416d85cf0d7e3e1c614904b186a3aa40c792411862071c6208505020a279c61c849723fe1ffc7c48edd102e135c1d683b1186e0d5490444d780ce05dc0bc91530442026c61b8355201e039461f851109ae404a920c3390a0a59ec32883b305361ef43e08edd100649040bb504b8b9e141484882e318724b1c620849723fe1ffc4008f891dba3d4440b904b031e4a0c61883430ca20ecc14e800f02ed4a0e8488c3905c6041494183ad27054a0e08291e702f230ac061809b1ff614442859597187a30fc37c930ea0970b8c9414ea9820a49bc61c843520963aa4043965d187d412e082926f1872173c0268c2f209630c416d808ea0970af4b26865110023d448fe4f879886173c08281bb24de30e48258c3f20723aa4617808f00360b8c16d8ced186a30c467d83ad2c9a3e1c953504b8376412c9058c34ad033fec8ebcc312ca6570a825cc430a0a173c08281bb24de30e421a965f08f63e2440b86fd01f6412a2e7c1050b02173c61481bb23ae49bc21a8c388b9f160c2e78c41038e482c2858c352d0230fa8ebc1050376061c00d8ea9010e30fcb2e82e318693b162c085190b9e475c61445cf8b02160c62081c71d8a185c2ff91230b9d475e08281bb030e564c0c591d7003630ac1d6834d06b20d4c1ab8ea9010e30d461b8c33186230fc15d80fb049e3d4ab44c0f500f55a1e19b8c36ad0b0d5c072568384a20a2ab40cec5187210d4b2e92c6acbf127424d8495173a31047628c38acbb5974b2f8b9c90ff0c2c15e836290bb12744338fed10fe217461e5209a412022a9c1c2d72706022a3e6c33f05da1f34365567f8a2257eab3eced118753d8e0cc8f62acab144461e5245812a49122f2c05b0436086410b8c37185230ac28586150b2e01a404d81230c0a17fc8a187510bca0ee47699654ac230a6c42f8f6100025842b3dc2bd058a30bc5ce9679acee40e461f5677acea2e7475d81052c9d59d607d8343058a59ce24e92bea78f139c9e35671857a0c2c430566f8a0213f461e8c3f013e403ab36c4e7187159ae2f38ee6acd30eb42124819907a20627eecfdd1851599e1ac90ad885230da7fbcc2922be3fda744ce89185541fe26a907f186e087c1108c2b18523a262f38e8902460ff40f9507f8a22030c065875320aa535421186f90d261a741ef8529186642b440a485d89fa599c42e880b1f12204c23e90130866004c21a84d520fe30e2b33c3390dfa03ec27e86cb0d9e1a4c3a1966908fa3e2440b852d0c1249fcb33566988663b3c2f396679856087c10e8c3718520d541de8424a0ff144404f83390dfa13f4ad993f70bce1a4c61590b9043e085c10e8c2f186e30b461496671862194415e86cb20fe0a5ab33c0690dfa03ec1aa83bd01ca04145ce82cf2cbe3d14acc8c3290ff10e461e843518720044006843306721bf407d84fd00ca1e1406887831fd6206c3f6879b0f96135429686090d5e1b2c366864d0ca21d0c61895b324fe176461590b903c630bc1ef914718663a7c8ce8309057621fab32c2cb185d598e169901cacc330d4b2fc33901f60aec24e92bf18621bf427e82d5185e00ec03d87710ee61f4c40d83630d7a404ab2ec2bb05b60b846188c2f2ac2125424d8c3918823b14b275657acae062c0c285970036310424d849f187e3aa45ce565783aa595c5ce81bf0376310461684972cb730e48489659885e30d2b2bc06f093e126424e8c41187230fc0de85970a16185485b86050bfe006c0178125024e1d44392864308da139c2f456559fde00cab29cebd2ca30afc617564f885e30b2b26c651086a1414241466387d6100c77c465d8cc61972b25cf37246559262bc8f1102cd534607286dd0a161c22582cb05183a127473b4b05892a12646124aeb931a0f6c54d4a4f95d6102458245998822103c564458f8b32163c3924a479486291c2048a4ea8e3167c2d28f3092ff51c44bcc97912fd2efe5df8be5033a34fa5dfc1b3177d32e6a3594d08353067c0d481af197126664dc8998ac8f527488b4d2389ae348c26d8c3e89af138426b8c3ca09b03d4826930eac8b065c0bc56438432160c0bc564189fa182c24d852cac7f007c246563d822a3da2b1dc1810b9946ae07491aaac7301440b2558189ae4c3c34b8815101a12ca9c2c05902c94c3e26b958093cf013c04549cf887a11ba4e5cf6d2472004423d4947928e279c09d89ca93734c3c9c289ce927b26e449e55c9881e104456349b9846608a44dc493d92aa08bc49e5219aa2e039290ac12903d544162a591049f73076c7dc4b198e562c62909c6b914a1467e90992192429361e2348c8f88de10f42794c65845e3ca262dc54f273923de069824491cb58bc38f952491c7152c09c856891bb0ba404f8099013a026c0518c8f18b612bc0ed88f69167238c45988dd11ca12bc6324c79a33e5722632c09f0132026c63c96391b0e07f46325639813e026404d8c7919b1247e841891eac6f1184a935633830e0f22a8bc0dd2a2d57167af8936a387236c35d89249ebf1acc35589252c3a24c2671cc7103f635fa66fcce31995))) (q (ReplayFast.packedGroup 6 0x3b628bac33101ae08841da829d0f7a3b740bc9175031e02245ce56af85ce1b94b0155a18c9a3104198804f00b62e74617915f01ea129c5e7876b1ec25abc619834f18620b04ad056af985e1934173964518620d241538c35065e0c2c1658a08ad5b086410d96ab98520ef461b56a7877a0634a55c12529555916126833b05820a5a9dec10f187e13ec27e84ff187a30ec62184430b4e4ef27aacf5500f53fe60838b9d0076042c616810f187e039c06b8219032e5a9c6188ff909f613f4b548c3d18760acc15c958f05760eb42c080771eae59127fcc0e7020e2e740858c2d2d4e30c40cb82190076025406c80d71ff230ecb5582b305720aec1d6807711021dac19e8789186e05e41db83bf0b0250427fcc10b185a041c5ce81970432025402f810f187e039c06c849d1eba2f3c2c0876b0ee61db4423881b2cba0cfc61b8c4320aa1d4c37c8ff90c095aae01880d909195aa627d84fd187a30eca38958ead4f086419d8c96abbb063c0cb920b830a30a2813c3330616409c7df51f386aa00b409491f30e4a460439d82b8a3e7044c017802d02d2026c2c0835500d619c415c83ad2d4e482c0bb87931006427461d8ec920aa47ccaee8699186a30f421790d3185a597c8ae520b985206840cc819d188230b49058b9cad4f0edc1aa825907ea0c1c34d91d1230207cab52c7892d4a0eb41de8c29033a05e2b52c6671d214c761d683bd1e0f479c614477b87ea47ac036851522ae039c3bd8c35020e2e7478392d1992e30c2783ce9f06d656648ce873d076e19cc392477b87ea47ac28a91570ef630f476885e7263a16940f9869f1e0d1deeb5283f523d614548ab80e706a2018404b84fb0f0a20443bd8c4120be164c61c9161091610dc25980310d260c1a3bdc06107ea02740cd877b03ea45cc968837d003600bc31794c0ad4b018423994d3228230f40178c4122e6066c0fa877a9443128451052b58b020d0cb529039256a30bab52c7bd1dba0ecc0bc56a3801e0a5ab28c2bb021241dcb2856a1809a5942b4fc2bb1d76022c617801f2d3a0afc618569d8cda4514246569b893a4364b4cc64d0e061bd2b4bc067020e03927b1c3ad077a3d8c6145695885630dab48c49d093e30fcb45c61518815a163249682a50f043c61f80e701b230e48b0954309461dac3b987f310364a1c29385d90c1217fab3ec21b066e211a902cc35059e088c037811103a6063c07392812b5600d40028c2f0bca19249028c3104a20b54145565d812a0cf47c6565b80d2063c1d684f92d1e2e74b488c412d16597461d85010a0a596c61e8c431862027cb42565d830213e4248806903025a3cb4881d32cba30fc5ce86651886140c61e809f2cfa43541578c30ad235a3c5ce80c7019e13e40c0818f075a5a4461f84fd09f613fc61d8c3d188641c4ac78c390c9a19e4aa18c310ed60b1c7b0829aad235a3c5ce80c7019e13e40c08069031e4acc61d85010a0a30f462186152d22027c30285ff18621ce42f183bb06ae1c9407289930d3219c429c95cea5670eb483895cb091630e4326873d088a00f41dd8c31058e4acab3ec1812cfa5a4628d817d031e0eb4b488c372b2201a47e7915d2cb63102804c335067630d48048c32ad2714343a986150c095a460c0806909f214042828c3d1886027c3a98ec90c0a1854b45568f830206ecb478c3f2b2230dc1dc83c12d2230ec282966f06b2310ab48c4451d495a3e0c0965cad170604b4581d30212597461f568d9da230f2b45d15d2cbb13f427d84ff187630f462186652b1d596e06380cf09f2127c2808505187a310c04f80e506a60d346198c35049e0b1414a8f5500fd56462158c2c9f9f06f47e751519fde4542987c06b2b5601dc617803504a200f40198fef187149e60c781b31f9e3102905c1c70c2e5642840d65b2101450e10c8217185230ac0df85972b254206b2c80f9087213ec03381072122458490592790436086410b8c37185230ac0df809b18823b248408c43102e3e24869847d0b0219448a183bd186149e68488c39020e0b8c07c843900ca13ec04b927908fa3e2440b8f8d261e0cc47bd52798a3612b484884f122c2041c171864d1d76022c5108c2f003a0afc93c8c30ab630cc41998335067230cc6188c4304b20b6cad8565b892a596a9c1c1bf1881490661a9241186259d494d5241acbe30d407d82cb007601ec3b887d30ed61fe4920864d25064a6e28c8c42a50730d416580fb0672598437e919d06c60c2c61952419fda30f4289885d18854826082915d173a597c165803b2d11412eb2c8c2c9f57094416982b29f0f0b247c38c31034248248258331018a032c0678333066e0ce40bc8c33186e310c76e82590ede56ac5ce8fab187e126c8698481187a193434e85130572535420c92d4a4131ffc4018edd0ee6590c0bb8179185a000c06180770b9e2e72825cf87186206848258b9d01e6127cad5876b0f1205dc0bc8011019a11ea825c1a1209613f424d80fb08f600347b885cf1859412e61f8fab0a0a310c1ab966e9f5747fc61c82db1e6d3e1e0d083350766490412592a718864a6c3de87c11ec23b74401876b23ce590c0bb8179185630b400880030186088404d847b00ee30dcb2f8b9d06b23aa68078c3e941b173c6188105258e279c6208c39066a068416183b3141a30bc81c8c3f2aca1ffc4008edd1ea2) (q (ReplayFast.packedGroup 6 0xcfc34b82ed0f8e1db4166807aaca357545ce864d09fa03d40328651188614641a686f120aa1a4c61b9651200a0394619809b049e1f146155651868201a46148221192d575626b82e3185a42648408c3d0a223fecb4b8c31069a194462152b58a16042495a8c410c2a150c38396baa56b042428583f31876019c81c8c2f1f0e30d41719091213230e40728ffb086a125c1a68c3118865944ab05239a47211ea1f9c3f3003e1e34b5d43f3a9a60fcc8f7c66d18611dee19883392d990fce28a848b0b4e30a42cf858129a6193426b8c2d00ce4ad461f95d501ea197c3328ed918860d0c5d0887f0ef630ac61b82bb2d42026c1f98129011653040f980d723dd5b36b4b8c348ef7534c3268515091616042d38c2904324a6461b80f5248a2e84619877b1855575695a8c3f09fe5b3294cc3b52532575295ac5150916169c95a96cda50a310ab65cf5123b94ad626b8c2d1852086495a40f581ea03e4b5f56c9858e1d62b63cebd185d5b167c38b9cad87310c61e844325095b0618d8fd48e0b1c142a140f381ee03ccb5fcc2d09ae2e72b5ecc391d6630eab5dc4d720955ae62488c3aad6f19b415956b5833230b2b59c03b185d5ac62828c42ad2b14142818c3b2bfa30f2acbd59718595a4e3b58789217959de1d88c36ace310b461b55fb86360ddaacdd1810915565e2168c3482e341c461c406f84b230cc04a8251185e0a8c614959706aa0924326806f2b36310c28296712bf630f40b88c3f22ba043c6168c3505962202afdc0d9055a096412d83550c6657ec9d48424abf71a8cafd5671985e30a4124802900460074072850b0a2230fc61e81712b63022c5ce41718872019401d8fed0eca1fec0b8875aab37199c12c8c3304a230bc2c080310052008c9638c3b0b06310428c8ec90ea63fe48c196930221565e12c8c3304a230bc0148023067e310c9558ec8a58f145c24952ab867e310c1998c350cce3fe2908c4d723ff30b48b1c3bd2d2941b61668c2e91a30aec28d82db05b20b543338b9d186a30bc01d906d1876127427e96890ed61f0c3fc87f311a24904b2748d1986a0d5c3788693228e30cc74892ab075a30f421c90d3096e17644688c2922ab0ef485648d18b0230d403588d11882481c2ff8617022141b601d86670a36145c758906d18721a4c25196890ed61f0c3f9914718664aac61e8d2309f610dc259506d86ae145c3784fbf85b65a727c3c4d72c9d3aa67558c3705760afc1649099186230d41aa8ea91e0f0d5408384d7185a42640339081187a565c1b985111ffd3b163de87bb1dba3e3475dc00902e53aae26b9590941b0ec461448d18b063e1a3d8ca0d1d55173e1a6969689af04144688c3b09ae1ec46218c370b9e30d41718a15869a3f32468c10511a230c416d969d141b007c04548d19d7630dc4688ebb186e0a3c08292c713ce023c0458c411872063c0dd801f2d4230a41e29285076a08846218a15094230fc95a8ea48b9f135c6218f07188223442e784fd187e1c0476045cf820a279c61c85cf1862135c62195b11d8a47fc506880118523d447df4f0791a24b1a3d8c4d718863c1c61885190f613efeacd81bb075a458c9538c2e9e0f041478382db01153c1e16d801d06aa0acc33686671876135c6214ee1a0da05e275dc5150f61282e2398c3c9413123421d8c3891a30b8c2148c348f63041475d8c2f04960a3c033915718660cec3d882bb05c630d41978ee106160a543dc87bd1f2a3b747df83df141230ec26b8c4306b259bc0728ec501360064b1a88d1185602240c08f069413019c082915718663aec61787b105c630d419d824b05760a3c77082950f723e548a3869320e6310c34b8c3d1da21604239864d0b4e30a4b38966b18551ec6033810522ae30cc19d8ebb185e092c147808f258e279c04581bb188230e400c801f006a30a407292c907660afc1ac8c35065e0a54621830b0f72570c50487b1091609a42bd8455141541ce1ac92850a2e00ac0724ee1875a041461883b3185233b40dd907281f7193407d8c3f069e30cc1a48c3506ae310c030833101c6035c8c4965d107a3e2477086cf0da21be434b8c3d0cda30ec24184352cda1502770c0e30e86181430c8e01885a30b207dc34f186602541a48c3506ae310c030833101c603ec27f86fd0f0a1df43f687970d961b3c34b8743187a181c2ec85e71856454c0f0c3e303c505d662186fd09fe03ec326833101c616040f08c2900c2088443f8c31069e19cc6199189107a1b2c34b8c3d22aa164c0ba487f844201841da887f1f1a3e743dd800f053921fe004800b242114ae37e80fb06620d541a88c31186659dcb3d8c2f1f263b8443f41e1890e41920bac48705ce51ec62185810c9a025419880d70b4e17ac2f38c291856018410e96af186a05d4a4d93f7187e1a4c37e80fb1c0105d632685e718565abc61a821d22a644942ec8c41012a0cc426a852b187e4f840c7926502ea30b43c5879703c207d484456af86620d241a58c31186e093c1da96708a57087403086fd01f64c0429585c3174159c614e878f23cd4c0637e9300a8f7310c2828503187630f42c98c412c06164c77391150bd617e4a3d86c9164e2dfc2de8b52a2eb30a410e8c2b0c9a16041278c4122ea30dc1a58c3506b2310c39d80e301be036c2d684872d5e59ac61e86972ce230bc76980330252) (ReplayFast.packedGroup 6 0xb421c8993240230cc12782eb0d621f124c9c0630d2612dc2ec8ee70e4a1a6c4c94ee78e9a16a43034bcf80c61a4c34e8993a8c230ca3e4cacb187613f461f87c90a0230f23e4c7c90a7214ec9fb89930daa1c942d486049597169c96347eb882a1b240918c2b043e0b5c61880630126049c09280c501a21fac27e84fb187630f42d3866f2b1d1fae20a81231856087c04980c505ae30c403186c901a2009c01084f901ca30fc8ae90152b2d1f2637886f50d321e063a687248d93008401380e701ea03942868c3e882b008401386731886048c615821f05ae30c40318093018a105436487831f1a3d447c487c90b02169c61d86510906004c3c047c985ae30c403181231856024c062821f0d921e0c7a8802f091e30ec32883af24ae4a9cb3d82c7185e30d43decebd17391b2609281230a0a140c61d8c3d1dd6563a20acc4305ae30c40318123005e1934364873b0e6a1cf420a87bd09fe141461f8ea518751ef6349864d188630ac10f8093018a1e0c068883d0f361b44af6821f0226181c2ec840f03c510560918c2b05ae30c409280c5005a480461983af08291b2662181231856087c16b8c3100c6024c0938125018a044c017802d0e4a18bc9008c33049e0f8c36482ef0d2e30f43de80d10f36078c2ec8ece8f7b0494091802f09fe141461f8c3b1dd63a92364c093018a044c3e48f950f361df40f185050a06176461d8ee71879105610f840700c6024c17383e323ba0fdc56587bd0f761fac7c686c908290b5e5e7817d077a30dc16b82a9085210ac61a909718590b5e010802705ae19ce07380f52dca039216bc02d05660aec3398c3b024630ac5e783bd186e087c04980c52b2230fc27e8429085630d4616919905ae597c6178b9d00763f9aac8cbcf077a30dc3398c3b005a0accb748c430042009ca999590add3008401396e1187e5b9407296e7a2ba043c82556e58a1630fab70c2db173a5a1e16c96608ce72f3c092812707861c940c1802f0ce6123a5e7c127024a00b415c8bcf187619ee339867b0e492f3e0938125005a0ae43388c4305625a1cb6e8b9d0a1630fc5e79660adbb135c171904aad0f00b415896e1004e008407280e7024e049401682b90ce2310c282806505620aec0918c2b01260314b4396dd1e8600ecb71c2d5185d5b76013802101ca085c616915d22de5982b43c18f03161dee39d86610e490316198877b188600b4b6e80c50cce0ae2828c17302f616042c186051882185cb5a40c58ef6310cb6e866707260eb43bd8c4320a25b740628331005a0acc15d82d9186a0ccc19b8c33186e1a6c1de83bf0e4a30a40958c2b2d0e5b8616d8b9cad0f06747f2803b230e30ba3bdd0512dba0cc401686bf067230d43bd90cf2b370b64159477b867230d4b6e8331005a1dec5e7c2d905611dee828833f18661a7c19c8c35068a30dc3bd8c3b2dba033c06580c50662044c01683ad07260ef41df87251852157c0958c2b2b3619341548bcf173a592c7838c3e979f0674866817318723b7475392930ede30fc617849d179d566e159919905760b5c6178b9d007606747f2477ba0a25b74b438c3d2302310c1a2877b186d4606017802d22b619e434c839323011dee013833100425a1c61e850f01ca4144b6e802f003600b419f83390ef630cc61a869f2592566c15c82b10cf60dac17f930907f25a9c0e493ceab375a1c61e850f20a20cfc619869f005e0e4cacd5687a0a25b74256968707265b8461b83bd2dc6310c19c8c3524f61a82b71cc29005e19e4963855b23e604b2b70c39320a25b740178345067a310c61986790d3646068c092c6adb70fd461550178042009c0849016ad0f12b482896dd066200b415c915b219d4146b6e905118860cfc61992d5068a5b6a828c5192dba0cc40108027005a0394828830718660ccc61a866728f31bc41b882b2a0a3009c198802101ca5b74017801b005a0e5c828867105721bc415986f706e21064b438c348ce319c4a3c5051805e009c010801b072e5b742af812b0ab64144b6fc3fb1dee0fdab6ecc3106820cec61b8c3307d630c41a08c37067630cc1a18c430ea64402b6dc3eb186d5b66a388031091d5b5e34b8c32a7470e449d193aaada713fc2828503187e30ec61e809f10e55b466168169043242f40b981c9186e0eb420f83f9279d0046110876d00c203d4b2e8c330ed61fe40048011108e0d0419b8c31186a5b445ce96d305b24672b6ac42b021630b2b69c64d0cf2219c61d56d185ae199c8ce56c181ea550c61c8fef00f212742538c3b188249ec336858f091d570e110806101ea00040038003007605cc61787931ede4664401864d10ce30ec33c8c4324f313fc1a28f8c9ea7018c12780f5058e0ebc7a98f4718561eecb2e821b044230b461481231f9e49e482d8c40aad30d1cb605143858a55a23c6c517069a5a5c00c878c9d7730c461d824b23f61ef476e87bb0a0a0d0c0c7806309ae30b495a8c3f01ea570c62081bf228630a47c683b31d75570e07a8c311876092c8fd87c11036135c61695c32c821bf48488c34ac970b8c81c87072c953ea61a68fa8ad9f03c40d78078ad9b1f047b088030ed611f4003807cad4306f47bb5651a3d647a2109c33f04250dde07a864d2baa2e7424e965118620d2416c9199233a47541598377185e30cc28c851104920c2401d8c43187a))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc03083f318761e6461f84fd01a23b7408983ad263a3d8c7b48583185a063c620810b0c2e091a3ccc6d106aa0b647ed46738042009c33946d180c60754a89802d0da203cc3cc46d180c60754a89802d0da21e6661a82d91f760e4c1e446d180c630a43268c370cce310c3cc806107e630ec282821d018a024c3c1883d0f3a30cc0ef83df25aa1a4c20786d083bf0fcc61d80631852024c10e8113018a3e742c18c411ed2063c030877d0f2e10b40ef8c2d03ea40b23cec3f31876018c6148093043a044c0628f9d0b0631047b4818f00c21df43cb908703ea10b48168c2c87e71e741f991eea02f0d2c1a88c35186603cc162924487e7018c61483b307e540061638c309f5330dc8ab8c329ef7018c6148021004e3dea3cec02f0f3a12327bdd085021e30dc7fd83b518613b9e37c86fd20aa310a5e7c03d01ea41342948c3d09aa477a3e4c3f518651e761f983ad00c630a401680e305721e3e1d98c3087e714540318c29018a00bc00d848b091a160432683f3187e1e3c5ce84d7202e0424616808b0112086415d82a7031e3b84618478f805e122c2c9878f186a03cc017848d0c9a122c03180c522be1f2476e90cb23dd1e3e1f98c3f005e12342458021004e1e3c0878fa9200a51ea1f9c02f091a193424580631852031407a859318820fcc5ce8bcf0f92457c2538c350f223b743ce8f510ede30c403c800505390fce26b83f3033630b25e7c02f0916164c6208063018a1f243c88edd22be3d44253876f159628346184acb81e6550c439d56d18711e76013802d0f1e0d247fd88732da61e7461f4a09941201ea506c2c52286282600282948f93018c61481130b02164c8af81768f1f018c6148113005e1f241a4834b068e30c461b8c33091612342c0864d23b21e3c8ee47c980c630a40628113005e008401380e52d2e039c0858b9d185a065c10c8f69012630ac094812b1db11e7627d8c43187a19e48c094788f33018c506466f8cca310a16bc3570cf2078615c8493075a16048f341238f3a1f2c3cc87bb049e0ed4175835f0529018e01782d7188628240318acb1875018e0f082d718860d3461a835718620b0c1ac8c3706a630cc84781e105ae310c1ab8c3100c6048c6158359186e0d4c61983e3049e0d3461a80f30cde038c04980c5022600bc3dc87bb1f2a1e5c7c682ef03c6140434987c894130b5c6218127024a197216bc1e105ae30d41a58347069230dc6198c3114121ee45e7864d075e47725e7ca090f72078416b8c35069230c41a58c37068e30cc5e78c3b075e21da5e7c1e101c640c2504c1231856078416b8c35069630dc1a38c3307c60d24618824f0cde038c0628113005e3e543cb82ef03c61a4c34b87c98bb2134c61e42d783c20b5c618835521590b5e0f080d700360b5c15d82c52b611f160798651247e59e46174415a0023f9c326803d14110b5e017841509fe141461f82d71875105603180f30cde07840918c2b0126049c09280c5005e1e0c7a88415186e19bc0918c2b01260784071802f20ca30ec3289256882b038c1a88c33049e47ec20a8c3a8cdf078407180d7024630ac0938125018a00bc01080270186085c10f8c2d186e3b2426b92c906aa310c5ce8c3518620b1420a8c3b257e59d424f8c3f2d42310220ac5a70cd2124a0f0c02f082a07848328c3a85af169c75241e18cde310c3e280270042105407280e703c230dc16b8c31024630ac06286510a0a1f2461682171ef51f2607384d722ba1d3eb2f92bf173919be3e280270042105407280e703c230dc16b8c3100c6048c6158093024e0494062802f1dce480434992c7187a19bc3a787c90e4a1a6c2128c33075a060c1278f470f721eec7ca880d1f1a0bbc0ee8bce8e9f07843a78c368cdf049409381e1186e48049638c3d0c9a19bc84b8c3aa58f1a643a78724a4033b9c20a81e1186e049c092865d29a9425e3e280270042105407280e703c230dc16b8c31024630ac06285011ef6085c61684d722ba597c3ac8b9c9ef7024c42f958d075a595a773c1e10ea630da5e7c6930c5e12dc963843918751f1620a8127024a00bc3e28ed918751f16013841505ae30c43e28c432cf630d4b4b89928f8b0494093841505ae30c432e81e1186e1d4c37a8703058630d23a7c74f0782109220ac2d71862105428a8c3b0f8a4a6a4c9c2c71739105620a879b8a2a30ea20ac50b187e0b5c6188993082a30cc94d824f003647ec32887c110061e6c21c9654932703d4b7247ebac9630d23e2d67b186a0b1cb298b9c882b13e416b8c31024630ac0628415042e30b428c85150a16135c6218c3b187e2e74328965f2d91105627c80d903c230dc16b8c3100c6048c6158093018a006c3c18f8d1ea220f47c48519188610542878507187630fc328879b002647ec15d967b186a1f143498f7b0d951f1601683eb060d1e6e27c80d908fa219c24d8b9d2706022220ac1231856024c06284f905ae30c4031851918863e347c480d903c230dc00d8c3d0a2a142c61d8c3f0ca210e47f6847d173a595c0be808883c3105428c8415024e049432e8027004203943f5879b082a1b240918c2b043e0b5c6188127024a044c017802d0f921f1461e8bcf24023b3c61985d903c11f160178415159630ec36481231856024c062821f05ae30c40318125024e009c01080e50f921e1440887830f96) (q (ReplayFast.packedGroup 6 0x30a403080c50226008432881771f1a3da442f8f890f76063cb3d829d186a004c125902308fa30bc61f849d05ba2e720bbc3f31876034461886510d7e048c615802f0042009c04a8097125230cc61e85110bce134c07294470d3e4c7a07dc0d11862048c61583f3187600bc07180fb012a025c6198c3d06a6179c2698c430c0e1a7c328931f125103ee07d8c3501ae0344618806318520184062811300363e347b487bb031e05dc621835318663d1c15d82c5010e2e720bbc3f318760314328967b053503ee0688c3107e630ec0318c2900c203141a68347188630cc32880951e964772068c3f31876018c6148061018a0344071834f06aa0d241ab8c33186e30d46218095044203cc3c2881104821dfc61680fb0b02160c2ff8617188103ee0bb8063185203441a48c3501e60d5461b8221024630ac09581290ef603ea3bfc0d1069230d41aa96708ea3063c258c08d173905de0688349186a0d5461b81771c0109060918c2b07e630ec2ec85e710f630f20bbc0d1069e30cc04a80c5069230d40798063185201841aa8c3704421e1440883571886038c0918c2b07e630ec0bb85810b06310430b87990bfe30f42ec887a82ef135c5ce80d1069230d4079806318520d5461b8221069e30cc04a83571886038c06b812318560fcc61d80c5022600b47ce8f6d075a063c8af82b50482185cb3081e51dae30fa068c123185604ac0948063185203140898021004e00b433980d102ee310c33881e30a320ae407283ad1f3a088461b875323e61f14a23417781a212c433983f31876018c6148113005a1dfc5ce849d0ea2193424087ff10063b743b9879705620eb40ce81768f2f0fcc61d849d00c630a415d8765833a01fa3a8c77f173a0fcc61d802d0f790346258812318560fcc61d80631852031401685810b0631043a8816d01a2310c3bf8b9d032e30b430b8799187a1d94b70864d056503460318c290ea205b40b78673024630ac095812907e630ec03080c5022600b433881e30a320ae40688edd20a21d4c39c83c88ea31d445ce877f824630ac095802f00360084013802d05b60ac4159866129811d461f98c3b00c630a42c18c410b0212c4339812318560314089802d0f2e1dfc10c8221185a30dc30b879d0ea218043e2c1e908451d4662184b1024630ac095812907e630ec01687510e4a19843ded68705651e7628c875323051e6628896148f2f0fcc61d849d024630ac0178097000230f403c85110bce132c3b985ff09aa206c30485268eff01847b487850efe0eb440180070572193443344b18ce6048c61583f31876018c6148061018a044c0178021004e00b461f90d50a1630b4072821902122e740cb87970b02160c62086150bfe17642f38c3d012e10e43be877f101a00f401d84b1187230bc26a90b88f2f048c61583f31876018c61480c502263db43fe8097093230f461c85e71d4d078e0918c2b005e00b404a80971866078c61e46d183323db2364c6512cf6077a0f1c5130d3a0c1c0f484d283bf43acac584828247077c61b80270d9230d409180210f3a03943cc8c430da230c403183f3187630a43a981e309fa59bc8ae8b9d185a59a443641e38f32310c0ef8c370ea6009c3648c3502460084079879d01ca018c614821d0126075403080c5022600bc00d877d0f2e1ef41d6842707be0e5c0f1812d0bb2156ca2347bd8d9230d4079902c83bf1b2461a86d11862018c61483b503bd1b263cc8c430da230c40318c29043a0314013834d0d921e74b4b8c9717391e763cc929a83bf048c079879918861b4461880631852087404983f318760184062802d0f7a1df443c879d03be20342c0858318660f7c6208519060e1a4c34e8c3d087212dc2ec85ff0c2e38023dec3f31876018c6148021004e13e427e80e5187e04248ae8b9d249e30b2091c0f30f32310c3688c3100c60754a898c29043a0fcc61d80c5022600bc071835906a630dc61983b507c6048c3ce81e30a0213f42ec8c3d187e134c37486071f4e156c7d047998da230c40318c29043a024c1f98c3b018a194428287bd10ee30d407987c50f322e741da9017186d21de3de80e307e630ec3688c310ca2018c614821d02260d1c1a58c33186e5abc1f183b50b02160c43b879918821ee407a8797187e49a40f147bd8ce6018c61486d118620ecc3ccc3f3187614140318c29043a031404980610f0a200c3c18f510da230c432881131ed2217c14e967b0026092c61a847d185e01d43de46d1805a1b443cc80f3186a0d24acd47998f32018c6148f63069e0d541a48c33186e30d41d8879c9ec73d8c621809300c630a410e80c503aa1b443cc83f31876044c01682b905660eb41c996e11f3a04b461f85810b06157c620850b206318542ff4f638126018c614821d018a01840ea86d10f32034476e951307e630ec089802d06ae0ae41d683930a3241443a983c88f330fcc61d8021004e141427e8c43187e0d5ca99901520951b460ea83f31876018c0108027005a1b441aa86730f3230d47b182b1075a0e4c096855f0ab640b427c850501ca310c3a99446a05b018c614821d012603140898f690eba0664b5f4f638f3230d436883550ce6018c614821d01260fcc61d8061018a199c62196dd0a0a0b545ce8847185e1dac0ce95aa8f3300b43cc82d91f751e6604980631852087406286d106aa) (ReplayFast.packedGroup 6 0x450462084a701ea00c4219843b088630e461e84fb00f60aec8ce94991866310c37e958080f710ec61c803d088630f48a08c41094e145407a807b209a1bf4621835707e51a7e1668c2f0cce4662339c10b185a06b433982d9256d19ce8cc8c2f0076042c616810f187e017c07380d72d5a0b3403b82d90eda0acc8ce96a9186659747fc96aa8cc700ec07396cf00f630b4165810b186914ae03185810b0630a41de818c89630b1419a80f300c61db43dd807f141a063c8af83ad030911e661c803d094e0b14773904d1415109e61482211fed0fce3b9881b0ed61fcc27d8eb11872458401e904d086e404c25986f92ab6310a16ec49f094a5af2148c6290c9507ce01d833901e64afc03d8c310ed601ac3e18339228e4afc61992071861048e1ab866723a90316062812282f70ecc43641238a36048c8ae904a824730d4380850d03e6599c0bd80e5013a30cc1488c310cce048c378429185863104b3380f30e02143416e8f610ed610bc61684d705210b767c98f470c9a0ecc3788c2902464232148cb9d036601fc252849f187230ec120c43b250907ce380850d0a8630d430d964e82ef3f745ce40c58e02143408781770c9a592c3338665173a30c461d85410a865a2c163849f0366031461c84e7187a140421c847d2d9a200c7c98773186601f4ab496b2818b00f421a81b3058e3fc403e8c290ed601a43fc80c5018611f20bbc50d021e1c040bb86150a85078e16c91d482ef05dc0bdc06700d22e740e7915f115105de38090c5018a048eb0e868681a30d2415883bd185206740688c3b056619343338c432da6433407a80fb9fb630fa068c3492d6d031e331917280eb07cc6154071973a031c06680cf00ea030c03880c5869a4052061c06300520064015809f187a140461d866523ed01d603592d080e330b461a9671185a2e740618c3109f201c40b48753018a1814952807524fe30f42808c3b0b2631040e5912527c101d627c87530c0a16040388197018e018c8a98c2b00ea0f7c43884271dba0edc1df876f059e4c3a062d0ef0cce4152061c0c7019a033c64b40758ea6033427c8605254a16042ec8fd110e101c61ab83591862493c61b4063804e0084017806318520fcc61d8123185604a4095807109f2141428084fd188630f461f85e709a6132c34c87250e9a3ab493f8c2d0c2a51046208357069a0d640cd8c31186a30dc95a924f173901c60918c2b00c630a406281130042009c03880750186310c0f1851901ca034461f915d204604246168c35173a065c93240d180ea030c62181e30ce601c40318c29018a044c0688c2d04321b42068c0fb00ea030c62181e30ce601c40688c3107e630ec0318c2900c20314010802709ae54b4b2f8b9d186a415c0bb880110063d443b98a0d02d601fa0bbc3f318760344618965f004e00840618c432a5a30d407d84d7173a4aa4326806318520314030807100ea19cc0f190570a32048c615802f21a611ec61e80130bce41fc26540fb8186310c0688c310042009c15d80fb185a135ca968b9d058a30d207dc0750186310c0f1867300e20fcc61d806318520314089801b04323d743a88f6c818701d43398071024630ac1f98c3b00c630a406281130036008401380c3186a408c61f80fb057605dc61682191eba2e74b4b81070a22021c61e818f012e3db20bbc0fb057601d401081231856030c61a9023187e01c40688c31018a0fcc61d8651004e135c8b7810b2cbe2e7428894e906f6419c1608c3d0df22004617883d06365b5c36540fb80ea00840918c2b018630d48118c3f07e630ec0688c310ca219cc0388063185203140ef8219185a135c3a740c387e630ec0688c310ca201d4339807100c630a40628021004e59ec0ef8219185a135c86a8b9d2cea30fa03ac07101a230c41f98c3b00c630a40628075018603ec621865110fe30dc1a58351186a30ccb3d852b1f2630fc3e0880322fe593461e8ea71871030e071807101a230c41f98c3b00c630a408980c301ea03cc61f8c351ef60d341a3817b188630cc3c886512d9503ee03880d11862018c61480c502260d641a98c37186608841da900c80eb01c40688c31024630ac0318c29018a044c2f38c3d012e01d407d8c4306b230dc1108ff281f701d40918c2b0bce30f42ec807101a230c41f98c3b00c630a4062865110fe401c61b869706a230ca03ac0e300e2018c6148113018603d40798c3f186a3dec1a6834702f6310c619878b101a0902038c0d118620fcc61d8063185216042c18c4100e203d40798673187e30d407186151ef60d341a385ff188630cc32891dd245e0902038c3f31876018c6148583188216040688c31024630ac0628021004e01c410c8221185a30dc26b879d173a310c03a90d5187e597c16392be80eb185c06b80e30bfe0794122407180c630a40688c31076601c461b83f31876018c614858318821604062811301f605dc62181e30f3a5ad47b4407187e630ec0318c290b0203446188061018a044c1da80fb02ee310c0f18f8d0efa3da43b687bb031e01d423b847900e24a5c50482dd185d01c60c780d11862018c61480610226006c15d82910eb601c4258407580c630a406281131ed2063c0308f8d0f763e240688c3107e630ec42f829d0026092c23e8c2f00ea0b767748b9c82ef03ec0688c31024630ac1f98c3b00c6))) (q (ReplayFast.packedGroup 6 0x598419c86fd03c20b3c079834f173a0ddc01a8007007a00ec4338c39185e200432482510fa60a24184836283c30d3c5ce876b0ff2217207dc0f5187603c41ad834f173a461c617803b05960ddc3b887d3250603ec94d91d481f703d461d80f106b6461c617834f173a0b2c01d83770ee21f4c9418c4301e6234437c812301f630ca091c333061503ee03580f106b60d3c5ce92072cb2490461640f5869e2e74336807a81e330d407880f518620d2433681e081eb0d3c5ce82c7024630fc61a80f100da03ec1a78b9d01ea30bc1898c331f261ee47b08f950ed60dec1758c3d013e03941a6834b188630dc27f8f5285d703d46178313186630d407d8f930f723e547b0876b06f60bac0918c3f01e201b41a78b9d095a13ec7a98c3706960394462865f0cca1aa46218697118d0dee12782eb186a03c4071850f0a2e30f46218fd304250c4e1758123187e30d4078806d069e2e7480287bd2526143c37c8c39187a00f4251904c81eb048c61f8c3501e201b407d834f01ea2e72175c123187e30d4078806d01f60d3c5ce82bb05be0b646178c3101eb03d43b58f612c8a47f46198c430a2e401207ac34f173a00ec07a80632d123f64253818f033a124c6204123986a03c403680fb069e2e7406287070a1245ac62190050a8630cc19f81231862093c17582bb05be0a5c61787b91ec200ec7ca876b250230b430d8c41036601f42528c3909ce30f4189821285d703c42848123186201b48028c33049e1c1c0628c4301f60dec1ba834b061230dc23e87b91f2a084c1758c3d185611ccb01966a88fb0d3c3e28b9c82470b641a4866d23a903c6091870701e230c416c959481e3048c383868b18760d3c5ce80f1187a0d1c61c849918761a2c091870701e230f41a38c39086a031462187970f650d1e273854081e330ec09180c518861414383868b01f60d3c5ce84390ef603c461687b108fa1fec3d98f9505760dec1ba8347061230cc12782128f6714147c89561049e30bcab48c328f630d3c5ce849f0a86186c620477b82460314621834318761414383868b01f60d3c5ce87970eb25a442a141238d1630ec07d834f173a30fc07a849d09fa1ed461e8fed1f12205c0918c33013a3fec618877b0df21c0c2948c4322c20d0c3d89293058230ba091c2e70f6a30f461d834f173a30fc24e868b0f9a30c416c927b02463fec35487b318851f3607d834f173a3fb44008f510f8b0b1c7c947b5987630fc27e834f173a127407a868b01f6027c7fd8c310f6a1dec3e28c328ef703ec1a78b9d068e40141bc837b00d20c6c15d8c29185e0ecc3bd47c586765b223dec3472bf51ed6345809f1ff630c461f8c3b069e2e743818c4306860b1c3d8c34f173a03d4b394797869e264a345c0fb18761a2ca74830901f61a2c27c80e3142a0dec62186f9063a0c9c6198c2f049a1f3434b96548d17038c07080dd069e2e7415d82df05b230bc618803b0a32310c8fe8f610ed60ddc80a8c3e86ef1274b4440fb81f630c43458c3b0ca2310c062870306ee30fa345c64d0d1630fc8b58eb308e613d2345c5150d151e3628d84a31a46413421b96890d821dac3f984b28d170d3c5ce868b05be30bc01d80fb18620aec3268eb11872128cb44876b1ec2551c61b834b0ef9124e2498c288d1703ec618864d142a310c3288c3b08e61a2c61f916b1d6613d2345c68b068e0c741b94785abba30b2345c0f5142a310c07d8c310ca230ec3268473187a0d3c5ce8c330d16464461c468b8d2e146c281803d0946348c21b87f72b0218ec345477f8f6a1dc23bec06d01ca00ac24640fb85b20d2407d864d05b24674619877f18860d248ea877d18760d3c5ce927b093a14443538c3d0d2e0d3c5ce9199185e0b641668a268eff0b641a48fcc8efb0d240f0477b853200ec7aa475b831e06123a8cf3105651d3eb538c368de3169c614430b86160d8a2e7c08b228a58fa26bc1090f61124e2cd8186869f135c616834f05c65962006c4fd0432066c24d8583092600344e544938336126c249434fad76135c61690990e9e30fc07a86f11852086403081070b9e310c27f8ebd0116023c0cc8c2f003e0d3c61d969d18620ecc1a18ec5254d0d3e3a78c3f08ea0d3c7548eba8b9f1d3c61f84d7185a1e342e78c3b210230f23a7c6f11852135c616819925691bc626b8c2d0e9e1d447c38c3505c6424408390990de2173c62185970a22169c62096812d8d1bc63a884d7185a30f48408c3b0b361bc462045cf8a26173a3a8c063031a061c3ad8c3f09ae1d4461d8c2d210230f43bd8f87186a484461890911872041c04f80f52d1e575428883f32ca65a5c19890ea8ef730b410b8e888eb71d44031818d037e310426b8c2d2cb203146219039185e424490891d68ea306fc62084d7185a3b44378874f987e10bc3f546f1987a146c7c38c3505c642440838c3909e24584b4f8a208da307ac61544938432160c91c43f389fa1254824434f85b63e1c61a8eab1e0e30da0f1cc3b1862146462196752d89078616c96d92d6d01ee28a807b069219cc0f1407ba2823104253851500be30d403d84930b02169ca388c2922be2b2c3b587730eda1e2440d83f305760d3c15c81e1075a30ac0bc80cd044230dc7738bcf10e50d3e07a8355069e0d5c61b8c331886088404a927887e70ad415983ad06aa05e41108c3680f7) (q (ReplayFast.packedGroup 6 0x3641ad86fd022208f4167807f0ed6202c30287430e7210a43678c370c9a0ee4a084007800e30ec28a800718760d3c5ce80f5186203ec03a8c29044230dc0369157186605ac3b58f61215101d60798075187e030c0038c3b00da03c407a8c31066a0d3c5ce82c500c606341d6816b0ed63d847a38295053630cc002864d013a563c82980e5187a30e41a9878d188505ae0798075187e001c61d834f173a03c407a8c31058a03140b840f380ea30fc0038c3b00da0d3c5ce80f101ea30c416280f302d630dc8ab8c3302ee19347c98f610ed607842cd8c410366416a0f0c34f173a03c407a8c31058a01d461f8007187601b40b58c3722ae30cc0bb864d1f263d843b580c5187203ec614821d1856026c2cf859301ca56848ba417782d630dc03a8c3f000e30ec1a78b9d01e203d4618859318823ac423c41758b4e30ea0b5c0fb000e30ec11086f081f701d461f80c3000e30ec03680f101ea30c419a834f173a0b1407980fb186605ac61c803d094603147f3876b012e002c7b08c3d052a143c8ab83af186d05ae0038c3b087603ec619809d00ea30fc0038c3b00da03c40b5848d22ae03942458c3706a605d20b5c0070f3503ee03a8c3f0186001c61d80f101ea30c419a834f173a0b14079805f012a093c92291891f1a19343e5883d0eda031461c843b08e642742468c3d1886038c34b86fd05de1b342079033186d031601e84a32d1101d6062800718761424036834f173a03c407a8c31058a03cc0f0817722ae30cc03a864d1d6630e401e80fb101e1db43dd807702d63d1a07dc0071876142403a864d091a10ccae580fb187a310c03681e102ee455c6198697018612cc26a90610b4e186491541dd843230b203ac0fb187a310c0038c3b0a1201b40f0817722ae30cc34b80f51862093c06180f1066a0d3c5ce82c500c63e4c3dc87c11f2a20343f682ef0d960f7c37c854109aa12d42ec81dd00e9078607d8c3d012e001c61d8509018601b407880f518620cd41a78b9d058a03cc0f9924503c23ea20f9c0f101ea30c419a80f301f630f404b834f173a017c06180071876142416284150c9a3accae582dd1872310401e859b1e8630a40c781971eee30b20f0c0c301e203d46188335069e2e7416280f300be018c7c0885f000a0eb41da8f430eb630a20bbcc370a12088410d8c29185a41ac2d38ec10c323ccc30240fb800e30ec239864d01ea001c61d80f101f630dc0618c31066a03cc768858110fe1bc20b6c34f03662e7207dc00718761424036834f173a03c407a8c31058a455c61984730c9a03ec7c98c391ec200f43b59143094a57f462040c3800e30ec061816d1886140c505416d800e30ec03680c31886140c61e84f901e203d4618833501e60d3c5ce82c502da05dc2138c3722ae51ec76840c381e203d4618833501e60d3c5ce82c502da05dc2138c37000e30ec03680c31d9105deb4a8c43000e30ec2c9866522d905b60038c3b00c605b42d3818682db001c61d80632cb6169c0c6400780c6001c0668177041216040c3965b0319001e07a8c3103c230fc17580f1066a0d3c5ce82c501e6018c3ac849f1882001c1d6816d1852165c0c6416d800e03d43c7416b875a018c0c7816b2415001e18581e1187e0d3c5ce80f101e603d46188335058a0bac0628c430eb2126461c829b0f821fb4003816d2a8a30f428393c7068e1a4c84d416d831e018c2c0816d03e5001e07a8c3103c230fc175834f173a03c4162833505363d843b587c10fda200c18580f3018a310c3ac84991872127c620909f00ee30bc00385e5090630b42c0850b1d82460c37c87430d9d0c4e0de8186861703d461881e1187e0bac0788335069e2e7416280f300c605dc1048581031a061c1d6818f2c210bae32881e284130bac280820918790bae0f08c3f01e203d4618833501e61b240f1420983c230fc285834f173a082424c96912cda14fa104c1e1187e03c407a8c31066a0d3c5ce82c501e64afc0f1c0c5188505de07880f518620d3c0bb41e188ea03c407a8c31066a0d3c5ce82c501e659d40f1849d09fa310c0f08c33013a0d4c072806918520824446805f108e3e347f390570ed61eec002807f02de0a52104c221041230da0f0c0f518620d3c5ce80f1058a0cd427e80f3093a1d643269675188611d40f18063049e078461b835905d60824614908d0136027c6158c3d042e10e461687531f9e535425886930f8e203c17781dd096d08261ac821d043230ac616809b04120392175c0f51862093c04a84fd069e2e7424e80f1066a0b14079805f00c6211c7c690570ed61eec2c0807f052a063c0b781f283c303d4618824f012a13f41a78b9d093a03c419a82c501e6017c03181e1108e3e3482b876b0f76160403f8295031e0ed40f9c1871851078627e834f173a127407880f518620cd416280f300c6088461481e1052a1f047b0876b228601fc003818f030e160485841e181ea0ebc61840f581ea0d5461b842901e103ee1a394ff278d03d603580f1069e2e7407a8c3f1eea30f40f08c3b059e03ea0f0c0f5187e01ac28480e5005619b485240fb81ea30fc03580f1095a142c90380e518660314621869701f60314621850b01e20d3c5ce85432d2207ccb7188c281f7031461980f30df23d143528c2f05aa231a07ac0f106b60d3c5ce80f5187603ec32686671886) (ReplayFast.packedGroup 6 0x3160058c29000e039c1a78b9d012a024c0648c33185649847ac4075801630a400380e7069e2e740858c2d0432325a009c00b1852001c0858c2d0432043c61f80e701b20d3c5ce805f108e3d0c3b58003007a01fc7b68c39093a16048388c3a8003002c614800701ce03641a78b9d00be30dc1108001186a043c0858c3f185a065c0098c31076a427c03a8c2e8027002c614834f173a001c0008c35021630b40cb8013186e039c79e8c2f00760314440807700125a4a062c34f173a3cf4617803b000e19cc0058c29021630b40cb810f187e0884073805f05763eecacc825b186619acb2e876d2d810006009834f173a000416582c501e230bc1288c308003001c073834f173a017c0058c29186e08840008f8d0f763dbc423876b0026036403c8c39018a30c41da922d10be283407d816b0c9a01cc007837723b230ec2c09052818b004c1a78b9d018a00ec61780f584a2001c06b80f4818b002c6148c3704420d3c5ce805f000e039c0008f7e80f30d3c5ce803d018900060098c37001630a400380d5069e2e740318095012e00040048c33187a01e461782532ae630e407880c50ed61e240ce90bc81f70ed414a40f1800e035c1a78b9d05760b141588c30818b001c073834f173a018c062807722ba1e1203ccc37069e2e740058c29033a0d3c5ce8009001630a4110800701ce0ec40b84013801630a461b8221000e039c06a834f173a018c1d68013186203c404a8097001230cc61e825900f230e4ab98c2f01f630fc8ae810f185a30d40cb817081f7018c04a8c3304b2025c61e800701aa55cc6178093185600241d6800b18520884073834f173a146c0b68c35022205c48af80fb0ed61e248ec85810c2e1e6207dc00701b2482407d417182e63d5cad5416d801630a4003834f173a042c3398c2d0552065c0e482cd112501e6078800900020eb40058c290442001c073834f173a05b461a810f021630fc61684a3032e466c03c416d81e200240058c290442001c0b6915d1c0105b61d6800b18520d3c5ce816d0f1206740b9416d869e2e743b582cf018905ae0038c3f22ba043cacb40f1801630a4110834f173a0eb4078875d186903eeab68c3a81e709448a8407580ea211c7c68f690ed61eec001800f2a8601e414e8c39093a19347588c3a80eb001c0878c3f001630a4073834f173a02540048c3302e64a4c76e8c390ede550a009c00b051e0f12005c007069e2e74009810b185a06b40ba80f31ec2001c009810f187e01d407380d901ae0d3c5ce80fb075a1cfc0b58c3102e20aec1b58f4702da30cc1c7800b06860d046218c371df61064392969b0b4630ea005c16b186203cc7b080fb075a05c415d8f471866001c009816d00ea1cfc0ba810b185a039c1a78b9d00be0a5400588472572085cb6d417182d630c41a78b9d058e05c20bac007277a004a0b8c0fb02da01d40c083f9167905b60b58c3101e63d8407d83ad1e8e30cc003801301ce0d3c5ce9169185e427c94b8343186e310c3a9949e82d703ec0038013021647fa07dc0070026042c1a78063216d03ce0038013021630b40878c3f00ea039c1a78b9d00c61dac0798c310ce61cec07d8c410b36164461d8f31093a05ac7dd95dd057601fa0b5c0070026042c61680f322c630c207dc075000e0d3c5ce801301e630c4339873b0ed6042c616810f187e039c06a80d300c6129c0d786632a8630bc61c8f3d04a20eec8a840f38ed60d3c5ce82c7000e004c0858c2d021e30fc03a80e7069e2e740798c410b3630ec24e81ad00fd03ce25381af00fd004e03a8175186a03cc6188335069e2e7416280750b0203ec3b587f91ec205ac0b682eb052e004c23f416d80ea160407d876b0ff205ac61a80f318620cd41a78b9d000e039c16292bf18863d8461f84fd08f6004c14a83ad075e410461b416b80ea0d3c5ce849f0b2e310207dc34f173a30d40798c31058a01d400380e70b2e310424f816d00fd03ce61a80f300c645540c240f380ea001c06b818101e630ec2d185ab1e6219b415c40f380ea06040c78c35000e039c06b834f173a03cc3b595ab185e094407ac2d5056103ce3fc8075030201d42c0800701ae0d3c03185a10b5242dc798915d2cbe0ae427e864d090101d6031818d01e630d403a9155186101d60798c3500ea30ec031818d030e596c0c783ad000e039c06c834f173a017c14782c5066a03d432882eb188630fc088849d047a0c4c11b807f09621dac7b082950c0a002c3a987391f1a30dc95c821f0da103d60798c35066a0d3c5ce82c500ea30ec031818d030e596c0c783ad000e039c86687590536584461c849d1ec203248ae876b240a30b2079c0751876018c0c681872cb6063c1d6800701ce0d3c5ce810f187e12740788c37077a30c4163807f0ed63d8486c800701b2035c3288c430ea65a62078d6d5000d01d6031818d030e596c0c7800701b20d3c5ce8075062641c40788111250e5a32078c063030e063c0c6800701ce036406a834f173a043c9598c351d4a572c80483370c621cf43a78c3080eb018c0c38007069e01d48ae81d280eb018c0c38007069e01d40618c3480eb01d4621834f0a36018c0c3800701b20d6c088823d0c0a1d4c8564075988203c461a833900e903c61a78063030e001c061c10b03a501d61a78b9d094e146c031818d030e596c0c7800701ce)))) (q (q (ReplayFast.packedGroup 6 0x2f5c1628db484b7071476d4237805a006c1444209809a02320f9c6d50ea9078e231857c83c30e1c0a983aa83bb0b9c1f241b1870e05dc88541ab80ae01340e7417787f2108a0bac387285505c61fc949e82db0cbc1fd932109e505ae017801f02b9048e09189e3026e2a72091c1390276271207dc09f00d60d5c9b740f5813e144407240f38e361c8c1e440f188ee196a068cb050946308a066c62f0c521a1a064d1072b5e1a82063c5f52c1a0392062c06b01e502563ba876b0f9e218cae8851f06c501fe0d88bbe80f7153caf740798baa15e203ac4c10d4d01c605c80d702061514180406f80663a54a1c406389de00f627a8013820602e2008c7210e320f1a005d273034206cc0d54007a5f2486a002c979082225fa001c6ed0dea144c3534001801630a4008967700220eb40098c31000a002c614834f173a000c61681970002001c07380d700c600f479e8c2f00764aac03b8c330ed609643c480c722a65b4201ec34f0006000401e800680230d3c0018001000e004401ecc3502220ce40f14011802630c4000800b1852001c06a80d3069e2e740318673002230dc01e8c3325560cfc6178c431e7a09441688677076e01d201ec011186e004c6188005001630a41a78b9d000630b40cb800701ce018c12c80c718563f9401a803b185e0b4418d956a8023001c0878c3f002630c4002800b18520d3c5ce8003185a065c00080cf0196039c1a295c3188601dc3b58011244d004e002800b18520d3c5ce8003185a065c00080cb000e039c06b8063066a0d0c1a0833b186a310c61b8c3307663dac7a8801318560fd48b99169185e100c14c83030c9a108c36a90548027002c61483b300020cec6198007066a30d4002834f173a000c616819701ce3f9401e803b18724a4c6174005869e2e748008001069e2e740028c37066e0d1461a869f1885001600080cf069e2e74037800520d9000e00080cf000e0d3c5ce810b186a0cd419b8c31186e000c03782cb000a30ba001c001000e042c61a8337186e0ccc619833918860cd461880cb069e2e740018c3b00261dacb5285810a561e746204013800e45741a78b9d021630d40018c3b093a002c61480e70ec9000e0008337186e0ccc619833918860cd461880cb001630a400380e701b2034c1a78b9d00c619e474d83b7077e50440ce8581261e5a943b54001801630a400380e7069e2e7400080cd0026000c03d915c8027034461a834f173a0b140098c30800700041a780d1000e04440388c3d185a01fc61d800b18522e7404a8c3100061dac3c48f611da211cc2c0864d2d4621c2038c00b18520d3c2818070800730b404a8c31001630a41a78b9d032e03440038111186a0314000807f1876039c03b8079000630e475992890c9a16048658edd10e102560688c35018a000403f8c3b019230bc128915b012a310a064c00b18520d3c5ce819701a230d4062800701ce035cad5876b0f8603c4619842d019230da078c0c5000201fc61d866d1d21004e0688c3500020d3c5ce80132cc9034600080cd001630a400380e7069e2e740878c3f00f701ec96840c5800201fc61d83ad018a30c406884ff09f65b0a068c00b1852001c1a78b9d187e45740878c2d10da30d2062c00700f65b9c61f407b80fe30ec1a78b9d09fe310c33c807a812b001c27f915d2c9d01fe0058c29000e0d3c27e8505187e4574038c0711885004e128800701ae0aec15991f50cce5ac461d4005800e035c12882bb05661cf406a80d3069e2e7403183b722a20b3c61c80d11869000600380d501a60d3c5ce8063000200146188013057601bc1db83bf059e0b3461a8c2f04a201d607980d1187101be15d800b1852001c07380d7069e2e7415882b71e7e30bc1658c35021e042c3368c3f185a30ec0378f5c8027002c614834f173a06740058c29018a0774062807f0ee21f4c3b587f90f86002c614821d185600040028c31012a004c61a800700c6457407883b7077e03d461d80fb185e048c03a8c328247001c073914702461a4c37c86fd2292310a07dc00722ba002c61480d701aa034c1a78b9d00c609440798c3909460fcc21a95650c9a11ec62082b30b0259843ce8c4281eb001c8ae800b18520874615834f173a01ec86b867a81e3001c062807f0ed61f0c0058c29043a30ac0008005186202540098c3501ae0df461980c9185e0b5479f40c9849a409a062c001000a30c404a800b1852001c073834f173a017c7a1800300763da461783ad01e902560318095012630cc615807584b2031a002c00b18521e5c0028c2f049601d43b58f6107660a5203ac005185e0d3c5ce803b0f2e002c614800701ce067403b4005869e2e740058c29033a01d461a87970002002c614800701ae0d3c5ce80c5000a087410c8c2b185a457403f876b0ee63d8440d80c9187659d462190410ea60eb42118f470f910326003800b18520864616915d043a30ac3cb800101b20354069834f173a018c86b80c901e230e45e786fd0cde3b9a078c05b087600cc1248ed3052e169432690528193001c0058c29043230b48ae834f173a128c25380c9187101fe003800b18520864616915d01ce0d3c5ce954300fe30e4b2f84a71876032682f8c40800b01d461a8797001630a400380e701b20d3c5ce805f108e3e347a1924b0ed61eec002858100fe0a5c23b864d2d71) (q (ReplayFast.packedGroup 6 0x1ad435c86af09aa155c20183ff07f60c24594952b126628142288629027e554c2fc8a4f103a1e5c1ec93371736099474c87df291e47441c88681081e0a44b108dff172641a48b88035299d137e24483ff09be1a14a3644df939212241fd84df0d0a282226fc9f91392122435784df0d0a4bfa26fc4890cfe100c2fc82910d0a099419683210ece1afc380934b027e1c5c52787d50fb6137c27284511d321e946488203164a2cac1f1917093f3272424484d50aae100c1ff83fb089e3bbc9f894332c424e14ab98dff0cfe013c2fc868513ba28244fc8a26949f15b48da8716944f0fec2018a0907fe2cf49a783d9292206044de840f0bd6072409f8cf3142b527c1224a0987b228724fcc9c913ba0ffc1d083d9292215b451c840f0e521da63b4881c93bb0ffca3649c989121ad41ff83fb158617e45628a8f081e2a5c33f8abd0e5217ac558851d1fbd122635c83ff15721ae424489c90b924cea4e4c4890b5e282435c83ff1572100c35c89fd169a2de4590822f113f114428e86130cdf3c54aa9448989120ffc35c866f03021daa337c3ff25ca2ae22ccc599149d122635c86b517161abc5c485f70aae54941ff85eb0bf2001c7ff866f20522824264889f0b5a123436984890e11227e1ff80071ffe1ae426a87190e761cfc44f87090d461a3429f83211d220424172489f87fe1c0497284d508d22abc5509457152919be2fb85f90bd6282435c84d50aae100c1ff83fb03aa49fc0b390c303d648540179025160619bc44f89f90b4a27740e682451fae0414068466f8d721ad450a86af0cde27224fcced90b59272635c8b4f13fe2dec96b822f16461e9c2de884927d519be33789c915822abcaec840f25ae2acc3cf89f78e521da2337ca27144227e4aec840f13c619bc4fb4a2796ea576420789e316e619be3f487290cdd288696b90f713c528564fd8b01156e2e345a58b77141b278c09f95630fcd282626a840307fe0fec50491251417476c1d74a098b8e1ae43b549e3881e55723b5c9ad07b62ae2244d4ff05e6135424495d91d6a1b4c1fd848713c6043408483ff080655fca4f866d2586164c8ed84d508d21daa4f1d4ff05e61224841806d01c90496092818c939704a40f849c58a9a16124cac72d0e662bca470c54d170e23824c9c14702aa00ca4bfc245039125e60be9398907b085c41e49738b664c32006c0f90019251e0cd9642925303e4b2048d18e561d12463c4bd2c451436087850c918b0ef423d48c3809a598a449c1b71dc5223631995b8851b095c14648818b8e57a23f2c5130fc921fe035920686ef1d0c895420f841e0dda43dc54f2bc521de08190e090e700ac8b24255870e0952436c393295d219e31593be90bf0e449d540399a2a357401c8e208a2f1a8435385172575217602b8f1e907b03acb15481b869245ba408c15d02c20164897480f843a56f2406c055087a13ac23640a581da3de4052480b8e364ac2068c0d1160a127c24d849718350346068880b094a1284610480b9ce2129c60b40d181a239ca400c7190e420d8a3fec15723511fe63a987088fef183479a85da8fe705f40e4420d8bd2083427947eda26e4eda0b7c16f1ae91fae22a8efe8fa7200c1f947cf855a098a3e6c4771dfd1f262e58f108f8f0f1c1e487c5a6365b7a3e1c627221d1f0602a90428f7b154c0b594388f771cac2a4858510624c9a3dcc6210ca51ed6059945881a3034473f47b38aa24e5c82c47b18e460e3c1c881eb2a1d07fe09f81fe8f3b11a43cdc46f00aa13ca3cbcac307a22bc23c7c78f17261b1c5cb478f8d861b145c8478d972a2e6c3608b988e0b12f422e84f48a1b143438247858e7616b23bdc5fb01c91dce37090ce8edb1ce49ed476b8d1a1dac59e934f03a60744ac1947f02fa1cf42bb867d02ca007c752476b8c5e18cc1834765898257cc2af815f00b201448e7475d8d4e1a841a986f48eb70164b1447598c4e4e723a7c2fd04c51c5e1c183a28e170f241e583550ea11bc61aa82b88da3076c11484091e5243dcad446cd83b656a2365c6d52abd1b261c38b588d530e3c885469f83023cec0d5949d2a15077620381dc8d170e1443546798b6244ea33bc61f0e163114351467380ea1c7c888466f91161d22335c40f1f5d198e10a83fd2801179633a86a68b57188439787168b23154426095f30af914ae26095f284a74b8ca7b40718c5201d414891cf04a6014c19180708a3f199cac2450f8e5e20a4428923c8a171f8441a871507cd142668b8d0d198e2ef4678924f19f1141e8e28d6489f300dc020804317d912de222848a896b0074016815e8967035c11f44b180b241d2249c947092604e409f89728927265409b8aa288ff03fc05f447d80aa41d223dc355083d11e66da8c6d062236f223ac5070995076624c900b21a5025e04b81d8884f0484997441582ae15e439185530aaa50c41d543bf870e541ca1d43b18cf650aa1d7c16720510df6028936086f704740f6437781fe014405d4363888a123a1a7c55f0aba3a8a1a3c73b05523cb4a40818108961c8c39085ad293e145424380e529820d2c04181ab05c90c4e36a90be861751ac57942ef8c1e4bf42ed42eba31a177216ecad107a22a5a15bc03105fe0c141a9927c853b1cd4346429b8982425214cc63700e90a5e14b829917b60b046df429985960af45ec42979b6e) (ReplayFast.packedGroup 6 0x54bc0ed8aa71b1621ec8dc84b30c3208fc0ae812f1dca45bc2118db101ce044c3688f291a6636846d3879f066e10344198f9d09f6177a54cc40307fe164c54c83ff0b8a090420183fb154225d45528a8f045254bc5554aa187b627644cb899f130a22e41c181db103a1f7ca7c4a9987fe2a0e2f99332944f100c1ff85929413076c2ee49d993b2582c09c8137154927664cb894d027e25d24eac137133121f654783db13092046a1f8ab08cdf4e844fa4665a9fa53e22fbd101065d137e20495a88913088494c43b1a66e2b0a129c9b50d6626b2120c5f70bd60fec20188110bf21cfc2ab952507fe137c0038241030216b4244902908860ec43908665099a094c27492c315311996408873f0aae137c12081810b5a0fec2018489205211cc332866d0bf2580c880948089d326c45c586ad25950ec62398557076112262fb873f0aae48542228ed884830ffc59e83ff09122bac2f5840304860ffc120816107f620442fc84df000e1cfc2ab9525118e13a4340885f150626c49f0866f13aa16b443e846f293a00cc27a927f1dd521f6340840307f6006cb10926710f92756340840307f6430c43ecc790d064b345cb466f902213a42ab885f0d02100c1fd88c70bd60ffc2fc84df000e17dc1209525016602dc341854308de5274a7b803309de21f4a9044e988060fec46385eb07fe204426f85f704821cfc2ab848d0b5a430c814824327c205849f184e918f2164e2c989cc89d340dc274912901a1164e1ed894c89bf165c2c9866f13aa17dc2f583fb080620442fc873f0aae54944ec945d09be282490a8a272051275633789d507f6100c40883ff0d1a2a0c54cd44b0d5a2a5651b8a8d87b22ae2542d03723f2567c27b4a838aae18bc888921523a119be4ea84030b5e17ac120848907fe2ce459989e1165a2a6c58984550cde4eda513c3fb28ba100c46384c1293a1f6c05b8277065d2766154945d078a0f2ca4f8ec90e4219f24eac2410bd6175c1fd84030b2e17dc40885f90e7e12242ab952507fe51744ea837f0e4248541c883932052276421e9129270a55cc6ff8253009e4fdc0e48fd7048a042c19782e70d3a1c2454d935b0d022d0c57b8b4116761b14a3449d98e42204424485572a4a0ffc325832d04f20a0ca4e870525d927568a584de93a71c8426f49d18d5a512a4d8c6b313531aac5c447ed8fda4b1212dc68104b5250ea418a8e827726a44ec813b128526a609f81371301204640883d113520ffc2f59424935317e41ff8ac510221824120840307fe4f949628889108a4edc4e6481187fe2a1c1fd8acd0bf22bcc1ff84030912090440889a926ba0f6450b89d715b6289c355868515e126a62f593671505204612084890aae100c1ff83fb102226a44d889d30bd62ba435689d115c62a0cae48ac709824444a3195d903aa2a34a7c49d187f60ffc20182411362274c244881113522ba43568a870aae2a144ea89d10982444420795d903aa278c546c7e911160842542d357159a289e09f8557144207548888aee93a70ffc4e98a270d5a0f4455c4a2787fe0f4456049d3936226a41fd83ff0aae44444e98a0d87a22a3a4e9c1d51393104c7d687e911163c624d8c3ff0bf250b24d4c3ff09124d72408c7970d661aac40889a915a60f4454c49a9935213049b58ab49353155c2f485eb03aa26a45428ad913a62b245068ae093534b1444187e11f5a0f4454648118bf2507455d47dba2024b541e2425b902226ac35689b08483090412d87da90231acc35589a884b717dc20183fb118e155ca9283ff04b64f3c9a785c72352272413685770bd60ebc01184eb0bf22824197825905e254d4172425b8bee100c1fd88c70aae0ffc39f8a2713922cf4408859704b617a4b1085f90252523c26f8a0b8cc20f2a12dc3fb08060ffc46385f7144e272440885970b8a1cfc2ab952509822a542fc825b072651740f1803284b70fec20185570e7e165c26085f90bee231ca92875b248e096c505803310ba02dc27b8a9d078a0b94a4f836d0a852a7616c92d5065d2a5639283cb0cc24d7a505c73f023e523c1e586611df920462ab9125141620441d7811f10f9289e39f855710be0e44798848d0796165c50547db87f6100c1ff848904821f6a505d1250aae1cfc44085ad023620423edcaeb0b8e282c8d442418aae549420183ff07f6289c233845f08c217e454a85c7235227242f583af004618b413993f729ee17dc12085a9036e3cc49a78a0905c9090617b8767048216b43c2871d0fb52a56513846107fe12245754a27a25e16542ab857d225e171c2cb8a950bf2289a54ac40307fe4b84add4a2787f61c84313953b09bf0f2c26f83c894130d941b5921884b7096c81b84f69393155ca9285c7235217ac4c992f92439137e21182a50e1512261fd83ff0912137c2fc85572a4a27242be95012352119c32193cf28ba53da4e4c3fb07fe100c24484df09aa155ca9283af1392171c923816b279e4fdc31492e129ed27e65c0822f140927262ab83ff0912137c2fc86b52a4a15dc2f584670c86117c00394f70f2e1a149a749339d220ae41ab87668fb7190c32482f704c61d9c1ab95850d0a1bd23eac71d0b59137e26f87d507fe17ac9f247d589be122435a87d516aa2ca42de85eb17011f561ff85eb0d0a521226fc6b509be2d5426f86b507f62c2c26f89c90912))) (q (ReplayFast.packedGroup 6 0x22c3ed80bb06ca0b84197404983020fec04b81ab0092534c15783c502633f042fb411f83021cfc11e842301ca03cca40802b1f7e404207bc1810e7e172443d90a3243a220421d8097084603aeab69480812f036ca4e80ea812b0feca2e840307fe02547e0842322020d54a1583932c724a8c19740958302100c1ff94fb2902523c43f81652c724a8c00c881b065d0106120840307fe0feca1180411286076c9a94041806e17241fd914f0482100c0f78da700820c9c4754041806e17241fd914f0482100c0f78da70082367418e88ea808300dc2e483fb0482100c0f7914f1b4e0104634832b11d5010601b85c907f6453c120840303de369c19e82e71b1e0ffc9a782bb06120284020832f06da03dc3cb401587f60904201803703de005404a809681ef1acc3558fe2812b42242e485f31b163f0404a4097806e172400a83fb0482100c0f78da1085e42246c5407784da09dc019401580ee00dc2e485f30c32025c00a80f7023e10bc64f411f87f63f0409840f7806e172403b86190be217cc20183ff07f60264195810301ee019c02480e5023e58e40e681810269047e017817f039a047c0758135884251ca00ac093031e09042c0840307fe0c2463e87dd064a0cb419588771bd2371c6dc8dcf1bbe09341648047086e03dc09a96391126044c69f8061002a203a09ac093039a33c42d3811704ce37943d780650ead03de0e881d302fe58e204bc6190be217cc03b80370b92182404b40ab9dde4e1204bc40307fe025c0e681d100ce012c0848165004e00bc08f80e501d60fec21083ff01564d3a075c73f1e9a591a04bc3ff014209041fd81d5031e100c184818102fe10844969357269e508c04b80eb03f631e49899385095a137427a935c81d70aec034830922b22f9408480e501570d94a39409783f2085c075883d20f21eac01f8777262613740554077806e172420183ff07f6153c8dc90a3028e21dc03b8069030216a449695a3132621748c7832f202a0d949a740778b92428c30c91b902ce051c2f9854f031e16040e88f37057601dc6998d8b043204d42d28eb30c9a025c6c984890766369c07b8ee0826b220421080958856369a03bc5c9214646e42f9861903a23cdc43b81470a9e063c03b8c7d18a602544408421026310ac6544095857616042d28eb30c9a025c644848920de03dc65440778b92428c79b82bb2372019c30c81470be6153c0c786090b0202542d28eb30c9a025c0988077078a0d1c099c0db084504c640787911ede3d443d6883d1b86575c8378dd901ef0cc421140979e6219ec1548398812b172430c85f3031e18242c08881084201dc4078f6f0f5a20f46ec946b285901de2108d5f085634fa022c0e918bd00de01b91b908060ffc43d815d023e046c54c80450a9e316c32f8784808b17c48dc887b02ba046c8518eb12a3258b201bc0770e86289c54c824108060ffc1fd830902c217c40f7809500d2169c0228cdd1a3e024c03280370c3a31e467887dd064a0cb41958877042e34946808cf71a1a346c28084390666093402380f703ae498a01bc06507f6100c0f78cdd00d20c242598619047e3b2c87484231a4e039c0858bbd2366000427e8d0d006e087c19b83e31f1e1364692404587f6100c0f783ff02c21d0c09c812303b636b402284b321d204ec21191b2808b01941fd83ff080604e409181db113207bc0b0861d18f21f74192832d0656040c07283311b1636bc6d08d9d1b1e03dc022824d02660894098809682670194099896b044e04d404b413380ca04cc11380968247048c4c7813f12d902561fd8241080607bc1ff816100ee1d0c5138a990b020254210949f084644041a583ad047e0cc41ac861d18f21f74352823102721d840ed81f7024626746e38def0d2e37a2118ccf119ba331c6868d291a4a024c10b811901ee140c7ce409587f6090420181ef0be20ffc0b080770e86289c54c8581061208c430e823f01ce041407f810b236604ec66e8cc71a1a349c5de800105ae0cdc01b8cf9076a0b148f38789012904ee2078139827204ec4b442d799ba331c6868d27177a000410f8061066e00dc1f18d2509b24a3c7c788631a5213f43bc8d1f1ede51c422182d689b3135427091f11a350f8e26c897684630fec120840303de0ffc0b085811d5a31e404c87dd064a0cb419588770206142407283310bbe0d5c35283e319e2337468b8cc71a5233dc6928d0100c2093411843e38ec207dc6ec8de91b8e37bc1f186970272260a3b0cd8b1a6636bc6d08db303224dda2efc5df0ec2362c6998da71b3a363c6d08d9303220af48554761812607dc08b8d3f1bb237a46dc8dcf1bbe370c0308437008a0ed415e87608bbf33c468b842d1a1914260b0806700d6223c2844139826e04e454440778bbe289c54c82410b02100c1ff83fb0be607bc476861d130e23bc11489a103b601dc851816113aa337203bc22d203621dc5ea8c7918d200dc02c815d0226046c69988711dba1dbc1ec807691df261c54c88ed07f6090420181ef0be6177c51388ef1b15261e1fd85f3130e177a476c24107f617cc20185df144e2a6411f810b11da261e1ed898692ef13ec7c748ed8be612cc21181ef11da369c477c1db283523b6a0d81db11d710a46d045df944e2a64120858108060ffc1fd85f30be207bc55688ef12ee2a4447688eb0452) (q (ReplayFast.packedGroup 6 0x46a412188970a9e15f4a80911d08ce02ec052961d116502ee2b18034814b52748e990fd012b07bc16b408f8dc247b40ee9602806b4f3c8d49356802b005401a85f30482100c1ff83d1158a2aac4e6805f83b6272201ac01507f60ffc506401587fe00541fd840304822b342f9942d081e2a1c4eb8adf03b600d44f14049907620e43f488890cc900d63f387e91072222c38685dc802b00542d78049006a0254047805f030218640e6405f87fe017a047c09507fe100c0478161002a16bc1fd84dc811f02940248035012a14ec29a873f002a16bc43d91b921464614097808f2c5a19fc80c40a5809200d42f980950a6a00542d7840307fe029443d91b9214602ec2369019110205aa05dc3ff0d025242052c0150b5e025420183ff07f6186407b8a82812b00542d78049006a0ffc1fd85f30352017c0c094810cda04ea02fc683167900d602480350a760dbc201805f030200542d7861d00d2035c2f890e903ae0ffc0c183992372169c120870907fe2cf434293e301a211a46c3827702d900d61ff840300be06040c18399237200542d785a707f6430c02480bb0482160411f861d0a6a025407580a50fba0cb41959037230a00d44ec8baf09ae253466a8cc919ae2eb46688cd9199608b416581d881d70ffc0c08a82814b017c1ff84030302060c1cc91b901760904207808f09261ca43a488830fc220d42c9844302461c54a7c408f8176103c0c08403047e025402480150be217cc1ff818307320fec86180690df20904184800101d6023c044804d05760db400c803502620cbc68280e5234221fc1a98cfb014903ae0c08183073200045d784d719aa2eb425284e52355025602480150b5e187429a83ff080606040c18399237211a43428b3c80bf1cfc02f811f2c59017e1fd8403002a012428083410966089c2f983ff02c2025405d873f048216041848253047e075c2f8908901d6039c07f810b079e1c241bf872108e63ac435f86f70d4e0b9c19094690a1210dc00084f90a2e1034205805f17762ec45dc8bab09f621e202fc5af00be067c66183e31989145e5d9819f1979140612080150b5e01242f983ff08060d0404a80bb07f604ec2d7861d0a76429400f80890a0114264a781db134114060b085af0016135e4a681db133d0d0600a85af08060ffc1fd84d70682137684480f68683012400a85af0c3a17c411e8253068203ac1ab870889af012420183fb09ae17cc84481a90789094e024873f002a16bc20185ad0be6422412944d787f60ffc20180150b5e03da04ac0150b5e0fec04a85f302771cfc2d680f30276108a1b0c099065d0d061b6834923a9094e1fd80f30353108c1a59348812b025408fc0150b5e145475890a2812b02541b0811f04a601242f983fb03521c241a0836786b2108a1a0c253290106a61fd85f31f82520204ac0150b5e047c30e825307f60904201804903de17cc28a806d01760eb40d4823d012a0d047e08fff19a6103c49d434180da1c2483983c48353100c1ff83fb047e075c0b080e7293e042c5d68cb719a23334669819f058a0d042068f58823f0fec1208403002a16bc39f804903de14541ff83090c3214d429d8eb3023e428c852801f067a461407b808906c2336466a8bad0002129426d81a923550d8620183ff13b1094e00a85af00920ffc0758367054a0d5c384861909ae560c59e40eb802a16bc02485f30a2a0fec211825301d61872129c53b0ef903ae02480bb0e7e100c1ff85f301e6445ca7d8f3106fe17c484482b306da1c243be84730d7e528411e86a705ce51a45414049802a16bc12980492146220421d85f1091a01242a782530e7e22042f983fb2372051c00a85af214610ec90e887b10be00cc06d8423110217c407590a2866f26f41b08a0480930fec12980150b5e100c1ff804901ed08c68d188be82630fec09840f7866e0e4c118404987f6094c00a85af0be617c411e8095046206040e7873f07f61c8c2d680490056036c2118fbf078901260c0873f0e4616b439081cf080642241fd80f70092039226ccaab1e522732244c6ab1581094e1ff8253150510de20183ff0be626e44cc89eb026e2a9a129c3ff0806090400a80bb04a6276421b444383b6048a21bc0bb07fe100c120801504a610dc1ed8997129a267c0ed854b12e2278a129c5af237204bc541843707b626d435a825300f6263221bc9750b2608a455583b5881e076c794879f1d321f7c332439982c221ec0ae433d805e007c0b242d78e421c7c0c1812c82771cfc09d41d788063e8a05dc0150b5e100c1ff83fb11f621f40c081d70176005c01080672aa902ee00a85af07f60ffc43e82d7080623ec0eb81810e7e08c43918721072616b42f985f101ca0cdc8448095039e0126024801f088610ec05d433783020734ac1804b02c90b5e11e861d0212560a118d10b28560d54113c5f30845075e0c0873f0a9e21ec8dc85f3214648740a381d72516274a0ebd48f23a605740eb949c844b534c91b41d78876220209ac6e5219d01060ed854b006f25c4ad4401587f600dc2e485f3008203dc00a411f9d6a082c2d640f783021cfc035806d01be16b4211872324a1005601b85c9002a18742f985f1047a01041fd80f7012a060439f81cf023e04d409dc5ad027303cc1aa880a826b036c0c083fb0806012400f84430876111c05dc51709de) (ReplayFast.packedGroup 6 0x96e201824187fe2734341934a840727f435c89e083ff1a049a5419f8b2204f63568a02814b0bdc31b8262811f118401ac6b313f9005620183ff011e029401a801513d20f442c9917d13ad00561208403006a27bc2a5801513ea067c41281ff140a080c12d813c840700d420181ff140a1acc4fe80a504f24d2a0ffc403006a07fc10189fc84b7113c96d856684031a149a541ff833e20941208403006a27bc2a5801513ea4e444ef419f8482100c01a89ef0a9602941fd89db0706023c50088bd117e1f9c0ff825b13fa188435686b910de280c4f087310e52275c503819f0bfa0c4c193820084b707fc101c685014a100c01a934a8403101c20e906901ca3ffc17380b3065d07fe0528403006a28149a58403006a1acc4fe801513ea09044f78279027a277c96d844f24da207c4208f2e83bb1a144fe419f917a22fc31086ad0d7221bc50189e10e52281c2fe86d506261c2420e8fe8827b1acc35589fd0522280a01ac0150482029404783fb006a2bfc5b481db07b64d9c4d3917d16924f9c09f813d0fc61f9c41087a5107215ac10190ed089e136c05084ad09ea2cca09ec1db2aba10ac79493ff0f3d00d612080a5027a4e24120813d163a09041fd813d15fa029401a813f045e16f40ff81dd033e227c59841dd827a07720ffc26504f2293c22a8b6c833f00d42de8241027a08bc052819f16e2148c359861316da2104148881f089e554a0cfc0350b7a04f4052813f045e09041b6868516da1154aa98827103e1e9c42082050c26028428d819e83bb09045b786ad0d562db43428b70827b077401a822f07f6076c09e881f10822bd42de860e827b0fec0ee81db006a029409f813c83bb0904052822f006a07fc3d3879f106621249f793b70b7a2c7209ed489117100d6117801508060904052858107fe0fec18483e3006a2d1c57c81db07b6265c9ab83ad030207bc0ee955d0fce1f843d288450fde31941008431025e04f40768b1704b634ac0e696130b5e1e2c9f5876284b7091404295df0b5e4eda0eec3fb080609044cb81ef03021cfc1d68af91222243c15d8581080e10a420694b129022d5c15287550a320394073836b010a35fc6968bd301fe05e462e8edd1b2d00d61f184030482029404783ff07f6102c21b83db006a076ca1140358a9e08bc01a812f14420f44579897d15a21cdc2e381470aee07c40ee85ad1eb6224c12d4437881608bc00a84030482029404783fb0e7e45f412181ef07b6267c4d781db086e153c097857d089e44540528581074235e419382791afe4e6c21486210c822134aae443783b622a4455822f18ca28843cf89b70fbe557420384290eaa35fc28c836b06ca0392205c0a5011e0ffc1fd83d110fa45f456643e3811e0ffc4ee8b3d22fa4d3a1ccc621068311548df42d7845616fca97425b9b0a2f4424f8d8a814b005412083ff08060fec4e68ab115562a3c11781db04b62b0c16b8ac106821e8441a84d927de04bc55280a527190d0604783ff157a090400a840307f62a3c4e68ab1045e2aac0ed825b15860b5c56088e911ce210444186112716146c56287370bfa0d0420387550dba1abc46f8a9a86830ffc1fd84030482005412d8ac3011e2af454789cd156208bc55581db05ae2b04441938b158a17f442086110a361fbc47488e708620d6c38486df0d5e2a6c45b80b329a10b5e5558ab105ae142c3f78841110610c4308835b0a361c2435f86d50e962b1216bc407081e0c4c562425b939a2ac411782d71082096c30842d7951e273455581db156208bc3d0883509b24fbc0978aa5014a04da12dc523152d094e56181378d662ae2047c3ff07f6023c547825304822aac0ed80151562100c09b825b12ea142c42093d7276d096e55581db156208bc12d8aa527ca048a12dc8e911ce46a4113812f150e136487b84de826f2a3c39d8407081e2b14799875515861b84244408f87f6023ca4183fb011e23ec47c82d707fe089c43e408f85ae09040478919122e0f6c9a88227133d023e1298015026e0b5c1a0838307fe076c6328a2107a21e7c3ef83e707b20f6c203808f269e50b43408f3315d21acc3cb408f8a9e005420183ff10be023c09d81d929020aa4465408f87fe4ccc59e808f1e66096a1a0c91b123a0f445728227287d0b5e09b80150482094c1ff83fb07c60d0416b8b6916924f9c9b3935503b61a041548b792902101c1cc8b1e87c721f41ed899f134e265c632854b0f3e20cc504439988aa55741bfd1090ad50b5e1ec824105ae28cc3408b6d0d661a0c5b842d784a60d041c183d9026e0c240ed8c6505ae1e8c3cf854b0fb2208441987df0e2e15ac2f083e721e6011c31f869508163f8a1a0c3d907f60c2450e868116061acc3418ecc826f094c09f813705af0ffca368681169a1acc3418b54826f094c00a812f027e04dc16b822f0806090432683ff07f60c248d48243133e26140ed93cf07b20e8459e81ef1af21a041548321135a35ec6be86ad10c10b5e5a491a9134d094e1ff8403139a0f644de868113fa1acc3418a04845b0c94196864b22521a9a113c54f10be07620eec43b0bfa12320ecc54f2352171c4408993087615da0cfc16d0e1104ee00b802100ce01a476181c903a2171c0b241319e6e5672091d3ef25fa4eda08fc10520ed03dea4e80330c6e474a075c6b915d502ee00c95be814b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38cc86881c519f910e621c83331c8232546e481c521a2340a21cce5d194237440e290d11a1d10ce75e81790865033e169804d0116035c7d5866104a20ac439e864d0412063c08480d901a63af403380cf02f20d14219cd4b0666355a1a2c2d3009a022c06b8fab0cc20944158873d01b2034c10480672ba60eec0c087630e1905e675e8345067e0ce46a495d31c55033e06780cb075a160c0bc87931006120c24084330872126ca4e876309a63a1c19f8e3e8fb71f6c72b833f1c5d1f6e19983391c791f6610c82211bad024e0498f7c8893027c392844909f11ee639287ad8bc6144410547ab9cea1384659437b9bc2138463f411981361d8c1bd40f989fe0184049821d023205047b480f91b991e960ed941e8d9f14b440c84ff06721bf436747a39d024abc73c45ad8e7e16b491b8723040d1e8674a857c8f2310d43c54207840e546a33dc67b1ba11e3656e83d514611e2e03285051f151e2639e877c8f0b07bc096477d870e0f223bcc02f24cd1dbe215842f1a991d8e39287618abe1574019475795d20f5451b474b95e210245854717937a0f544eb411781da00fe01f81168e2b1124a834507a38a141c62784e11ae105ce10c819b02e51c363aa86068def39546e68d9f1936182c41e469595e20f5451e467b801a395a332c6650b0610b472946659aba160c733452d89fe1bf4296465f8236061a328c6290c4704d43ae46138ae63b1a308d2a3270a192a2fbc6810c524cb22efc085047a04422e7c53b0e1116e64da83db15850cee23b8ba485db0a84172424f849e0cec17641df8ca214140ef45ab8c6e0bdc351421f843e087410c82211b01087e2d58217043e34da2d5cd2f1a5516a60ce81951765169e65e81a7178d169621584070852338c6724591a49a0fda2b1ce9f1e920f1a28bc55f0259142616d8fbf0cda00c42e780d70565140604e92bc89f718d431b89928563022c06b82b089f3019c02595f889cb1c24084949a8287050c10a44dd94ee136e3598a7e828313fc9804117822e07ec0a044d9821e150a26bcb1f0b722622249c78f0f190cde4cd8b1b0b862d6a193d1eb02ce15e2120c4f324ea13ba100c1ff16721af453b41ff8d761ae452e41dda84e023e53b86b1171100d6201808f1402090401a408f880607744fe801513da023c4f4854907fe27341fd89db07061cbc310875f103a4bbc4ef41dd87fe100c4e68201006b100c00a89ed006a1cbc5008a0507fe273435981fe826357b42ff4035880600544f6808f13d228144ef85b3006a27d42918131089e3c5a098c403002a27b404789e9140a00d44ef86b313fa124c2e685b303ba2784996864b0d020cb4193833709ee13d40988ed12192302a254c5b31de62014254425b8a1e20fc3064035880600544f6808f13d228144ef85b303ba27842a483ff139a0fec4ed8383117a22fc01a825b080e102420789d7140e47b42fa84d714021acc23b903d13fa3bfc30f844f2659135e37086eb2882237c072425b8806023c4f4803513de00544f68a0513be16cc2a483ff139a0fec4ed838304b6135c93691bf103a1aac30f8e990fbe280c7d79069140e0b9caff44d78806277c04789e907fe273422a81ff83fe27f212dc403011e27a450289df002a27b450086b313fa096c227932d092718a43558a0284b711dc2d98efe806b100c5028035080607744f0808f07fe273445e88bf0926187c26b8a0304b64d2a26bc22d098201d427982f32881124e201801513da023c4f489df0b6607744f0854907fe27341fd89db07061d7c434881d10ae124c501913100e1124e50292f503fe28020eec4030926100c1ff89cd0d7208044fe408f88060ffc4e6934b0806023c4f086b5140a1ae40ee44938d6a281221bc2f70c6e537212dc6230c4a27f43408a00827b0214172408f827a100c45e88bf07fe273400a89ed07a20f642c989d7137a172c04787270e5e1cac5008a07055213642fa849308c6116ca4e83c7083a0394a209606811f04f41ff84030b26172c4e683d9137a0f444eb825b13fa22f445f8437140a135c501808f0aee15fc2a98555132601dc17b945089b30aa439e862f10da136c2bb857f0e46154c26c899289b7118c22d949d0066136603b82f704c5135e201825b271d124e89785770afe1c7c39185530aaa264c99e8077064a098a21bc403117a22fc00a89ed06da14d438489df0c3a1a0c35f823d1402524c36e84771406281c3dc88872715103625b867c84b704f420183ff139a0f642c989bd0b9609e40cfd5ef0e3e443a09ec403117a22fc1ff840d027a586c0cf8279221e2f8c31589930b25067e20183ff26c904f620183ff139a4d2c20189fd07fe27341fd89db070600544f68437027a27bc2a685ab0d66280412d8a04827b100c00a89ed07f6276c21b888b0cd6281c4fe8403081a0fec4638551117a22fc1ff89cd027a430c1e8859313ae1ce40cf84630d5a527450183cb09820a943bd95f3016602140e4908909e504f6201840d0aa204f221bc40313fa10344fa83ff139a0fec4ed8383002a27b43f48437140a096c50089df0c42110c4f78551092655740ea813da22204f2249c9fd13b6101c204840f13ae281c39c81f30279110e2db854d207910de2018034881b100c4f0840d0d7227f2206c40313c21ad4502840307fe08044e6440b8726407a1f1c6bf22f5) (q (ReplayFast.packedGroup 6 0x10c2c189470f26200c030850524523dc2030ce79092e1e8a021c64d1aee31446b38091092e1e4410d82171aba5944698400f8c1216bc007400980ce013412882d30562022c06980ef0b5e0d142d6968501b20024304800f8bfe44bc967400985a60134045810900123a0408f8de31d7a394c06b8fab01de16bc330800f0a0639ec0bc842d1ccd003e033804d05a6022c06b8fab0412094415880ef068a04240048d6d023e378c10c903b195e024403080cb0cc21cf40c783ad01ce3af47b888471ed2024c3d481151b5608d468e81f50cca0edc08c4009809a0b4c0458251056203bc1a2903b1d7a5a1406583ad0212039c08f800f189a31dc6598c9b195a018410c860b2b4e1284296881710263dbc423800902e5003e02682d30116082407783451d7a5a140658109023e003c6b184a109c234ec6b780430122182c05386fd02821c2448140a7831e354472581b709c241ec6844043801e013416982511d7a022c06b8fab051619fc053821b00861bf46a895d31c89029e169804d0116035c7d5806701a6094415886610e7a036408f8d3b2ba60eec1ae4043801e03bc02682d32076022cb4281090436010c6b195d31cbd010e25084e109ee2c42007c09101de16bc02682d304a20ac41048ebd0116035c7d5873d00ce1984b4280cb031e0eb4073811f00c205a40078de71b9a376c27f86fd0942138402185291fd603e440a82211b0a1ddc6ea80a7076e07d408c81cc801f03bc1698ebd0196047c007842f0cf5003e169903b009a022c073825105620eb4104818f01963af4b42845901de182c10c816900c2024427f8f690126211c3c18113001e1dd43d488130f96418c0fa820b1a323424250852c841701341698ebd2d0a082c19c8309206a10bc725420b81de16bc02682d304a2022c03380d32d0a082cabd92a284170b4c10480ef0b5e013404580d71f56019c12882b10cc21cf40c78ebd023e40ec1c38789023205e46cc86f71b520c3410940ef85a6082475e811f041603bc0e28e55085e3792077c439041603bc02682d32076094415882091d7a022c06b8fab0196063c1d6810901ce047c145867f043a31dc6598c9b00020864ad386fd022a24d47b4421d8872082c07780cb05a6013404580d71f56082412882b10cc21cf40c783ad01ce047c048848319d6379c08a84ff1ed208741108d8508923752241c439041603bc030804d05a640ec12882b104123af404596850196063c1d680e7043211646908d191a1213fc27080431f1e0c24186833919fd116610c8091022a20247b484ff0f5510e610580ef05a60134045820904a20ac41d681091d7a047c81d8e53195e39fc6f181c51a3a4344184830d067238ea105c2d3009a022c81d811f1d7a0424b42820b087232742178c7a88730b4c026808b01ae3eac10482510562047c75e80e702120eb439e866101965a14077820b0872063c048845919de37b408a85051ed208743ec84491b11116604882d30412063c128804d05620eb4045810901ce3af410c842f1cb6342c282963c8873071472c842f1bd5082e07780cb009a0b4c04580d71f56082412882b10c9a039c75e811f2076082c21c8459092a0fcc3ff8edd090607142178c7c89070eb414580010cfe21d463f86fd1651116621c825105a640ec02682b10412047c75e808b01ce035c7d5864d019603bc105842f18e910e612882d3207601341588209023e3af404580e701ae3eac32680cb01de082c27e86610e7a063c1d68091086610e40e2842f19d204547b4821d0442360c6e98449a3d20fb48f54439885e377a219c3f308921fec31d8777203a0c2481a420b809a082c0e28e5d1b9e327c7278219012212543c8420b831e0eb4145863b041600046388c990fa621d2105c4fd012211246e58d07043258f2077c04d05a6022c06b8fab0412094432681091d7a047c81d84390866082c69a8c491aa635540e2828b197619240fe8d4f01de436c1f9420b809a0b4c04580d71f56094421c84330c9a042481d828b0c7619241058d7718aa35ac224c4e10086125421a83f30fea1162105c04d05a6022c2198109023e082c2178d3c841710e4169804d0116035c7d582510516192433f8433023e1bf41058b29092a34e42158d588417019c02682d30116035c7d580d304a20ac414586490cfe10cc330873d0212036481d83b723d21d8c27b820b0a0e2d0221ccebd05a6082421c8d51037e395221cc2d3023e10cc2178d3a88670b4c1048ebd023e574c0df947281973af406587db06420ce21aec763040e1c320bcc251009a0b4c158808b01ae3eac39e811f0412574c1db84490399033e06c80d3071e1d8c103944708321c32065c4831186032c19c8767019e05e219ccfc707f23a7a0bccebd05a608240bc8433037e1fba065c067009a0944169808b01ae3eac10480d30562198439e84831f8e0e1c3b18401118619240c781091d7a047c81d81690f1247a43648e951d2e1f9c3b380cf01960cfc19c8d95191638c46e28e2d03f21e5407740cb8196063c1d6903b08721fbc0e285cd0c120d746508e5b1ba2394468784e120f51fbe72e83331c811f9e169804d04a255aa241c32109051f4e3e9879289070c24169804d0116035c7d5820904a20ac41d68ebd023e40ecb0180cf087205e421981bf1bde10bc72e443988720cfc19c8dc51916) (ReplayFast.packedGroup 6 0x13fa1bdc337086a0dec1d1429783e60a5c0a747ffab9e1d523fdc15722251fd61b2836b01c91fbe06b82448fcf036411f47dba4b609123ecc4c1199d1bae20e86ea881b1c7c391840c802f324c3e481510b9608e42bf861d00aa13b48f580168f43040405f4007800e1e82280c0070a0116b600385ac8233001c08c4763800e1d8a3b0c0070ec1081e003820689f7001c27d41d9800e0762113c007044d03de00380f680ef001c03b47d5800e264a04bc007012d1f4e00389788d3f001c34f47b1800e1ec23e5c00726e9179600385e4882b001c20a434f800e0d3a07ac00701e9109e00384268f73001c94547b5800e50f21a3c007068d1eae00394be877f001c1df40c7800e031a3d4c00729251e8e0038f748f3f001c8a8479b800e55ca3cac007208d01be003806e8f27001cb234791800e53423c5c00729811e2600390fc8f07001c90c477b800e4c223bbc0072b6d1dd60038f728dbb001c36e4769800e51923adc0071bfd095600382548e27001ca0346c9800e1b2237fc00729151bde0038f4e8d9f001ca20467b800e527233ac00728610e5e00383968ccb001c946460b800e40122edc00710e514b6003916e8a53001c8ab4527800e3ffa284c00721d1141e00390ee8a0b001c75140e5800e0392019c0070065140e0038e9488b31aec22c44ff8d76295227ec2df0e11138617c814e89af18d4a0144838f721a9a240d593079111661fd8a5488730e3c20c910a8537001c36a8921053610e422b82f31ffe3c2c3bd44578daa130414d917b04c21c64224c35103e510e600380e301b21dea21ac6bb242510ce0038c6f0a6a3ffc38486d50f6a1b72218c71d0e420e2c216c1f31df25562091c1db02450fd618395cd06a21d521f9c24107e602e207fc5350c3a516407f904304820fce00f8ece87471aec3568a5286f7001c63785350daa49f42f987090bea122c9ba868d053a0d76317952886b7076c4718345a21256a219cced12a510cde59082d38d662ca2158c0070bea43bc992429786a209843d695ac829f42540a7955884cb3ccc36d87350c5e576475a87ad0d0647a2123d26d1e06176a11ac02d2829084e11a871b042508d626086290d4e0fc48884221800e44440f484c107ea17943528ec90a72087605684f2843703048e3805305210866a72821782020de210ac21507ea444210ac4c100ea1a9431790548427001c1fe961d0c5201c403a846505fa0fbc3b14205962e115c59041fb8e4a06be003867483371b84ab34179800e09bca1886350ec505ce122907c829f18d4abe413b89ae0cda08ac79b0a89038622d857681bf0e6c16e40d5a956061a036c15d0af101ae31292f480d31c8c3ea40678932378a01cc2972b8206bc0cd8d45057a2f0a012c2c11a8d008e2ec84ca80431c8c2be4017a30a0852003c06d0046008400380e101be0354012801711e224141ea88c907f2107c47c8409042605e424c849d027600e423b89130b8e1724237891b0d0a100491a8543048a375a01cc06b00d2019c01289270d061a043ad81c9022a00e209dc06b00d207ec6ac406daa96001a010c0072a9601a4033802300420742011c8f107ae22a2010c2230042001c0348067039e08e40978157004617ac2f983f9117a245c49c83b511f1008e0978007120a244c45e890f0a9216cc2b483ff103a209c46c87df0f4e08141d488f101be0fe420f88f908123a4c1888e088043001c0348067029e03540348067048e01fc454400791ce01b4034806b1e0a0f14203806707b622a40e781d1025e088c003920f004623e411c85ef117a245c79481db2c4e1e7a003c06700da01a41ed88a903a2088c0e7812f07b223240358f05078a101c4058021002e5174003893926f6112c11c837702ca15dc3a4844f00d6019c441888b10961f5c3f8843106b60b94132864907461c4c491406d80d201ac78283c5080e01b4a2e838f07961c9c39f92f911ce0f6c45489391226172c487813b0ed215242d7856880db239c48283db1152008c0b9891300da01a40358753078904ee0348067025e04fc0e48239117901b62e5890f0a9255442d7806d00d601a4033931f124e185c79181c9105604bc92e4023a41e0f6c454806b00d20f14aa880df00461bfc09d875308060bfc46c86a30d6224ba109c06d00d601a40e3420b876638520fdc3b31c39071e70f8d5a82f301ac034806717f20ecc5e3417380d6112c2f9945c82830b0c5f5411581c20354817411388aa15248df40f98c5e1b8498f40ef85962ff2067c1db27b1032e35086a706a656d2053c105038e279c2bf4093883207ca021c04319bd024604881fb03f233ba048c00103ee31ea030c6b316a9010e63581fd03ee315a007c6ab164d0026284804d05a6022c06b8fab0cce0022006d4bd152d0026128804d05a60ac404580d71f561cf432682090212039c06c80d31d7a047c81d80670cc2032cb4280ef0b5e0d142d6800900ca010c24d84fd001a003c0308d4f1a72312c37e860b012224a436788130e8659f43038d59076e1d8a030c49b07e610cc7c48c49188e205c305852c801f31542198d6a801b13f424d800d0b0612047c48817001e149c1bd852d0a4e372c2708c7080871cf4326818f01ce010c69e8ddd18f637b42c18435092e0244282878b17421f646c491e9019e47aa021c73d0c9a063c1d680e7019e))) (q (ReplayFast.packedGroup 6 0x2e7c24c8c610002068c0fc8cd48f6b4c1c3da8032832f47c43ae41938326065c0d14bbb894612747254bb5976a2eea0d1cce9093233aa0cbc1a3032e32fc24c8cc097ff18bc62d45c194c617044b2416f8a7a05ba5fec8f505922fe66058e59093a39525fac627128d05be4c48b1b15a205bc290cb291626148458f4a8984ea19245444bf398f225325e6c6d306b90b06316864a8087010c16089b89797304424a8c129793199c1724bad894e12746584bab9da245b4883451fab32147c3b34697975a2eac164869696eb2f245ba8bca97572eac6034bcb979a2f2a5b4c0db132504ee5b4813a8d2f2eb434b4bf185221d6c3c34bed9d162d045aa945717012faea7f8be98ece1a325ecd29111fd2f5600186a292030d4c17f48ff8d461a9404f81ae81df03bc9108bf3058a3812077ce1b01de37e247ec059130523d65f98e11093a3832466c05908dd22d648088fd11ea233445a88dd11fd2e362d790c924862e325e9cbd305860b1c6054bd397fa0b3c70d426b84d62ff25e8d16d08992f3e5b192e716a51dfe017801f02bd09ae71384991c5101f603e877f04d52efe31286c121c52ee624580d09763111476a84b6975f0b3c16682c71be51a5e5f88bf50d2e2fa25d6c2cd058e37ec6f886971bed2eae606869717fd2e8624880d0973b300c24a8c04971b300460f869718312dd625184991ad916ee4ab85bb14612dce518847714712da65b485c30b6e266a5b4c9a70b762d6a5accb810b8626d2591c66123d12c76390844c962328ac2578a3290a3214440e422b93362d6c11589ec961f27f45818ae900822db2582c51d16812bfe1ff8a5895c711442544ae188ee12a256ccecf2bb52b4e5f1963708c2540499e8053000e586c05c80d90206134c77a4acb9f06576a564cc6f0dbe031a55bc551149e10f42f44ab5871e231c33d4ab3a29a2ac63dc878a955f3d0405c85370c392ab61ab8754954f58dc5f1910f028e05543c44aa384fa449c88d4aa19542437a010c02107552686b1b815713412a8614180069533171c85143f38b92443429a85eb047a0fcca2c4a838b922a0a548d10d1e82184a4eac62713a92a261428006950708e48864a538f961c22528d6372c36218caf74969ac6e1184af793ed10c5029e2e5857f14a2029c4b44a518b9615e40e7855503192686230894f144e26842be4a4f8aa2510a523c62718b525be22f86f68d17189434548e391c6057a4a0c96f12810bd628182f52405253e8879637129e2f8a112c627044910ce2f78432938b1cac4e246138a6a13da1dcc43f0c2504961dc8124944f154ca1c47b187261ec212ac71f04a92886a00964893e30b64b0c434386864afa4e3c38729b11ddeb0e877680d71cbc03549a39346251411989f0928325044e34a0d80a24cf2504c71b081927d6028804b153a0b92454c897115213324c5c45508a6262a4f9c7251fde15cca9b49ef8e4615542a98675075516662cc86bb148d02d605a805c93d718c4a01467d81b605da1b3c3670cf927763919439071620f40f186f693b7154c41e49c9854627224eac7350ec5274e2a9850493930bd413149b999c231646318d7a934b076c9f949a18aaa14124cfc99f14a21abc529499f8d621af4587499d8b8e153c07087d5235101e6281807886f70e141bd499981ae526a4c9c2510565263e36f85cb018d243e323890e930f1d9c3c386e70995260ea33815e92f3049c1e443cf8e721ffc3aa8357079d25de390870a92eb156c48b46df883a1b7c8f6487f88be21fa4b8c55504e11f263e493ac92db3a64468427184fe09c4019496b8a0624e24b4c1d31e6e18724a7c62b0c5a20f24a3c7190e421c7c32f870a928720ec282487f8c4e119c43f49398faa43e249ac53b0a664232497c629291d24a68ce94990d452086ac98820924f060c38549238d5e512a48dd467039d245e39f951c922727cc114822f1349243e2b78724920b141431586c89207073c0e68085048923e60e7811f039923c647584f691df171c03d42258c560892476c511048123ae29c853101c9239e06c824491c73bf4a33401787fa005a46fcefd291d2366a068240919310ac30748c3881e22f61179138916700c400f82889153144444b489f84c21a9244cc1c913ce15f244bc5512be5223e2a8872490ff140c3c54879aa92220a43ac1bd079521ce20e80e490e308dc2b04417882e03922edc01f0bb520f60ad883c90d3218c2bc857708b61f52431c5530a061f54231857e90bb18cc38f86310faa15e2240c38f25721204b6f447d89de11f4279484d8a6a1e74aed484790f6211a424cf010c39211e23690a2906f154441b411d823a07c241ec14b006520ee1c995149073079428b4837a72e413a419c761077d208608d8c78903705f4019481990da4f6a40bc27b03c1205633d87248f6b15643da43a3823a057a16ec3a305b910562e5841490271714851480f89921a822f0c6e30dca03921bdc2e906f511668c7830487d31b5414b426584ca1a3219cc6d50e6a18bc19c95d886f712bc2a681db07d2178219bcb2108b22c8419b8af506f60e8c54b83830d761ab435c8a55164e2c4c201829b13be005458e8b1b026215347e18b25106e1884979437b866e2c842f786b906f610cc58948098a2a12da219c5f5086520160be87849007175489244358f3e0eaa1d1cb2107fe) (q (ReplayFast.packedGroup 6 0x46c401d83ab071213641fc871d0e461c8406584c113960e2c1c68c0d093913663db804f010255e224ec2dd0b3246c4210817300aa0ecc3f782ff1d72111e5e486a287674684124c9fd0d661aec4e0420b9a26345424e8bb282e7130425d805d015a1f745ba80e5021753945cf403b87f21084085803b0a4205cc37692cf0b9a124c65c8e6e82e7148401d81f907f21084200855902e63b7c0e282e303874b3ca39417383f2042c1fc840107fe00ec290855902a605140b991b1035e0b94a72818d1d7217340e8407d8f6e3b6c27b403b87fe2964290810b03f246c41fc842107fe10043d1863b0c520a44232845d19722c3c0c78145006609240b984470386082c1cd82bb1c1200ec60a8edf05c651ca01dc03b00f9070e2008521088e0e9c0fc91b107f20ffc08587a30522119422e812f19722c3c0a280330c5205cc2d781c30b3a0714635875d095a13041d986b714a9111e0fc91b10a420fe41ff810b088e1e8c148846508ba100465c8b0f028a00cc31481730c7613542108c0309b2082e9f4895f252a3b7c171820a89b3092415d8e0909b21edc1718ca90152391a26ccc2118d613641724c0383f2042c29083f907fe1e8c148846508022c3c0a291b108ba00cc31481c512bf31ac3ae84c10c0505ce7488172876710844fc83b312bd2c3e31484210486175c9f084b514ea5394a3947a382161a1a290c10b03f206b64a7868682e7300c47f835717a9042e0fc83f907fe100434081ad0a422964210868105ba32e4317855902161edc0429579056e2332085c5cd259e05cc83e810b021a2e7c61045598eca1802290c3f907fe10043008897098229ca0d6c3f9074e07e421083ff0802128465c8a590e761a0425882dd236218bc39285590aae047429081ad02a6301c44682a309f20b943db808509ee1e8c27a44f9a74e0de408784f6835b090c9f084b5130613e402881ad161d1486317873b0d0212c42eb858f038a0d745ba850d179112861d38bff0a41126e9ac84a11cc2126c72f44a1892e128473341f987fe4f040fc83ab071a0e2c390871d0e460fe41ff8c0d12b9314e0c681c8981b1a041488933186629d40278b59a9ca0b92318c9331866157604182e483f30ffc0fc93c08a430e9c1ff83f918b6056c0a586330f7218c476a80db0ab912161ff895c83f30fe41ff8c6903f21a1c314829100b211ac9f8843d18a5111e2398b6b088e12143ae41f998d2318c29e83f908420ffc200815702b6052c12180c10d0e0a442ba8c6d05c6059c82294730a42375c6538da5181a07e2290c5211d162d62636c421030a06744c686bd12c931ae07180d917aa0de412c82e498d30ffc340895c98c70fe465c4c5f832a3562627c98d0d7226b23b7c4451daa5042105c3b30ede10bc10543b39a6e0ecc6e04bdb885210ac5ed8dcd0932372a2d4c11101c9169e2d485a694bf38d4703831119451bd637a8c4f14be0d5c1724c5d9db61872379c9b30d5a26b22aec6f318b9079e0f3855d099217a262ec09d084224c446d88fb127624dc65c8e3898b3221c96e4b1d8e462c72615cc2b18722e2a62bc27d0521315631a82b7856e259a629c75d01c629d237ac0d701b21bd2628c63514d9313e1a68378989b14fc7eb808503a5312e1708b7498930b840684c478d3a0c12621c085047a0742620c5b3169930fe264844c82e717340b94c398d661ae45a04909987230ec5a648d38e3229b2467c90911a6233a61ec6a712021a8261dc45108aa2ce261cc45308aa2cb261bc8db05d223ea61ace8b0a4130ce148875b0195130e5138a692c42130c960423191ee08c2618c97d136e25343f689a694cf08a45334c2f87ae2bc2616d1a114cd30ae35a86b3167130a638f962f0a05307e0d786d3289907e60fc894c9827228460f4bc7982630320d0d1a1129906760d08d5f033a30520d0c1a103662f1a610ce6d182a12747344c1f81ba180a60dd1db112d30662108243183206b660a81ad1bb130661eb830a982f259435889b29827299c609849522f2328a609cdd50332356a606cd5d0332375a5dac0d705712dde5da8c1496972d2c0d68199178d2d2e69b819d17b90e261c486f7056e2d2a5b5c48d213a11cc071889e961f46bc4a64a6f8b862de435c8b3294db3fd435040c98eb63fd40644a69805e296a533c3d713ad298660a84991cd1297e1bc960e9497199c3514a498d4627ee74f82e4937f26cc357898c92c32c3c5a642d78d6e1acc4b08a4914be299c53682d7137d26ae4fd89aa92c7258c4e08a4b14c229bc16b8a6896971c844b386f6966f231ca8b80329603244448e85b1122929d617f8bd494b71324b10404196aa2bc45028b7100822c2a52bd62f040d259e25f86a692bf2b6c9898ade92bb257435b86b50d66295a4aec95d14ea1af459b495d8d721aec52d495b8d6e1aec5c5493f92b624fc4ae895f00be259a4d5c6b70d7626aa4fdc6b70d7627ec5bb8b0116960b5c5b548a5914a1ab4453433f867e3932605c813029658b47f791f6908f1714409843b108d301e84187b4980746c40d74b9f8cda0b924dccb9f058e26e2600cf39141d2eb65d68cb497e716543924bcba5422fca021c043173d2ed673684a31cc52dd65ba8bcb0932128c7334b759cc2303c24e8e5e832306445ba47b58c5e1ed20c9c2750c4e1ed20c8c19317be06445da41a3974a) (ReplayFast.packedGroup 6 0x33b418b8da318be045a0cec2dd0b3210840ce85352bb611cc5ba419d85ba166421081990182185c09a40c18f424ab4060870916ea007c84e419992120b7209acca31a22374c0d28388817f0b7421082430bae32e49f08d171cc637640d289a3129a11540fb81fd13222604878897a80fb012c1fc84210802042c2bf809b0132034c65c88bf0fb64682025c40100960014342808100fa04d400284a50752012c342807d074e0ffc20083f90aea0b7402c84210b3202fc014803120ba14d430e8aaf2c4a127c2798c211eb612cc3f3852d033a1c24a50869d12ca2e8c64084a71c6d02fe2ba814b00b21d6c05f87411fde11b46378032817f166421090451816067438c8a6d0de501f6025840100fa02063bf88cc80fb012c02c84a5000a10041fc814b0aea01f480d808901b20dc40b38709294240ac301875b0d3a0a6460d407d88020fe41ff804b05ba001403e905d0b3215cc2ba9045084206744d683270102444437940818d7624fa03ecc130aea052c02c883d0eb6116c6288c1714de3062025c40106ae12d43bf83a9000a1a1425283f908420ffc16e80810f6e012c76f807d1db64a5404483a301ae534c17f8599178e0662040c3f9000a1a1416e84f908020d5c25a877f094a10841ff85990102174c247817281030fe41d4868505ba0e9c1ff84010c9a18e4182904501022dd484e95230b1e1c243d0819d0331020629a853b010202fc0cc464d96d617860b9861516e913e62008357000a1a1425283f907fe1dfc21085d719720b742298b6b02e63b6c24d4357829613e44098189094a1d041fc8401000a0ea434282dd02b610841ff8357197217843268a91033a26fa326d1410ae22dd422c8535002602040cc435789f2204c002815b02960e9c1ab8edf1db60b8c044861d0e12034c2b88c1e86af129427c88130e820fe400283a90d0a0b740ad814b074e10841ff859906ae15dc0b9855316d50d5e2d7857106ae1c9447f809d035d178676d82e32952022227cc00509f2156634284d987fe07721abc70309b20b941ab825d057113e6002868508020ffc27c807d040113e600283f9197215641d4868505ba056c0a583a7094a10841ff8c13035e13e22acc5af214604ea27cc4d911fe1a8474f847305ca1c1c5ba44d98e022dd45bb858f22d912963418004894324246278c0f034e3442229ccb90842175c12193e1182e299c6ec419992ca26b44c6845314bd06560ca81a5033232f20cacce7032a34da24fc23f0c390b5e4d582d712c5111e086908c871307f44a64379a9ca0de2153ceb905c905ce153817314c100ee83a84d908d1001601d80050ab10a9e72f8c0f093e398a124c497088d019672f8e651c0e328c6d18e1d1ba601947b2403b87fe092401d8a588547119c4b7403b87fe0fe4151862900760eac391871d07160e34606403b854618a4002803b220e033628c875c807701641d382a30c520334002803b07fe10041fc843d08d6139c25d84c1054e3b7c30e81c50ba6165447e42a78c520a9c25a83890d46096417d82e50c163ae430e85c9288d0e263f28003053e098a153c62912662d6453a42a3800a1a1a066c00500760ffc06686872c5e1184233845f0dee0eac2b98135107a1c9463587410bd6065a124c3ff14b2001462b8686800b001457f41f9a9c230b209ac1570aea3b7c62e410b93de15f2040c19d0c362d2a002c03b07f20ffc841862f0d020b74002808104de09ec1d281350f6a3b444ae82b708de07e417083f908020ffc340859908420ea46258e5f04f6004c607849f021507e604082e107f2108401d868105ba001404083a504de420c13d87b507fe04d476884010b3218bc1d4895d056e11bc625801302e6042e09a84c10b3207bc0854173894a125c608410b884209240d1861b2365020634083f9007618bc84183ff08020a8c1d587230e3a0e2c1c680cb18d20e2425d84c11396020404194b9047a1784072810b06b90206317808102e6061674f8a4a82e732e4317842102e6203402782e529ca3ae40c281a1a33e06820b9c2dd197218bc84186930c9a108415d81731c3a1edc15381f881030b7465c862f2106108422781730f6e020465c84210c5e420c15383b38bc21a8a153c2ff09660eca151c681000a0fe401d862f21060ffc2008c69056e2334153814502a600cc44682a309f20b943db86cf09ed111e6ea842f1c890a9e317807d09420a9c74f84f9088d128603e8b590de907e652f88611c69001601d908307f20ffc0fc91b913de15f4002826f026a1e6cad284bb0982181a09ac62f026a459c353400583f2420c4f7857d007646e41fc84150c5e10841ff840107561c741c5838d13ba032c0c491c70eb63b44027835d17921b9475c90bb233e00140d041f987f200ec841841507fe10041d383a90942056c0fc888d0546257484184150c5e1bd42b9865d219e45ec3eec4bb0c0d1e8e57483d713591bd627c807d05c907e631790830a0619743518e9f05fe538c06b947480770ffc01d827d03f229ca2cecb0305d229da26cc46f0e320ada0fcc03b03f213642acc27d0d0d148626094f511b113661d2827b04de0fe41ff8c070c5e30f4260860083f307e401d449d985215f20fcc3ff04fa257201dcaff00760eac1c5872103f246c41ff840107f20e2426c849d0dea29d435194e513f5127620083ff03f2)))) (q (q (ReplayFast.packedGroup 6 0x49c412185d12be217ec24787cb0e120b7429f8bb502f510b600286d5217e107c1a895590c6e1c7c2fe85f90e6e0fa493e89210f964b0c23d82e500fa10b48104497800a1b5427e826f0802125c170908920f9126e29a85310bfd126613784570932132462844998bde1b5427e89210cea05142fd8c4c892f1b5427e8473092e11d462884c52061125e29a85cc88eb0fa423a88d288e717bc2e6413d9242131c3e5813d01c910b61fc86d5085a0eac0a981c5028a23fc74f93b505fd10b638e8721085911b631c91d288a719f4b17818729f50f5e1c383c722260fe47e0834287131ce420e8fb486bb09bc3b08a5b0ce90d5e3b182a12812098a16bc5f305ad0d0e1e58335a52a0b92199c1af0066478c35086a70dd20bfa18bc7250afa110431c4297812a523a135c20b0c7200cc39285732a4d099ea23849e849327bc00387251dfa10d210fc8a1111e448c77e879e8417116c8f1806283fb1ce40fcc1af0e4a57dc1508502826b228409a41f78c5e585a0efc01309dd068626f81a11d25071e768835c834f1b5439b85f9052d05ee2348edb00fe09ac4d68707131604747278c1d02f635a20d2c3d712c9068617381d50ce506768ed95f4832b4d8c5c44189a942173a0b3d363167d04d60d7888e823b2f946e78def1b8637946ef917709320d0a033cbdf2476128c03341178c52098c5f840ed83ca06ba060c9ad169a2db4581953d13f901964ad84dc80972fb44848e7680432eb45d44005800a1a14002804b00ca00841ff840101da1edc0418085018214d427b89cf0481030607682e305b60b841ff84010f6e03041fc800500960084032859905ba1be421082bb08d2242408e8ca31c0e38747218d1104960cd418b82670fa23d9a076c021000a012c03284a501821d041fc842105ba0ffc2cc80ed0a6a07741ff83f902162dd408b807d04f60e9401d4117874e12c2076c3ff03ba0fe421083ff000a0084032859905ba1294234810b0bc1030620083f908420ffc002804b00ca04d40108599031e12942e480c101060aec17082db05c607743db84690b920b740c784210736042c24d870101da0eac85d908928e606246518e071c86368c6888317022d03b623482dd0b92108424d87b70b0205140db8edf02ce23fc10f9473013a141c1988189194638747218e5f1cca03b40ef418985ba108412441358b920fcc63780e98a6a187411e85f10f52294a060c2dd0df20aec23480c102e6042c28a92c3121200c40158ca3181e0c143e5804501d238d4721877106660c347c2411d838a3b7c886890908d2059c6518e6322f227b42d989e880cb00141ff868503ba0fe420083ff000a008403286850b320b7409a804b08421a0c085807d04de09ec1d2803b2a4e312c00984f5097e00cc17081730b9a05fc2ad94a3025a1fbc3ba407d87561c8c38e872107160e3415b962f019600cc25d80830f960b94748950305710196002868507fe077401083f905ba1294025807d038a3b7c0db83ff08021edc00283a90312054c1d3813509aa1084085803b239e047424d82db05c61c04a39806527d2125c0e3407d800a1a1425283f907fe001401083a90312012c0a98145074e04d421082dd03ba042c01d81732a4e01f42e641898d0a166209ac3ff000a1a14100410b88e62dac05fc03118a101f60d7858f16ea1c043838a488043012c002802100fa31bc20a407d8042012c0ab83f9080201f405f82e1075502fe21089dd197208c203ec3f9000a012c0ab86850042289c8d483ff080212943a0807d13de27741d5872504de18e405dc5210c0101f649688f703910086002804b02ae1a148d483ff08020fe401080bb20ba56944f784150af22cd43418741086a1c84064807d009e314a03ec8e7230500860ab810b004215fc069892d0fb60b840e4404b817e0014342813500fa0ffc20081890a6a012c3db804f191d012e002804b0d0a04d40c4853518de0fe41ff84a5017e01f4200819509661f9c3e084f3087a11bc00e827b057206663e582e4832b14d46378599084244342e985970be217ac3e581ef0e12068402a80b908de528422082b683130fe41ff80bf000a012c342859900fa108420082430bae4f842298d171bb206944a681fd03ee32a46d38055242a00ea05fc07d000a012c342813508c6289c25283f908420ffc16e80bf237231bc29a94450e82062c4f786f70e4a0eac12b863909fa1b6434c86ef09e60b847cf8599233e25f44d7899b08ee071a05fc07d009604d42318a27017e49bc17080d30dee0eaa05fc3f907fe0014025868505ba01f42cc84010486108460989ef0af216bc2ea8c31032a02fc2cd88770416069c0d28bdc826b01f402584a5000a0fe421083ff08021a1405d905d2b4a11a42cc89ef026a46e43a084350312013c937846d0986511a0c4d1b9031215e48e386170b4e253485d91a0826b012c03e80050d0a0fe41ff85990802471c2108243017e0014025807d0d0a11a405d89ef0af216bc2008c30817f07e40ca407d800a1a1403e804b094a00141fc842107fe100416e80bf0b3204d40cc85352bb611cc24d41998b3206743db82dd08420b8417181991cc6328c7038e43062e17020cec2dd0b321084250413587f20ffc252807d0b321004002804b017e10841cd819d0f6e0b841718613075606641c68d11026a328c7038e4303d6) (q (ReplayFast.packedGroup 6 0x5e415281832959109e28887ca85db2d145a88477162d092600282ed1db61dd2102c387222609bc13e827b049107f625a81fc83171ae45a1404b8096062a044c9090409012e025800507fe022218bd2f1171d04f615082a514e9012e1ff804b027a069c9e0417b870e444c0b7c26f062d04f64f2804b027a257439b827d0c52315c213880c827b012c4ae862918ae5874430408981120802025c3ff27820ffc02540c3883e07ca025c16f0186055c0bd813d0bde012c2398260809702240ab804a827b05ec0b780c3028a055c0a9843f0daa248424b88ff098606bc74882fb027a1a8221fc17b02de030c0a2815702a617bc025827d0c52315c4b793f1087e24cc619871d0fc905ee0b780c302a6055c0a2817b04011266581840915d105ee62b817b27e21f9a242c5f50f96039429d85de890716745c440c383160ffc0b780c30112444c2418485094a11ce2398498894b030c0b784850bde0ffc0448483009512161ff80c30e720fa404486868907205c39c8387090612944474483870e120a238c58f00650de65b08b510b622df2025c469066e4b3c2e6853d0095030e0b7847105c6030c34342e387fe10c424b83aa818711c41ff816f04fa18a43428c572236203c9f88eef0e461c742e6863106f20b8c061447187fe11c4100448387fe0eac137827b090a257c24184a58e3e18d48dd44858e361c642be95a50eb61a9c35086e922cd11c662b961d0546446a1aec8a923c6225a19ac7392c6508ae49888bf11f6236c48688dd123107f63bf86ee82df05bc0c5c3ff278105be0b7838707fe10c41ff893f034905ee62b8987087a1e1a0b7c18b075205bc0fe822b03161a1c2f785d124e2248425a83ff2be205ec2fd83350f96321452e86b914ed062e0fe816f04560eac1ae83ff26e60aec23885ef08e61b54490818b05aa129c84a824324e217ec3cc84fd0712563c63c87cb201e19bc08e447182de08ac343435d84f64094238802b06b908ae13e8c572a7e0eaa0b7c3ff040207f41ff827d0d0a2eac62b8089075615d4ac385ef0486258c09d853d02de3a2c73f8deb045611dc48941fd87fe24b40fe84b50efe0b744b7848483fb24b41ff814b02b6129446781fc894b24b41d4892d0296056c09786d1035e0ffc4ad86d52ab21294350495b8d0e24b41ff812f0d0a022449f895a925b0ffc1d5827d040104b61d5827b04de0ffc4f7812d0665242e4969635117e23ec48588f280033184ae380008de30ae43788aac834b069452245bf8066036cb1a87fe86fb2d342df8b78841f083c1be861c93033a847a4875492f7175c9f092a092df54dc62b4963985e26d24afc2ff1df2038c374870c91570bfc77c8efb01c61c323f2cc57022e54dc9f8843d0fc91b4645f88ab11f623cc368891892b729344b28a4513861b4453540418e960102351c6a30d4a18d4265493f8d7a1adc5a044c5898a1b9c35048d9a67a014400980b909de036499448d38e721c942b085ef2362537401948cd84fa444c0a28175054200cc43bc5f323611f7602c814b0ae61c944678788863f12d43b287dd1879065e02c87251306519c15b82a128560d0c131856106f20c7c0878f26811309f48898c5700b210041fc808902ae05149f8833517e102261c3827d2226315c31489f30e720164342961d080254fc28a845f107a065c06c808918d50a9e37386e90d0a58743c38e9101ca02140c682a703a1218615193d490273fbc92f480f8e461c7406585ef2b65109e02c86292c3a4fc477784271865203639b83ab0e4617e406585fd23e11f9e3ad87e585fe1ba48834775806619d4150877485db1cfc1c38033054206a41e340ad88021cfc1c386df0bfa17e446f91e501ca1f2c47584f309de1edc056845b006619d417647d18e7e0e1c36f85fd0bf2479423e88eb0f6b006426f479b91d613ba37acc6f082a10041c387390dea0a8413582d5222509ae0ad814b04d503fe20085ef01fd1dd638382e48ee302e408081888ebb14d439c85f520ea13bc8f185ef09a51bd639c876d1dfa2062379c42322310ebe8e8935f075d1bbe31c930a8d330ef40e8464d85aa1702301c453056d1796a4f80b88bc314d42a28aca8b8309ec13783870e7e295c1e583c70c6a060c33e86748b4f1ea43514177a23205d415281768b1f1d8461f45218e7e0e1c20083f9222612d41eb83350a421c0425a873f0b1e027c34c820711fa014427b4521854a14822cdc2e50f6e13ca2ccc47506e24e9c38384f70aea127c300458f89e613bc02890748a431a9427c8517813e23aa1ebc40107ad1456889814b02b606bc1c3840107f21544534883d0542098c17d8423079913e616c870888df13e4990846f09dd13e638493a7007613da26fc02b08de549a15bc1af056e00ca1abc6d70c0d0cd674f8ef929c60cd41e2419991ca06bc1ab871b2be6132426380330542098c17d8423078a4a540cc44dd806613242f244c391fe02740d7880f00650986889873903e6248436a86df07f20e1c40b8157028a23fc1998e9f2b5a0984018942b027a15820c5c3a90315129e36a84fd1332459a0c5c00508ae17bc2fc84310daa13f413d892108020d740c585170bce42544cc8260894b3a7c36a847529c61286018957c88eb1c2476d82e485bb1b5423a83e90e121c64a71955882f7561c3bf84b512421b5415d85ef08ae) (ReplayFast.packedGroup 6 0x2b63709603280a0bcc20f407d8aa2200c45093a91079019e033842f18122eec5ce404b8a462b82002c3f9000900f636784f2800b1004002403b94fe1ac45cb4005809600f400283ff070e01f4056803b01761a14060826f04f6237c26f84408183001439f83870096444c1eb82a1054a0ebc0b788e30efe05ea05dc03d000a00ec39f80ad00fa0ffc0258177094e1934290403b8076156403e403b80760ea401d80ad009601f401e800507fe0e1c34280bb028a054c0cc84df056e06bc01882a104c611bc29a8600817702b403e8685007a00ec1ff804b0eca18042e98081152100ee056804b00fa00f4002838707fe444c342827b0076178405d40ad80fa00f40d280c102f2056c0a5804b0ffa001439f80ad07fe0e1c135820b005209220bcc0c102b6052c02581a50ffa00f4002873f015a0ffc1c391c303f103060d2854f0ffa00f4002873f070e444c0bc91b917c2030413785c1052e07bc121843505a2026433e88bf0b4a08c20d2c1a5009602b426c41a5807a00141ff807d00960e1c0d2814b02b6055c21f84530c0606bc13782a104c61664380869d0e06166a0d2c04b00fa00f4002838707fe444c137827b18520694260911114da0b54861954e834b00f4002911304de09ec614804b015a0ffc1c381a5100a470c15b41a5807a0014889826f04f630a42bc804b00fa175429a835709f9065e11d8b2a80fb0ffc03e8a5882f70164506416f8de60012060c04b02f602b613e894e80fb00f4002804b00fa1cfc0bb84a70d0d01f61ff8065007a01f4056804b000a0e1c1ff827d18ae18a4b0e845d08ca0c7c09e8197028a045c38d82b705f603042958600818304f43679101078a47840dc861c815b012c00283ff02ae052c0ad860304de06b203ec03d000a444c1ff827d00c900f61ff804b054e01f41c38389018200f42fe812d015a06943e840ad80960e1c1c485fd025a1ce48e9815b0752082c4a78639005202b2096c6d5124223ac529403d818201f41c383890e72012c153812d02de00f446385fb075206940fe814502a6137c3e5803305420d0a0fec73911c6016402884f70a2e13d201ec2a700fa1ce4060804b025a05bc1c38563034a07f40a2815307521ce41c384df20ea081401991e3007a11f2102c0310542236413141a58d0a0a9a0b7c3870096055c0a583a927b6253c150826a825b0e1c1c487390daa248409688eb04c213e4067c65f0795030603e838707121ce402582a722261a14137827b019e030409688df088200ac23684de825b1b5449088eb09f9033e22b88c7043e18e426f8762818301f4889827b054e1a1439c8387009607bc25280c1019e173483a833706c63124009933d23c613d2067c3870eba012a060c6850e720e1c19b83630182081404c8915117e24ac47b833a81831a14889804b0a6a1bd436a84fc80fb0a9c06785f900fa069439b86d50626030c23d8369075210b423a407d854e1a1406781ef0182077439b8449009601f4490843109ae556433a871f2125030615380cf0be61a1409680c10d760d6a096c2a7019e17f439b804b0ffa17e42a7812d0296056c1d3820b268e4b0c23988d90aea514a096c2a7019e1cdc2fc81ef009617cc3fe82430d0a153c88a812d05c605bc1d542e3871612644ee412d8e6e248421885970259033e153804b019e115c0d240cf854e033c0d2c68503b9033e1bf8415259e06941718153028a012c15386d5086249f447f8685068a11bc28d86bb149a270c5328a6b019e29c2171c37f034a0a9c34282e303b90dfe0d2804b054e26841bf81a500962684153815703ba012c03e84a58daa126c27e4415834a012c15385ef18de1a1420a8535094a0e9c2fa87cb0e121b543a6941708f91296637841505c61294aed86130f6e3b3c017801f270e52e2252cc6f0d0a105429a84a5005e10f427987b70f8252e2252cecf0f39069615386850f461aec0d244998de2242a1bfc45703b90a9e1ff84a5054e0dfc24c80648883081c01982b726be11040314499902e0e1c02588cd0c56500a1bfc2a70bf2129402582a70a2a01940a28153025e1ff42f983a704fa46c43c4864b268e113c2a3859d16aa0dfc24c459d8d6e29344e18a55294e29ac2ce8a708a2b145403242a7894a0a9c025866f118e17bc2df806502ae051440b8739070e012c13e91b10f12192c0cb856311a519be1538739094a16fc0a2815700ca0e1c13e86310c522962318c8130c9516fe15383872236019224cca0516161d2c57886cd16e10d1624c8960854f0194252804b04fa268428a8145068a296431485ef098245ec2e682a68b3b076c2919132868b129402589a10689163e9c9856a868b2bfc62b844f0b1e1adc5028b6516161d2c5aa8af116e20d14594458f948a29344e18a5514c629945358409068b3bcc0ed83448a2b012c13e911b15461c8c38e872107160e3422e8465186616fa252c065094a1ce402584a714b10df63679458818326b41be80c0894f09f44a78c570c52587422e84651306125c1d544a592c61adc0d244978e421bdc232864a8893260422480c286b74f841ad4473924218dc199435b948a29344e18a6312ca29ac204835a809710041fc804a887f00142a888a102ae29a40a586750a2905e6002838723a2155c889826f04fa05e446f935f2c4105e600291ad222609ec39f83870b82))) (q (ReplayFast.packedGroup 6 0xd6c0bc95ff014e00ec1ab82850e720e1c2b088130e2a077c27a835a886346c41a743af866a06441ad803b0bde17d41a1871f02f257fc375967f02de029c1d78027804e00ac2b043af8d9e00f4284861c86b70ffc1a18335075e58040c8871f00761ce41c384530882430406a846d06b6090c938846f06ae00249b992a118f210c2237c6db10124c7a1adc335000a17bc1ad446d80760cd422981910e3e1ce48898387000a206480e805b0afd114e1d7867f08830d0c1d7843fac0227921d7c3ff066a1c7c01d8739070e00141d7895d0dbe0d8e1ab899310310d6e1ab88b310e106462ea83ff06c60d5c19a835b0322174c00288b30e3e0d0c2a8856f2bfe2b64348419186ae00141ad823711660cd40c885ef0ac106461ab9373007600141ad823703d61ce419a871f01aa0d8c2fa8343070e15442b795ff041212dc19b86172062068c0c8843192921ab44a2435b86c60d0c20a835b00760d0c1b184150bde001433f83750bea0d5c39c83871dd219242e984b71512034c45a87db0a82019a20ac6e10ecd0d8e1ab833506c6174a1d7c33506ae00ec39c871f01aa09d438f8387000a206409c82b286c700ec39c8387000a1554346868f04ea1b7c15993da866b0ffc1b1803b075e0d5c1c38005046e1db420a88c5066910b65dc8336882b0e1c39c8a0b0e490f5e9e985ff06e603743c843af86c60d5c1ff803b0e720e1c00282370d121b7c4c993da86ff00141bf424f9e8e3e5c127437f8ce252621b1c03b070e1ce41b1872486f752641b4d4d70ea90d8e322835686b7029c2e94357a22600ea1a1c3ff07f200ec39c83871d3e0d5c1a1871f10310d5e01d873913010d162f1877286871ce4ad695b50dd247b219dc5c70af50b464de8a2b0146283a153d22317f60af4602403b87f200ea151c70102221b7213ec6d50e6a07da130cb3916da12bc5c44249828a054c019423b87aa2b42118c8e70bfd08167698d7283fb1ba437380e4838f0f54576403b880200ea08bd3632ae100ee01d800507fe07f201dc11700761cdc0618313038e0d44a7f41c7822e00ec39b800501860c4c36a835117d1045e1ff80050d2a001419d403b87fe00ec39a8117089253fc33f81dc82ef228431382a3111d045e52c803b0e6a045c22494fe822f00ec3708735022e05be0028690822f071c883403b87fe00ea020c04115ba1cbc57640418e621ccc5b0403b807601040ee403b808200ec2188064811f1af456a4041807601041d2808e814f447c569408f871a0e2c3908723000a192c232845d0eb61bdc76a868f013631bc2f485fe808300ec1d2804100760e343908723000a023c05381790c96045cb10843d05a1029e390864b05462284115408f800a10c4347404180820e9401d404180764f04390880f052100ee00280a7007601040b78457011d05be01d82008083019401dc03b014e0104002817903fa030622b82a6807700ec0ab80c0814f0014053868c822f05bc13040a7814e05e4020803b000a045c0bb81fd856a092435894ca82ef001431486d505c605dc148955909ce1734a82870905fe3c04848907d0969045e02080a702f200ec002827d04c20ea411d8716814f05e4020803b000a029c1d4894f0d19029e13e93c0808309bc01d80c102a6055c0a28041075217bc05381170a6a31bc3c494590c624e9ca98411795fe029e01d804101820ea42f7814502ae054c09780052c3a0a4415b844f0a3e1a3c08b85350daa0b8c17382fb0e1212b4780861d0b5e08142b69313103a1f7ca3b4041a78200ec0bc85ef05c656cc1d482908077001406083ab014e00ec0328041011f0ad404783d503331aec522416f8e2e1e340b782308083001411b86d503fa01340c681c90fde422478087088077029c1d580c1000a0a14020803b0b9a4b3c47c90c304d6066414bd089052d09ae81d904303a508c610283d5159a2b940918ade80770eac053803b00824f0436a862902ee45ec153404180760eac1428275000a03044d0950126e6123c02094e7052609ac118404192421924003403b8756030400281ad13420c7c02081f900760f5416ec6b71489010619d804082df08141ea85b115c9029e13783ab018200141428179014e0b741a185ef02de3b3a1a1c02f087a184c81d904329710b7632495da814f17bc05393c0852f192427b416f8c5205ba149c293137909861308a0e814f001405382750daa18a416e8767005e0a5c06b950520ee063430c81c886771adc118431f843e28f2174ca3b0d5a28da171c6d5212a1a8438c8448854f1b543148767220e0a5c26382a685a3439c26642b594761ac450742a781ae14fca824297a2ce465c17f42939476283c50e8a2b14522dcc17480a3191909f636a83e904f71c64a0c86a084df0014346426b8d620922130ca33147626f45188a17143a0dec515424987aa2bba11dd19709a20ad4118835f040a08ec1ea8ad115aa2b7456f8aef08a216cc4d2423b960e2b3457e8af716120a4c25780a31c321e846434231a996283a10fc6b7141d081656d83d5145d07f611b8bd883f3130489641ad927e297435a8a7e834b1c247cc916909ee016c47f417784ea18a40bb84c50bfd066663c871680f309d4142807882f754044594179800a1a3a0bbc2dd02df126caac950522cd0306002946e81771b842614005800a0ffc341868100c9) (q (ReplayFast.packedGroup 6 0x52a0bdc14b02f200ec1c3800502f6064c0148019004e452c1454193800a1a440bc803b070e004c39c83c71076052c28284450ea64c8a0bdc03b00260e1c0028375029605e439c817b0052006406980dd21060a2c32489a1096e22d4045857f0a8221d4033417b800a00ec009814b02f61ce44a18690829700ec00983ff070e05e40f0911302ae05140b787392296189c318864b068a429c2f7856323621f3c4ea41358f6e3d04ac1411da226055c39c8005023a23143aa9499046a3cc208ec387000a1df4385823529ad026e3c48762812b191c4094081ac3a0cca03ec28b00521c4c2e5943504d60df2009c3f907fe01f401d80130102025474f94ff023a026c79988c50be6090c1578739070e0014330866d23a623f419b8fa50bae034409a807f114a23aa08ec03b002601f404080950bf207bc79988c50be6090c1c3800506ae0024330867f23a64f842eb968300a62f2a04ac3ff0076004c03e8081012a026c74f960114e5026e39c83870c4e291c4c188fd050a192a04ac16f0076020403e8013070e452c1ff8e9f082a0d5c043c8d704a902061ff8081002600ec1c3807d0e72021c2f986db02961c7c313833500ae016c04a93e10bae1ce436d814b0c4e1c7c19a805b00a60cdc00282090be61b7c1c3929d023a3f5406840958e723ff42bd408782de004c03e8081010e00ec39c8387000a0a1431381931306026c04c80d3047e0b5c9f085d718f2095a043c03b0e720e1c0028a470a9e0cd40ad81de81030ffc0438095007601f40098739070e00141ab84b5040a1b7c2fe85f30db60bfc2fc94ff23ca0cdc9f085d71f4a020494e81a501a257c4383811c840b001404a869082973e6c2cf9340810f0ffc01d801300fa0e1c8e986330a9e2ffc04a89eb0e72001422c835702b620f404f80d329e2021c32e89310d2e0ba2087cc8511810256009803b070e01f452386270e7210c41ab407d8076001403e809504a22194a4c91ec812b00ec04a807d0e7200141ab84b506f50256002807d002600ec39c838723a6153c12e837f06d101f603e83a907fe01f40a580950076004c0bc85fd0dbe1ce41c3810f0bf247940d2c3870796060c0af801900b21e6a087c14b00fa05e404a82d70076090caf8877f002617f436f8739070e00141e58183252a057c00c805901ca0a8c9f085d7091a047408780d1133d04761218bd3127a04720a5c3ff04de00ec00985f3048602542fc807d02b6052c1c391d30bfa1ce4002894f0f12034ca788fa510ce22d429f87dd00cd025601d801302f201f439c8387000a135c490809506b61a3204ac38723a618dc41e407d87fe00ec0098739070e0014105835700fa22cc04a82050b420f2a04ac03b0026001411b86df034e248436a88eb034901f6009803b065217e40f7835700fa0254069823f0be6587404c835d27c231e21aec8bb0d6222ba194c07d0bae0b5e2f9801284af22441ee88ac841701f4009820b0bf20b5a105c3570076004c2fc809510ee0d5c01d8013119e025648280950d9101f61ff80130a9e00ec1c391d3000a0d5c12b807d0512077e0f1943680fb004c2a7803b070e474c323857c80270fe400983a90076077c36f80130e72001403e84b506c60acc33f83ff05fe53fc330866d13063e942e98337003204d447e88eb01a104d633f8b3480fb00ec0ef86df00261ce41c380050296056c09a894f07fe082c3b6832904de01f41eb432987fe00ec1c38739041600146378033055a1a3209ac0130076077c39c8387026a0d741dc85db06520ab441e83ff04550ee6009803b070e1ce40ef813506ba1b7c0028329056600a40188f310ae215cc1ff82c107720f5a151c70305450ee636f80050bea3e94283842c865300ec1c387390026052c9ed413582b6052c09a83ff07d1077e00983a907fe00ec39c801303be0ca41dc8441070e29cc3bf862f0eca4c2a1b1c03b06c6004a1dcc3ff07720ca474f843e8883189c218c8fd0c950ee601d832900260e1c1d7c65f26f10d8e39c8387019d0d6e31488fd05210ca601d801303be12d439c8387000a0ca4a6b83438cbe0f22194c013000a00ec39c83870652048408d870a865300ec39c838727b5077e1ff816f00760d6c12181df0026052c39c838706c60ca42ed914b0c4e15442b98343075e141440c8009030e01fc44e8895114e224445188dd11350ebe009814b00760e1c0ef83630652452c2b9923086c757bc0cf963713a50ca6009815b029600ec39c8387065204d41ae43298026052c01d8739070e001419487250aa60d8c2828b6910310d8e009803b070e1ce419487250772192a194c03b0652004a1adc16f002600ec1c381790bde452c1dc86270752192a1a1d61d0a0a0a4219ac00520b10ca6002894683bf00ec1c380130ae200140ef914b0d21077e0098005029600ec0c385710e720e1c385401387f20ffc0094191865203fe059879080270d6c0c883350e3e0d0c01d8739070e001400986df2ab203fc0ef846f2cfe0ab41ab83d7111e231c33f82892606014c27a41df80760cd438f80130dbe1ce41c3800506c5004e19a871f068605e4aff8a73066a0d6c1d78357086205e41d78343066a1c7c1ad95ff014e00141ab828504124f84121819103be00bc095812712f6110463c80b900260364269864909dd11064a486ab1295077e1a183350e3e) (ReplayFast.packedGroup 6 0x9b403b87d502fa072450a83c486470d6c22d84bf064613d2252c8eb2349126e36f82e5010a1e42079c42301e5126640f87d71096190498c839f0aca21aa23ec41925710d8604e836088f700b41c882a127b5112638d871f089103b61fe88e50982154406580ed27b911d68d285fd12421f2a0f3c1e718a9033606686a0835f15443ec84c121fe44440f281af22f61d3406544738a0607ea237cab7225d11b6a8280f488931124aac4459898257d2229c5cb0c3911160ed93ee885b06848bd87e90d7e10b2220c6212a9910fe29a933e886314d436992f729fd10be6378535098213cc059832b0f521c221cac9210daa0a6c8bd871f0e3208540f9406d8baa01b208ac4c102290dfe1ca837e84af1c7c12b442d91164caa20ec2a12855105600a8404869b107415291ed069a0b920fec1fd23da17d443941b1a23206c41aa8174881b211c44043d78e721b8415481f685631ce4049419b8daa248436f82b0815b066c05643cfa9fe566413e43cd86a2169a1dcc1090a8106c600981b082cf18ec0b3437f8c6e1d3a1bec55114d10886319822086f700bc4ba43759e261f221b4c005138d078631981e086c71a142fb435d8b0226521adc63512cd03862a980e082331c8c08c435780ae27d2116c629045908861ca89c8842b088410a435381c619421a2c2d515390cd63958fde86671b84a024329829206ba182c38f2792452a181c38f08320ff444787c685d322842a8912f10be21fa16bc41d054a5202160c739071e10648f683cf0ffe05f41a98590854711dc6584293a25e448c3ea85d48463171c11841aba2fa06aa145c2a10e9d0a26a6c8b3c84bb06042e481ce84af1eb43504255a4460a9c5f742518e3e25da125c02d079908c62a7888129a608ae22f85768417519c308420583a658ec0e442038b1a18720f0c3910f9d077e39e8f491dee0c141818ea108b2097c07193a32c0a168c20641b78a9e171c39f8181281d06ae8dc887b0a9e17140b5891702b906960c081cf2bce013ca5d419387121ffa0c6c1810b9208920bdc2db039d05de36a87668297113c7464135898203348bd4129898245ec03a82f700661d842f481290f0101167e28044823b0bdc2d587870dc6132a087c23d0f51043638394e51091034e0c681ce818f279c08281cc81770e5c20240a9849602a204dc56f0b8a513204cc2ad0f9e025e880947e812b53a43844087812e108a03ed10d155e08f407a84f2809b1c0475391068077538ca6d40379da22f32014c41303b600da00cc35f1c55004e20083f90076004c043801900520ffc0ba82ad070e27ac33f85f30bfa06043fe8005009a407433081ab0b1a3e6a026c6db0cfe001488981e1012a0922014c0130076006404385fd030205d43fe86df070e1ce400289c72a1246748ea870b04ba444c2ab83ff2ab24794014804d00b714e423e404d800a00ec009808700321ff40ba85fd138e542436f838723aa060439c870b22260ffc8ce825d2ab22cd4014c557232e14e445b858d0269009e167842f17ad00661ff8087004e1b6c009867f00761b7c39c800500fa22cc01485fb0bde05dc19b9303091617349d182890032054c02680e503a604340684029800a021c01d86df07ae021c0138005002619fc03e88b300761b7c8b394ff070e08dc0f587390bea00a42b083350032054c026805300b60394309823d0cd20cdc0d1820280531b7c002802880fb021c01386db002619fc01d8739070e001488981e102ae051403e85fb0bde12dc9d18833012b034ca7884df29bd01f60438013004e19fc01d83870e72001403e911302ae078436f83d70eba2cd203ec62f179a19b4237402787fe009a014c98f02ae006403e402784de00ec00980870dbe1ce41c380050052264c1e3883b004e025404c83a90076004c1c38739050a09d404d88f7000a53c404386492a4e074c3a984e4813300ec39c8387079606e42e6890f22450256013803b010e0014040c6df07ad009e01483a900760e1c04380290e72004c36f80990102031c2f780270c8a1c92040c5ef002600ec39c8387000a021c36f802913260f2c0df88750b5e02642fa8275050a20ec0f580810ede459c04a80bb1f32133c27a82931372277c50089ed13d2278423b872f0183114477f40bb8e720e1c2fa83c720621fe204cc0130052172c324857e8053021c01d80130dbe00148898157017602648ce82b3023a00a48cb82c10bf60304475956d0b9a4b3c08787b71fc25a5c6428a7914ca270c5388a5508ee487a087c0130076444c0ab92cf0b9a1ce40028087233a043c46281b50eaa1c0ca39410f802600ec8898157259e173404386df000a07447a08f01190a4b3c2e682b517fa295204cc03b222605140ab81e10e720e1c00283cb037206dc08780c10ac602643c482630ec5043e01d8739070e001431887890c5a22ac04cc09929e22c04077810e8177004c01d80bb0bde047205dc03b00260e1c88980870dbe1ce41e581b9018e17bc56489210455021e1ff816f00760e1c0bc8013017605d474f96012296021c3138175055a0e1c4f587fd0e72444c0f082490c9617cc8d890a681770ffc0028691007605e40a5817b070e452c13a8285069e157c05d88d682ef00140ab87b302ee448a0bdc3ff029605ec004803b02f2004c33383a923da23140e781c90c2e08c20bdc17b0752))))) (q (q (q (ReplayFast.packedGroup 6 0x7fe411882503f7213c0fd40cb8982032a0fdc641073a21ba0e0c6b30c761a1c02e8b550c760194274801505521cf45948b6507ae07dc7798b9b0d7e25b440e40ff8e7211f202ec05d0b96001407f8017131e07ec434910d003a0a8410c80f506da09b417a82e5038243e20fdc05d01fe005c4c785cb0c7610340ff83fb06da067430381bf8a661464384416796261af452a406f881a263c00b85cb000a02140e088930c3a0f14299806f0c0d03fe02e863b096e30e427c85cb10d2086431d82210d0d03b60e083b90c3901be0ce85ed082d017602e83cb01da059c0e881fb00de1b7c1fd84cf05424b54434857501fe0cb447840ff8dbe0db407f832e80df0f2c0fd805d01da059c0e8917d028e0554037826307f606fa131c36d156a0fec0028b3704da0a8426282e50e32224c13183c505e2108a0fdc3cb00ba03b40b3855903a345f427d80770aa6132a0b3c3cb00de30e402e816706da051c0aa80770062154c175873903e61b540fd83b709ca074426142eb825e0fec1be86b9166627845a18b3115ee08bc1da41e7986a2e045828b2880ef051c0aa87d500ee19ec21b40ed8d06017407683cb0c760696274848707ae079c21384bf06b60c9427a40ed8d0630e202ec3cb00de18ec02e873901da1b7c1b6868307f606945138277094a133c33d82a10c72223c1c941a5879603b434181a500de01741fd836d02ce1b7c39c81f3234a1e44792900f27a60724891837d077a42e424d40ed80ba18ec8d4809789d20f5c343405d8796157c513805d01da448c2be933d0aaa02dc03b803307f6025a076c3cb07f6116c02e855f0d06069403780ed037f1ab45bf8b2714062d8c5b782eb161103b651383cb06da01bc8928463099a03b417084a681db0b940df84d080bb157c51383cb08b61a0c0d2806f00ba118c33d83fb01da1274019850308150bae11785b70a9a076c17540ed8aa203b40f1455f8796116c34181a507f600d435c8b2f16662d0c5898af7162a16dc46142f584da0a8417a80968ab318ec274449d84da10da02eca270afa1c8c2aa807700ba10dc24e445b879630e431d8a272352109c34340ed8e3203b2213c73d055220ec03b83fb00ba109c55843cb80de18ec0ff83cb096e0c0e39c80050d0610141c7841903e64ae41e48303054221a431c81b9144d079e0aa845b0ae619ec3e981e68797136c8be860103fe136c8be83cb07da509a262cf21078d0fb627d81e2879712dc0ff84db22fa18ec0ef871903ba078e8bd8075281a14020efc55103c6289c33d912522fa001441b888f03be0a8415280330c724ce426241df878e0f2c0df81df276a0fb42114541832e2e5226dc683096f18ec03244878432220424387d481271ce404983e886772cbc23b8b3a834b08642a785c706760dec0d244278aa6157a146cac5155219ac54741df8aa24f72037c4030c760804037942700ca1b7c1fe86d5094a109c44f406f80de054431d82011e260014a1380650c02448c146854080df054431d8201144e3c4c35d8a65000a077c0378a55148229c42478a7914d618842218477073a0e7c67a41df9e261a0c0ef41af82a2289c25b867b07121ce489185510bf606bc44785590cca039431c808505420b941b8868680df18ec1fe806f09b5157e391871f0e360aa47d98359084512de0a8808308c602d204bc2a1012e480a076c4b70e4901be0a8912308c6289c33d855900de0a847898683224a03b438c85411e42098c1e294ef268515660be88388a8345ec36b86d9281a1e0a076c1512246118c2a89125144e3c4c07687250c720a841e383cb084606fc9da44b78c6e12da29fc7390dbe1a0c2fd80e50ed21f2c04281c905ca0eec1de8fef0e4a07cc31c43f3a15e444a0f3c2a926f1079629d954081ef153c87f911103ce079407b40e98b9203a41f9441d9096207c2b3856d0e224892145c13315061a1a10cc3910839085e7c1824083c32acc3dc80988023040410c90b5002104560f3811481eb172c4c7853510d2443411e82410a2203d430391c9080a06d49d94037806e57620efc151144e1cf410b82a908c620ec03787b90cf607847d9828b07fa077a145c1e106a20a2c1eb8422842f0aa439e815106ea15fc38f87230aa63a74a3f8875037e0d64331821705c9011616680448a571cf433d83c707920ab440d41cfa07641dc08484f6818f031c0e74521865a13da28bc53701660dac2ef427784ee01721c9c0330a060e4a25bc4c5096e0a9441d440b83de102a28ac5fb156a0e24072405d810601721c9c39302fa051c3c244fd8e2a57621b3c73d06ce0f1a1a3c6b925d904ce15485c92902112c2f98133068d07460c085c703a223dc0ec44f989ae1a1a26fc9350c39130e39c86df0daa20ec3c885ab09864f4a26cc1f70dca1b8c26944d78bea1bac269c6cf01ca1fd405985de837714d41b683fb03520f140be84d305ca06fc0dd910c89a701dc19690dd09e5134679083c48443172c07082a90e7a20ec42e807709a20d64211838f0442218c392435981c60d6497544d185523ecca3f83911271133e1b686df0e72129424d883b0f2223ac1368277065a00cc06c961f116d133615082db1142231c1a28b370faa02cc0be897e80bb02dc0aa846300b9132e22d927d097e2f42262c4b7072605f4a8f44b78a0600cc0fd845b24fa12fc8b68b1c894f) (q (ReplayFast.packedGroup 6 0x2c8c07c42678602100c18083fb00ba274402e934b29220c049aa826706520054a59432987b22874517840f253d099e02e949126aa1ae4976841500ba4d2ca5983d90e562874133822f081e220c89c88350b5e3f0c22c8a32860308cc1c942678cd62872119c05d0d760f64507420d83ee07fe02e86b3266d07ee531813f1385070602e8b3c828344d42158f1c81fb4f6c4329632819f12d41a194d7019d01b60368baf02822f9a036c2c9057e0b345fb405d800a017407e806c8377076caae415981ca1ea497d889e82270ddc3a440f787221272075c0d9097614bc12040af90aa01aa036c05d02b2017400281c103da0a2c03680610e5e4f8c2da84770fd501b6002805d01ee07ec036805d000a070405781130dbe17d43e580e50a7646942f780eb116e02cc0588404815f00140dd8005051607b443e81ff275e153405793e30d722bac29a820d0b26099c0ed85af0bba29eca46420d800a100c35d813283ff00142a880af0d722bac29a84c1085e083420241fb800a017435d83fb026501b6002805d037601b40fd800500ba02bc36f847511d603aa036c00500ba01b40e081ed24e20a2c03093e308aa116a0fdc05d038201b40ac800503da0184408828b24e207ec9f1406d80ba01b40acc00501ef1aec00a813280db017400281c101ee056400e802d08f61c6c1fe806c81ef044c02e81ff01ee1b7c00285fd0d722bac0968015284d03de002805d0376017400281c103da4f8c35c8aeb26661ca40ff881101ee4ebc35d800510fa103c3a488831112142c42281db0b260c0411985c30c1d0c06201896481ef153c00a911101ee315490a81eb2186445c00d808683ff001402e81c103fe1ce423d815981d60a2c0f693e308ee175409d881102b203841218593091e487a0ffc00500ba175435c8aeb0d5a062c0ff860085172aa41ed899a83ff1544401845903c643fc19440f7802a03da0f6c9af07b62af20acc0e10dfe118c0ac857e83831a0c08941bb8d5a062e9988ac0826725941ed8a408227001402e80af8d6616e2030d449132d017602e8061015e31bc35c890c815f0174359893680c3017403080af002a1aec46d40af80ba24ac0028907122a247447480dd015e58c430240af8b6e1cbc31088fb0706110c48c88a102262442030c6830c76247a02ec1c100c20e3c02e8739083203fc1c483c902fa04cc2f7838f083216442fa80e505421ce40f9848506025b7c05781ec826718ec1fd806480bb01841fd813300c20e3c0e0805d000a062c0c085c92216310c2f8841683170ed41c986bb14aa299453c84550a922c54977862103fd04ce03083fb09b5040e35c8a9a80c3070402e863b051604cc030836d03160cdc36f85f5090a1e4426985f30206142404285cf08d245b4033418b8516005402e81c1051604cc03083b7000a18ec0c58a9715ea2cac5928b1b1632103c1c186210d721524589886b087e220c622418b80ba0704145813300c20edc002863b031610fc35f81bb051e115435683b90c420f2c387865510a6212c40f864125de0e7455443cb877a2d9c5b18377085e531487243bd8b660bc21dccb61172a2c1c2078b1523824bba0c5c45503161ae41bb8b2f16762a6c57b85490b661884a5243b78c761ae4596843f0a2e1ab43d48b5280c30a2c030863b038213e461c42d383fa13a2030c2d3051604cc0308005002a11541db8549162a3bcc359881d15862c2c2208b92876f1acc5b2406180ba0182099c68303820a2c09984d7187104ce09982d283ef1acc56141338c7613a402e81c100c2115415481330e7a07dc35f86b316162d945cd840f1de61cac8e0428b838212dc14586df0bea12143e580e502064694a13428b800a0a2c1c9c6bb14810a2e02e81c1096e1a0c1da863b072603a6100828b01d1045629a8114872713fc1c986bb14c90e4e2a48b150d764bbc53c8a4d088220720fdc45503f50bae43c88d0838307041758219072617f43e5801508721b7c17f9427029f12942fc814e87270bac00a81c105d61a0c1c983b708aa13fa1dbc4ff07720f2c00285bd0d762904540841d0e52220c1db838f2216101c3a443b7a20629321c9c05d05d600541da42eb80ba001431d92cf05d60edc22a8337152e2c7c58d8b2b0e5618fc31e8392876f18ec02e81c105d602241da836d076e2d5c36f84a50d5a2d4a1dbc05d077a0ed2175c05d03824b3c31d83b706da103434182eb066e1b7c21b845b0d5a2d8c25286b9165d116e23b872f1dfd10de36f86ad17221ae42528b3a85d701740e083b7081a4b3c341837905d62c7c5ad8b150f990bae0e0805d076e103496782eb16362cac778881d103e3a64420826285d701740e083b7081a4b3c3418379000a07ec554841d1082100c9db89ec83f718842a48b151de20bac411882503f62b121bcd2cf16fa2c945b08b9512e63bc4444881f10820de2206c36d077a2d5c36f86ad16a6129435c8b2c877b2d245a292cf0e56100c4f4822f22720feca5843b780ba0704967863b076e0ef434183370772001435d8a4114ca107423b872f1056555a1dec683077a0f2e35d8a70877b0ee427f86bb14ca0bac54043b98d7629e21dbc05d076b1aec531439389322104441826286f32d841bc8263172902d60a680b48383070402e86b328aa2d52178c5490e5e46fa175c5bd0e521f32131c8c91f5d) (ReplayFast.packedGroup 6 0x2e145a684770e5e077436f812d18763bfa049c6850aa21ce402e883726760c0c0a88375035e417429f40118bf2087c0498a5916ca17345aa85bd14fe01745c587390c520f5c5c98bab08ee077c1fe8b0b0022079c29e8e7e802316f423b830f0021077e96f820b1a3d024e2fc821f00ba2e2c04981ac80eb001c02e8075141e28dc0ef82150e7e155c35e8a2b04660e3c9e2914b051108ce5078233019718a40654215945e28fc02e8a3714621af44b986b11456222451d83b511a1077e10f8a3d000e017451b8163141e1af4515846100e20536358944a80eb001c03a8685029901869f085d700c1053603a868114b218a409a81ac827b1af459640b59d421a6c62394b6812715440cf84610baa4fb48918375052605541dc407580ba01d42d785b70b864b648928b5d135a121c8be407580ba087c5c58b8f00ea2d3499d809316ba07742ab80b5071e442c10a8200816b01745c78683269a0c5c89c8201045e05344fe409382820e7c2a4872b12e6222443788d10c3e08041f181dc80eb017410f8b8b267601d410081dd03c61a0c1f6871903bd001e10f805d000e020655c8a110d0a2b0a003c21f00ba001c51e8a370cfe2cf404085bd0b6e02d45174081800e04f410f8a3d141e28cc02e8a370cfe2cf436f8739012628bc04084390bfa2874072814f137a1da4358944b02ef069c2528177020e560a0bbc1770b1a56d20a7c13f11723c2463240939472283c04980b5846228c2049c54d1e4620ac416883510863a3c35e860d095a28ac28d8ef4800f04f410f80930d0a001a030c0610486164c0b092d2800f087c0498b710b72001c2d785bd16aa25a40d64007800e2d540a7834308720b5c10c82ff035a086452c892f06b60adc138808308ca02d21a1cb6527f62d040ca8681172506562a5872f1e4611dc1a3882a829f2d544fc92df1172207c8c5400794fe1af45a0800714b1024e02e8b6d17164cec0a785b725b22d7410c899d012606520a7c05d26761b7c1e58b4d0686086421c85fd05fe1f2c0a781dc8687152c3418b5d170a1cbc5db847727f620ac4168eff06862ce21e5c05d26760c0c1fe8f1316061a0c5ae8383170a153479184431056187c312883517121b2c747430380ba29dc18186bd167104f610f805d027a28f45078a37146628fc0b189bd167a0f2c9db86bd108228ac40f83db145e04fc45c43db91de19fc518823514710f2e2de85b7145e06dc518413d843e0f2c1ed813d0b7a16dc3428b5516ca1a04118413d8d0a04f2206c729227104f65cd8a7f16e2103449f8a5907fa18a40038b0b18aa2d5420b8b6504321a044978a75027a09c415b94e50ab9105e4b988890cd5103653f89f90c1e210449f8a59103e001c96f88b916a9001e340800687b701745b683db0b6e4b645ae8219133a08021edc05d171e087c5c583db13fa08040ee8683170a08d45ae83fd029b3c4c10c805d171e4d3418b818318aa44e40198223010605341024235a91a20c411a43db80ba2e3c9db8843107e1a0c4168e99170a4d34a46874916ba101c35483168797087c2dc805d0d0a4cea003c8ef000d0c4602b9232843f087c15d86b72761089e2a8831080eb089c8be40118c522eac03a84c106fa395474f850d002213ca003c62908c22a9c9f6827f0a06001c26587d4843f087c35b8a7086234e5c9dd421f8622087a1dcc4bd00c50ede3558b5286230ee41db86810a460edc37c86b7035a29640998a7906220f2c532892f0872086462a803304e2119414843cb88ee0f2c35f825a879718a4883917b095a4f0c5354193871e10640c943b9876e1a041db85230df21adc0d68a8114f20c4414d43b78df20192188c5af294e067e070819f12e257ba186ce03059a0afc6028e172076467464d83111c5d0b3e2518efe85870b0c1678df517de467481d8dfd061a320a187c38308520c3c1f287e3105a2eda1dac6bf06fb18a48bd43598b7a098a1a3ceff105a0d0e227883510861fda14dc60d226e4c42131c973176e08d6444882d1086098a0c1c01b005e060c043c0870f2506163178184834728940d189ba83ff0acc11a875083631174232867a81f3119c2b7845f1029017607c81ff036203e41ff805d053603e2194c73d06b10c0629a88b3260613dc02981a90a550a6ea13873d096e0fe401b428d870e521a02ec05d0c761a3213ec3dd132d07fe07c83ff03fd099e1ee898c83ef07dc507426594e22a04532814114c508ce3588a3a841b28d451f8a2f028228c20ffc05d03fe1aec50741ff8d7607de1ee8964838328f41ee89b482630abc21140f980ba2e9c07c81c100ba18ec098839303ee17d436f852701ca173c36d868c838301741a38131038203e40ff86ad158207dc31d8535085e10c421f810f0dae18742e4860683ef04c40fb41ff872604c6119805d01f218ec0ff86b925da1ab4a2584310d1903e6180840300ba08341808131038218ec07c41318602100c18083fb02610126207844503b60122098c05d26aa04c4a488265002a0c02132ca8f081e27341178aa9051a1cac33c888322722a9441a86ad0d7216bc7e18ac11536116455541318602100c02e863b03820834180826701f3274436f80f90bfa17e429384a504c903e639c81f30daa0fec098829b0bf6149c8d2868d09ca3f5c13e80f90b9a1a62098c1310d1903e62a8837d0916))) (q (ReplayFast.packedGroup 6 0x26a2030cb7b13fe2d7c55d8b4f0a4649aa022c05d03a2289c24794f50c0a14645c58b8f16f22d745908f0f1709008607680070806018407480070b724f8c34082790b2602bc2da85d302c204ec39c83fb0bde11ec0f7913f0bea1fd401083f5065e02cc81b834d01c9008639c85ef09aa0c2431481fd045a035429b8c7902da075c01088f517f2002c0228c250dfa309a09dc681036e1a040f685b926661b14314813507f6164c145887d1f724eba07fc9790e4902be03085b9000e1a040f682790f7a11840cf8be3221e0d8c390871901fe101c05793330c2a17bc76784ee81ff120407f40afa5ba221414580af031503fe1e383c905b2046c1ab815c80c3001c201806101db2bac35a85b880c303a42ea813b033e0584121881113b201844a08cf081d301743b540b18dbe1212041c5cb12d6140c11540498b96067a003c0492762531c024800701da03a407f85f3002e020c058944e81d303b4041804902c603a208ac15108c2579207fc049167903b600380ed0be6001c07687390106012407f867f0dbe2cf44c785ef03fe0452095d44b25da2c4425783d9155503fe00380ed010604ac2f78405071e106407f830506661f12095c0490d1d03ee33f8181246611940d8942b055a19b42d640ed81da020c33f804901d103b6003804901062cf4076873f0b92060434f823104a206ba076c049000e020c59e93b101da03a407d93b1298e52d4a48837726ca4ec4886800d0b5e172ca36812b0e8a1afc38494e90c0e0df40a6412b8a92220c442881f105a15a45db960881db012400393b101d203b407dc535298d03b60038049167a03a411e94b526ca4ec4076847f25da028c07d94e929d63fec1e2947f037a3b2c0da800d092200842bc85b328d903ee384810f124503b611e824101f653a4a758ffb0c1603b41e240fb847a090438492fb0f2a03ec08783c5200603b60be840524ce4e52074d3b10d6e0ec2064c629232e4da4325802f0191020e024805d15290196a2382168093019434080650d0a001c032804901d208642e48181031a0dec0a180830472560c0e685f101d9020e0ec81810b92184412e8083006616b421d812a828708640ec85c9027a577cac182390c2104f6041803308ba04ae170864a8227171403d404980ca1a1402440f5827a298a024c0650d02048c02480e901ea001c0328113035a2964058c2390bde0ff439c81fd0c5231540588537242e3cac33d88130e4a04ac0a14133889e3bfa089c04901d203d400380650e7210141c784190bde03fc0bb83c90c5205f416a8630809303a407a800700ca04cc5b28b2917262d545cd8b1508ee15242d981fb047206b452c80491dfe161422788310522222417082df17b6044a0fdcb6516aa16cc2a48b9325be0852099c1330d6e29e2099c1330d6e2992099c6b714aa298c2d98477044e06b454086c514aa11dc53185b3026608e402481fb043d089e5408a6b138a3edc988421f95021b1423b86ed14fa379c035842b18b107ee31481348267298c2a481fb0ad2143c40e4049ab1e572c02440f580ca1a1407a411581fe101207ac00700ca03a42e5819f035903a62dc86b702650196003805d01ea2ae402e933b01d2019207ac05d000e03d410f8ab900ba2d7499d8065044e2d3459085b30e5e11dc08a8b8f0dbe17d424280e50162022477f4115964211dc3978b4d0b6608cc5b68201022a0772119c549138a3bfc415844f011220d4a1795da820f0174083421f800e03d402e8ab9002e4cea07ac05d00ca2ae45ae89fd164203d45a6821f044f1a0c5c2421f8b6604fc2a482158ad220744148f2281eb017455c933b000e03d410041b78ba627642da8161036d077e2498ac516ce2e545ab8b0d1732150458a85490706189487141b789261bb4694419390521622091ca410d6e2b0a003c123000e0032091c123000e01743428b2082ef1ce40c94123800e295435b8b28820f101c9b68316819718a45ea407589825882024d44509dd001e003821f17024d5402e868516f1001e02480cb0bf2001c0db80cb043e01d4561867f157a01242fd86df14820aec55484910b6e11dc397835f02462a942e68e5506e6041c9b88c23059e39fa091c7390576154411381230ea20c3416682bf06e6041c5fd41238e720aec2a882270ea20b0c6fa8e03058e03940838bee8197087c02e81b715722b0c33f8049000e06dc10f8ac30246155c39f8a4100ba2ae415d8b3d03021c2c35e838f1536032c0a641239482017455c8ac505762aa433f8abd0102512c31481e3298d0206395938b110e4df2024c0070576087c0248075036e29045618aab0dbe19fc55e8b3d01262aa42fe843904622a3c55293e5024627343b480810299024e2db854d1e4620ac416883510863a3c30693a5095a146c54d81951dea51b2040c6df0bfa039421c873902ed01d602e8a8c8093001c15d80750102058c0db8a41155627345628093154a4f942a586010e7e2cf40c0867f009208bc1288a8f05de1ac41c7844b095a512ca6c82590d4d024e0498ac515562aa42db82350cfe2af20dbc3d9000d06be1bd864b0c22031a049c1b71679020602e8a8d000d004609f801080eb087c00382bb0761004678d8444800f087c02e8081000e01d4008821f147a283c35e8a2b0d620e54a2540118bf2004404986850bf61a0c967805d16ba) (q (ReplayFast.packedGroup 6 0x19a00bc00f00ba2ae43b5800700422c845ae8b8f008a2e2400b8b4d18821524395805d1642100c34189fd170a04fc9be88510ad1005e1b6805d0b96005c00e82a104da0bd417290f900de3b7c886404580ba003c5ae872b0ed6001c0108b2101ee1a0c5c28477002e2d34620823316da10bc4848efe802f172c00b83fb10d227f49788b03033a1e945b64021801e1a14022811700ba003c5ae800716f200845c78683170a1cbc36f873915720db40f983fb0f22469459084071606039c28d85b708ee0e0c306825b1082210c3f08807105a21541f2955d0956162c8ca833f0cb1011602e800f16ba001c5bc8021171e1a0c5c2872f0dbe1dac55c836d0806129459089fd171211dc3128045169a49ac09f851b227a1c2441186bf2701011602e8683170a1b7c1b684a51712189413b84cf07f62c0c1c1844316da14540598344804301740038b5d164201745bc872b0b6e1d0c02e8b79080627f4117913907f60c5a007c021000e01dc022868104f2003c5b28ac317262ca4397804916aa15242d980e9172e18940308b9b012e2c2caa6881d0ad2100c96f406197262e5c3128b6516aa2ca43a1878f0dda152423b872f015e192c4008060815f11dc2279445015e0ef2074c363089e1a045b28b2916aa16cc22d8b9280c302bc871400f80c2003ca9540d595820e0c58440978bde0b02007c0610276025c03080d5004201143408077012e018400780e9000e09e4325872101e21aac5cc40f18a2e0e242fa80e481d30114003868100ee025c030800f089e06c43558b9915822d4c39c83891de20fec01a85ef0ffe20745848b6f080e1f7c0dd400f82761e3c00780d58d562f3a057c39d1c1d003e00780f908ee1eec1db4061800e008403b8045012e018406a80af16ce07f428b814281ab0d8c31482790b5e544439c812703fa17bc777836b010a310c40983bb05c902be0308007004201dc022827906c6113c04b868101d202bc003872f01aa07f41b5808505ca0a3c35a8b13165a11dc77884a910461bec42b80f081d30d8c22786810a2e07f45ca872f16ae150477f4061800e01141b1844f0c52025c340874300c22d145548b610d6a2cbc09483fb15f6517c441881f0ad604fc20189ec80c3001c0228363012e1a0415d83ad00c21ad40748b130b662cb2074c15d0e86113c314812907f603a20aecb250b662d42074c693061203a42d98a9715ea517c441881f0ad604fc20189de81d31b141bb82ed154a2be4a58945f110622143f0885520d2093c32d4061800e008402280970d02063c15d83ad0d6a03a454d8b13165a2cec2a4806107f62bda074c68106ee1d0c1b1844f0c52063c09483fb01d22c945a88abd160e3bcc2078383103a1d7c74c87df2aee19da074c36307f6113c15d83ad02ba3bc4074881c82bb2a9458b806115f104a609a94c4812f00840038077008a0126024952b01ee18a4970808280ef025c5b2809700ee17349678007008a008458d812902871ad4597412982862d9c09d81278e7203dc314836325c606c422e81290e4a00cc763812702f6202a0a1cb5b0a461a0414d8b6082771aac5b1409780ee173496780450d02025c29e81e702762d045aa8b8117262ca4a2b8477288a39fa09dd52b0b9a079c967853d0d022eac73f813b0d6a0cea09dc6b51625025e09d809700ee17349678007008a1a0413c8b5515862e045c98b2917361524397847702ba2e5c31281610c9620040a18e0c82c311dc2279445077a0e74706415d8d022e4c5948b550c520d8c971845d025206545b8406b88ee01ac70683a11581054631492e3025104ee04b8077000e01143408279004204ec07c814d8b9a4b3c083864b0c3e2004007872f08ee0edc3558e0d0a922b040a1c3a1073a46f2083c44f001e041c3558b7e820f11dc08383b68277173434080f70c520d8c971844f08ba00cc0be813b0e72519c0bd883a82772d5c5958b830a82041e29184a8812f01dc0228681012e2d545c08b9306b22ca2074ce992621025e3a18007008a1a0404b86ed00ee09e43c780e901f31aac5c840e9a59e173470980e90c96200474182ed08ee2a5c58f83a1028103a62e692cf089e511474182eb05d9025e02286810c521d0c09a87430c0101de003804504f200845538097000e0084022807704f22a9c0f3853d0d0203a45c08b9316522e6c23b85b72a561a045d58e7f01da0d8a074c0770042001c0228279154e03a4a9540ed8e72190c07c40e981ee18a41b192e108be140c33d87250e72035635a8b4280ef001c022827900422a9c03b8097965e1ad45b240778042001c0228279154e079c184807717022ca42db8335081e3b3203bc007008a008413c8aa72a560084003804504f22a9c0f3868101ee18a41b1840325c2117c019807702fa240c2d78097015f1ad459d409785361ad459940459856008400380450a2e063c15d8097015e13a4003873d05521362057c05d16422d7462082d300ba2e3c5c58b8516ba2c8400383fb00ba0eb455c8b4d1606152403040978042001c022868709ae0882030c4770d8a1caca2f840f110622143f0882d10aa278c8348589207e03c2022c007080601745908b7916ba2e2c0228687012e01841eb89b0812f148c2db8743020e0cd2022c05d008a025c5c74045800e00843a18045084e069451340458e8601740108007008a) (ReplayFast.packedGroup 6 0xf04347864900e24f0401d810b2aea51cc08f8fd701a22f4c5144071839e23c43f7820480df001c1c383ab000a23e40be8505050a0ffc135801304ea0fe421a91e309ea1a3c03783c7051a527c84581a880df21944c995890fde51ca033c007005e004c00585cd00930e1c1d5828504ea0fe400285032a0215e404b817d0a09002e003802f00ce0e1c1d5801307fe001402485d10d1e082432480710016262410492710ba2090c0378077078a2f4c203893d12b225444aa867912a501de432947280e319242e892710d1e082412183c100e251cc7cc81871042277a038d2710ba2090ca39806fa9d21c1c5d04049870e0eac3228005070e01241d54067870e01e41d5404981fa206443280fe807f01745c78b5d169a05045bc402f84de001a010c16f000d003e51b83dd135900364fe8b0316da098424181db1b350026974856a800f001c2018009001a17cc010805d001e2a5433f800f00ee0024006800700ba2a54010816103021724313873d02264b8c07d827311f20cf43bd8086801b01740078a95004219fc0078009296a00840068007076200bca3685b30a9200fc37585ef0bea4fe407281290d9e02cc27984f7095a113c123403f800e0fec00780770762008401786b525da00fc02e8a950c4e001c97180490012003c010800707621ad49769233065a0c8427b853700ba003c54a86270d560ecca2540498c4e192422e81b10a561e2ca4f80990ec23b1c04587f3006500fe0078077001208f402e8a950042189c00392e301161cf401f815d00ce01249198033065a02c438284b90c0d019e313873d0c9206c40f0816c807f06f430d8017229606c42909232805f01740048077001e2a5431380070b960ba49708a5101064bb4018811d1245008602e800900ee003c54a80210b9206040c681ab06f6184406380e8804302440078009004251b4a0594b50e5e003423b8007005e17d40cd86df0a4e0394a2585cf0c4a10cc35f92ed0ca621449fa402f81220024007800d296a0084a3685b328161cbc23b805d152a001ca48802f001a11dc397946d0b662edc417885726fa512c11681330c2500be06092ec804301740048077001e2a5400385cb14a21a3c4c783fb0042114c2998701064e141c30391cd08dd0086347940b227e172c528800d296a11dc01085cb144208f489795f5156e1864321846c8043524430381bf0e060c743b38511289604ac3638e7c8013001c2018007002a0084004867f0042002401785cd001e04e400694b5167a063c9aa80070612502c23b80670e721b7c1fd806f003a00b4018862d04e60e4402493f102ca123c31888eb1cfe383468f81eb0bf614941d08dad00e200fc658406f8012003c01094b5001a04e4017940b00ce1ce4397847728da173459e9355000e01bc04992ed0a3a2b8a049c6df05661ce441d8093014a192a049c789016e23c2037c549089e02bc778806f103a05a40c94067a8da4d541319490805f0084004867f001e008409c800d296a4d54003940b08ee00bc39c8067006218b413983910092586c24780ab13e6223c68f8e0d27f20e840494067801e0024003802f07f61b7c39c8021281604e40068b3d056620ec0f580e725da019c07682830c8a03e4491406788be119c03340e788c2039a017c00f0042502c09c800d26aa001ca48802f04e6586c07940f9aab20c6c26140eda5da192c14894b50c56512c52784770e5e23849fc40e7954e02960c888f0812f039c04b402f800e0fec010800f26aa003409c940b2922001c07680f30c92191414192ed0a3a011459e802f014a00cc09c9355175611c422693f9095a4f0ca5a402f805e051c149840a81e74bb4a5a93a50102210ca25880702960a42076d491001a2cf4553846115421f5419180a5a8960204a5a4009800e0084004839104e6003c04882ad014a03e41d840ab81da1732038c39104e602cc19280e505564f42013c2c9004d01be05580c68013001c00a80210122189c39e8077001e001c093814326aa003409c807100124bb429e806f01e6515ca3640f3803e14f439e92ed26aa0ec40068523214e10f43b98e85289612bc3d893f880131cf431392e302da48cc39e8009107605940e782050fde239c284931709e23b4406840098e7a0abc336800901a205740b288f901e608120b6c45d006605f4a3380c680e3003c0388161a5da1ad41d84071801e0084093807082bb05f448d4071a6aa0ec4006852302ba03e422780710c010576a5a93fd28d9050e09385cc827300349aa85b72969049e0488077001e0ec409381298d6a4bb2093c021000e011400787c308c215f43ea832301f31aaca2540f391ce111a048c00f0d1d00060008ba5092a02440798d8881ef148c90640f38122319c66d40f188ee57aa074c8f90c95039e3f781bd0566516a058c32d09e9019e33d8066815f11740d8846500cd025e0e488990012527c1e240858aee117c3ea4077801e2cf2030c71f0c560182037c021041614f4003800f00de0a0c919804f03ce349c7088c2507420b34508406f806611ac0be88f92465019e019817d1076535c1e440618e7e19ec4938032809318b4139864a808b1c7c97085028043017454a800f800e00540074017827203ca007c00f0d0a003c003802100ba2c841b6876b002e1b7c2fa898f01621a0c3c8849109a6142429d808508d2)))) (q (q (ReplayFast.packedGroup 6 0x22c4468407f800e2aa41e88adc80fb179cabe407981de019203bc077152e001c06f4077800e2b4400283d5145101ce03b8073152501de00383d1159d01ce003800514460f545674071a492347a037c007269d01b61a787aa80cf004c39c934e80c31a1402ec00700264d3a02bc00728dd014600387408093001401cc007279d009e02e8a45004e084c02b402780ba0144572802715e201241ca8af309825764576806715d20df43c380b5007200b4030807480cf066402ec02715e201241ca8af313ae014457284c12bb22bb41fd801506162b74117840d0cf216bc22c8ada8093009c57883fd0092100c22b4049804e2bc40fa803500922912028c4c1004e2bc4aec8aed085e017452283fd08ae0122013c051004e0b72030c5510aae2b6c56e85b111a20bac444844f108a43ec2a2405d8bd62b742f78af3098214d421795db09e609045228055270e040488685cf0b5e2b4435f84770f762b6c77a80578d762ba2028c6b315d1012635d816315d100fe1ff8a4480731afc363802f86fa2bba013c8f30df20ffc9a7802515de1be43558af0804b0d8c22e86810c52054409a402181ae107a005c00b0042009415e82a70b062f0a012cbef0b062f02010d22305960b146a0400b8016160c6a180251789006601c80ee802f284c50c400fa7a6526a006d3d31d7d002e1538e02800f001c006800507f2004c33e805d124a58741ff94f1013a232c49d88fb11b6002c2078018801b001c5d3800d2b8a001a006c05d0d0a2492005cc371261001e006800b000e0e1ca14800f0cfe189c8a5948f0d92444c03b801300b201c4019400f8016001c0068049223205d41fc801302610036005873f000e00341b4817503020fe47988013002d00360038005005e0ffc005800f00de07dc009840107f2003439f8387073601741d68fa500420f1c7e081a902e2108c880806d0e0208fc9dc8331147e26f451c895714522fac5d18229147601cc23c86c724ee36ea010c007001600bc00783f900de004c0c1800d000a3e941ff81f70802467401084b50efe057c159949900b20144071834909661c245f58ba3091a00fc64293e1036617ac76789b312ae26240138b8c807f18542eb4021801a1cfc1c380050a9e474c0ad8f3100c1003e006800500ae09d403086c8801b0e1c00283ab04ea0a1403082068017002c006867f00410036010800b000e0174002800f00261cf41c38067025e054c0a28157007e1ee4258800d00620ab49bc83c70372478419484de801b0174003800500160084007814502a60efc3dc815700261004097803f0e7a0e1c1248763023213f438a95db070e01741fc83ff0ac60032033c0210016001c02e8005001e1004009873d070e0fe41d583ff006e08dc459806726f20f1c86181a908463a94380903901c60ca49d18a090f721e7c029857d00f21fbc1808b3480f3068c4dc89fc80cf001c002800b00420ffc1c383ab046e1cf41fc8037055e5a0c062805311e22cd2010c0070026002c00383870042452c03380718c4e0e1c13a83f90131019e003800b0e7a019c038838704923fbc1d48077800a48ca038c007070e002c03383af00420ab4313873d2296519c4ed807108020014188815e80e3100447e4067800e004c003838700420eac142827507f2002c313873d00ce21b45d8836680cf002c39e8021000e0e1c1d5862707f20ffc09880ff0a0a1c5489689e5070e0eac14283f90802189c1ff873d0c920614033871500c5019e1c383ab0e4a0d3c14283f908020ffc282933d0bca03fa024c05d000e0014007400b800e100400580070752002c003802f07fe01241fc800500ce01c40a9868f01924f02038cbf52a7e192a033c3ff2be20fe400980050ff62fd40fb864b0aea5114032826707ba0d7c4c489b7133626bc4a6898508ee103c051830d29da3292032ca29147228c416885bb05450126003802f07f2002c097801307fe00144a7804902a605143c4864b089e511422e868f0492019429a8067221a01f40da81a905560f12033c68f0a6a04bc2d781b900ce01c403b881d0ad901de74c882900ee2d9c5ca8bb7165501de1bb94970e921afc203840f0e120f144f8949480e31a3c58b8b5116ae2d141768a6301020d7c5a9830d01d61c0c8bd860680cf28a45178a3f147228c423b83771dfd0196a22844f04ca08342e692cf06be01942b68379103a209c41487f10f4e019c5c18a07032e4c5418c8e0c80cf019c5ad89ed15f608bca864067828215247918b1e80cb2d445ab8b4913d252c439488bc8093253c097801307fe0e1c00280cf17ea1c6c32591f908ca174c03383f30746046c0248535221a127c03290b322220622024c20d048609f403f89a7136e05044cd400b800e0e1c0178013001601240378071075609d4142800507fe0fe403b8083180203d49b98649278200ec0b380790d7a2bdc5a1833b06be103c64d8e45062a3bb4717407994ca29e452e847708a232b427184a880ef572c248916d012901c61c383ab050a0fe41ff86490c261dc40fc80eb0c0d01be0bc80068093002c0038387005e0eac14283ff009205e40378007000a07dc79c86bd04cd01be8869387052d019e0fb86b7038101262e98007070e00bc54483aa8017019c003802f0026002c024838707560a1413a83ff07f20014967826b11f205f43c4806f0786) (q (ReplayFast.packedGroup 6 0x26c13a8649234a058c0b38629004a19fc04a957509225874a64800113c21af44e14001820a02840a2807d00010286238944681370fe4064406d87aa00fa005c03b001618548d281630e12185cb0e8065043604443d440658d0a01461ff806e809326f402482548017002c01d961d0c320066384810f0071002e0308163007619fc342861d0e021d9c8ce91070a76461404a86292aea1244b0e80610c0e132407291cd05f60144324846b01064494032865f01de0064005899a80a318a4b0e864b1f920144036403b813a026c00e83f907fe00ea04dc3f90e061d9c009867f13e2001405086292c3a45a4325843d0dee11ac1ff810d29c653b42e5824b013502863819106812b025404ec68500dd025e1018bf30c39025604b8005012a027481c811f0c3902762f9800507f219fc04b82810c525874364810b0842192404a809d002e05cc514409d8be60fe404b82810c525874364867f0216192404a8421197205cc11d4097812a18a432580970bd6013204bc62907f25874a82800507fe18740868159047a00e204ac5c90071023e0498a3108ee28a202dc05b0d0a023a02dc05b012e1304472867305321a9404a86d90f5223ac10e409787f6077202dc3fb00b613040ee408f87f201ba02dc3fb07fa0fc41f5805b048214d429885010bd21c6c3aa902a80b70fc42f485510e360fbc02d403f812e001c4be8a87007e2ba41ff8a45266a0fe4200808f000e2b344eb8013084232e450b802d04ea0e2c1d5851f02ae465c0138adf03e2076c6c882bf1b19023e00383ff07f2004c479809d05220284232808e81430a4405083ab028a09243ad8bf1017e0d4c17f40a18c521c8c38e838d186502760098af307f22b3420089d719722914479828507520e9435e8ad5056e009c56f81db283e2b740bf855b0f0902661c68505092d023e00383ff011e291201fc007150e1aec01f4097831e00e202bc02715bd00e602b803880fb1de403e4063a67a02e49a2806280e3001c3cb404993da11dc4ef4047800e2b5c1e883d5153e0014516404180fa1ea48834025a18e100c05e4021804214a2001c0030c5209e40248aa70c3e1a143408005004a1afc03b80150126010403f872f00e2194a012c3fb000618a413c8049154e1a04049861f0d0a001400a8077004a001c9ab879700fe16cc2a486c101aa40f2012c0030c561a0438c802529a60fec314862d07ea09e40248aa7000a024c321861f0d0a0aec184863b002a01dc0208e751c1e38f4023824d04d21ebc7b080710ca6195c3989259052901c642c883100fe01ac5a986ab16a901ae2d98bb6808302ac049402587f609e40248aa7000a1a0404980030c52187c3428493002a01dc0ef8377004a1d1c44288550156194a012c0071971000e13c864b004a443c11680a10d020054a22844f0d0a000c02086170b99010600a80050082001c03b93570b6601fa020c223006a0fec00a80050126001c3cb807726ae01fc0208549239602c4429806a800709e43258097006a1a04049802509da02cc2758325221e08b4001801507f60d8497184030d0a00141848071206e0b6c04e861d014a02640e690c3211a0494057860107121e5c0a6807e813b005422785af013901c613c864b006a1a04049802509da13ac887822d002a0fec22784030d0a00141848071270a0264a33861d0e4e16bc003807726ae1f3403f4071800a01c40c7803880e309e432580970d02024c01284ed016613ac887822d00060fec00a8361089e001420180a300e218742d785d301520b940e4816901ca0a9402080b11056161c03f40b1903e159c5a98adb0d162be2057c5e924061d82054c5470bd25312038d445000a4b3c2e681d300e1028ea2280052186028c96785cd039601c2051d0c3143e1872012c68104f2025c19780071d22028c3258015221e0b94012926f2036174c9294025812e001c05180030d0a02bc3408279065e3a441fd83610576135431d80b1004a17bc37684211972124c7058e49195602a471140b18a2e005429485010e1902be05185170d0209e404b80070006192c00a910f000a1d04197801506c2113c07282f30bde22dc28d807726ae01fc2d9956f00ee4d5c03f80f1284502ae23b807e8147001c13c910f0c96025c00a85cd259e0cbc0018681288a1a1474882e5014604242a140a3800a1e5cab7807700fe509423b85231cfd000e13c809707f600548878403000a038c06c8003065e027c183802d03d6184401a80a3048a4b3c2e68c788147038c1b086cf0bda516204fc4bb0f7e441a038c98913b201c45de4099a59e4e1409095f301323b345aa8b711586053c5c040998126041c09d4003813209e432584ed012e0c94887822d01b2038c3408015288a0fec1b0845d25c6100c3428005013e49bc16d80a3083e02941228ecb0bea000a052c61d0385000e0018cb9092635847358e6f0b0601fa051c0e30cf653cc09e886d02fa1ce4a2d409f84f21a0400a800505ca001c07182b9005a18440698038813309e4325910f002a113c2d780050d02027204bc2790c960d9404b809f01ba0264227910f0d02001400a92cf0139027e34295c50fe90276003956f00ee4d5c22d807e81330cac01e4097813e14443fa4093800e55bc0498005147102560f484dc8127001c0e34091800e1d5a02bc00500ad021e00393568103) (ReplayFast.packedGroup 6 0xbe2f986d50a6a3ec40178371079e029a013c00d0026009c0238a9b00962ae400086b500e1012e01380130206011e013804b001a004c38c88d5008e004c1298001002601bc00980030245011e36a86a11f6212ec3e5806e804f1d3439b80a50096009c88384ad001a17bc39a80930152011c0358076808f20ac41a90a100e9009e39a804b001a1c6475b86d50d42009c29a84bb2a0a04b40534027801a17bc39b873500963adc38c86d50d42563c39c95591d22011ca62809301520cdc044846908ee38947798e750c9e20749bf80270d722b52013cae9004e2d72025c7390e6a024c025809b001a17bc39b94c5015201cc04b8035027e4b9419b85ef08aa163c356881d26fe2bba04bc04b03b901ce00991928097012c006800100cf004c038404b8d6e012c355873900262bbc5608a7d00060f4c51d404b813e0036025800d00e61764033873900ae1aac57886850d5a2ba2039c73900962b5403986b515e101ce39c8ad50d720184574404b87a2012a023c737002601fa006c73700961cd404980b10e721c9c006804700e6025c5bc86ad16fd01cea628b45016e01ca04bc73501260034023809b012e1ce457486ad15dd026e31086251711025e0258381008e1cdca62873501265084412809708862d1c9778b6c812f0cdc023c00d00ee1cdc02580670e6a024c05887390e4e025c3428046812f531404b8b5b15ca2dfc23b8381177d025e09d85230d5648345a94047972e2e045788b6516e218941c08442801b1cd40498737001a011c0308b6516e22ca45c08719013612b40504047801a1cdc025873501261ce40238b8115e22d945c58b71070218842218b28808f011c39b94c500961cd404980b10e721c9c38c86d52ab2173419b86a11d2212b4ac780b708ee02d47148e8315ca025c5bc40b795ba2d741c08398816b11dc04d8f0d1c522db456f80978c9e11541c091be808f012c39a80930e721cdc0238b4515b62d1c5a683810c42110c19b400d8e6e012c39a809301621ce404b8047168a2b6c5a38381001a2d343108443162d003602386f90b9a2c5c1768bab0a46003473f40978e6e004c03f80b10e6a024c04b80f700ed012e00980b500e204dc00980b500e22a9439b8aa90086019c39a80930e3202dc13c864b152e113c02540b7816a004c09140b5802602d40308ab8816b004c1c98013154a019c058868515722afc39a809300261c643428ab90c421cdc55485490e722a1c39386d521ea2a3c1c28341066d015e02b8aee81631cdc96740af8b9656cc2bb405f80de00040028013147e285c208816300ca023c507805f14660fe42108a1d0d6228ec314842d29860b4410d8ca71e4a31ca02fc005137a004c51f805f07f22872055c5cd154e1752054c013010d029e34680010d1d02961cd807e810b011404285788147580c049403f87aa0f6415d803e81431d34350409f822e0004a95409b9d1e153439784770b6e2e1a010c6d50bfa17e418986a309c2008204cc6b300e1025e009804280a3014455c409584f201ba047c9bd045e28d2046c48900e1022e396835d16cd018e528811501c2029c2308155225e018a017c6dd01ca1d541a58708805b1ad4359808b005e2c8429185b7005a0cd4209800715cd022e046808b005e1d0c2c08609012618bc0f1808f110646dc359800715d1023e41a86b31f862db2045c02f0d66022c590402f811a023c209800700ee148c2db802d0102183435f8841106a3f0c0178ade811f023c19a852300ed023e2db8076811b1be43048b1303ce16dc19a8413000e2b52045c5b70a460a6a03cc00713ad01d6003935080db036c1e6405980b6115a02ac0072859014e003936680a3001c972404f800e4f32026c00728450126003947c8087001ca12404180e20e6c002806d147900ee01d8a8b000e010201dc0051436001c01d404187a22b1a01dc3d5158d00b63618080804f0e041de40258006014200bc007002d000604e8005073600fc00083ff07aa0ad200ec00300dd006e394872f16cd0066357800b800e4d72000d61d000214d40058019003a002c00086290a6a54143428f0080171a140058629000214d4a829255000214d431495052c3a027c00d80e4803b18a418e94cc8037000429a84f30982184c00d805d288d006e005836f0002117423286290a6a58742f9809702c6026405d400b800214d430e86292a0a5874aba86850016006c2e48a850b51006e0008535001613cc2608629234a55d4303400b800218a4005864b221e14d48d281630e12187433f86852a0a13ac11686a70482467400d944700b62404016825f00ea1c6c88083c7004e0f5450e842d147d006e04b82030b2a0fbcada400b800214d48d281630d0a1874314961d0c92151430995db065a014c05c84bf288e025c9ef8099050d0006000800b04fe0a14037400b80ca000400e803b0cfe0254314957509225874342864b1252013c02a846700361c248d281630016043c2da85d300f1002e04a803b0cfe18a4aba849100021a1400e89290126192c027801b234a058c024805500b2007cb0e81110082002a00dc0010c52192c02a8059009e00ec33f8093003a1a14494801b012a55d42488701009a1d9c30c80250bde058a012c04900160fc40f5400b8086023c5d240018d0a0144342806f07f200ec0058685011a022c0828eaf08a6))) (q (ReplayFast.packedGroup 6 0xc435680b10d7600545318a8118aa21342568063006601445328039006a2a0c00740338a9600c403583df0d5a02c435d8033006a024c3108729260a46fc0ed8383000610044e140358e761a0ca7f809b111a025cada4033806201ac1ef8a651de220743ef8033006e53fc39e82e72bc22912019c03100d61cac01d8092802b008401886ad016200b43da801b086200541ff8093087e000c1c18035010e18840358032806b16bc2da810f221900ce178807e803700b401e802100621ab40588035006610c41fd8015012610fc57c8afb0c42006c03b86bf00d6014477888510ca500ce01080310d7600ca01dc0771dfd00d601080310d7600d4019c033149900d60038035007a0fec57c803b00da2b343f68b0c807b00240334021800e00b401f8020805b002402040258802000a00ec0a90d0a001c02f40098d6a0094596801d001200f435a8b2f00d22d0c30486ab01621be4016807503ce011a016c6b500d22d0c35580b10df20be4051802d006900f600a801c804b1acc0188025003b029400e40098df2002420184010151002635b80090112007637c8003000a0172004c00907fe000a004c01d007a0024029403d8736029a004c6b300620fec1cd86ab01623d7c37c8059007a152c0038055009e00bc65c868106c604fc049844f001100f6314806300b6441c353803d0166140200ec39b0d6600c400e8068801b00c400680130131019e006806680df2a3c003948280d3003400980ac806700cc1cd800700d201c40378685148a1aec018407187a200ca034c06900e200ca034c0a50065017601f831e80670fe40014019802a01ec00c804b0061006600c85c70071006688a80391532117c0a381570032001c01991a704e100ce0ab806e8033006401c81570139006600c8aa70071006600c80330072171c0ab8a9900d201bc22f868129a500ce00c80390b8e08949ea8019010200e42e38a9908be051c0aa80b52a56291c11280072c3a00cc20a80cd06fe0bf403e805d07ed02d60ab8038803302d408d80070a9e41140aa8a9908be0064b0e862900660e5c1bf82fd27aa1d6428f829f0d0a032a00cc0b1000e41140ab8019000e2a9c82240b5802a02d400280391e26101205ac081016a291c1d38414816b001c02f868e80e30e6c03840af8d5e02c2056c071014f1ad400540a395ee1ad45854027804e002a011c513004502360038a44810b00fc51f800500a90206789803880f71ff401c4079814215e202fc03f00bd01de23b807680db16f403b404d8bd20132031c4c100990186263804c80bb0d54212401f803e0212015c5cb00c5007e00f802a80b7038c31140478b620202021d61b008e00e2001c04300e21acc01886b51536048c00180ac80870034562807900ba290435d86bd00622a6c000804300c21fb402d406180ee010c2d793e50b6e01ec554405d80ba2a6c35c806080bb0034562806d00f2001c54392c511061f841fd8a8f03420172036c0b100da023203cc9cd00f2100c091407980f200c435d8035148101e600681631399017602e804c80db1ab4030c09d006101760fa8a8f081e1e9420a8aa880b7001c54340598736021a023c5cb10d100be1e88078804f0014515400f880a0014053400d800e003c1fe800c801f00fc003800f00431a1402f400f800e0034007805b00420802007c0610062004c35c800b008e1a3400780270ea6001c006841b004200ba025c6bb017900be47587090f960dc4476400f800e003a013c02f004e1b540f9831304f5009e05d80b08043001c1fd800c801f004c8d3400d817602c4030800d001e0164100400f801a02ec05886d5001e069c1f487192ab21a84250802f27960bfa007c00d017602c402e86d512420b8c25d8a53001a02ec05882e3095a112402680610062248401780130a3614e47538405001e1cdc18980c300da1c8431b80210afa43fc0a4847280431aec5388a63294e4412007c00d017602c4224802f275a009c9e580c2801b02ec05880af00ba00bc1b691a5016a003c201804b0e361c6439b800d2ab2028c19080b90aed003e0178021001d02d605d80b1072a01840188013016902f60448a408177017434280ba817317542bb857d038a0b92057c05d0d0a00c405b80471d22556438c86370de102b601f8a10808f1a0c02e402f800200c405b802f08660004018802f033602b404986210806004c2f980b90bde013454d8b2f09c2278456a854d15ee0e0442d81db08121f8c1f3402f8daa17bc05e802f008e17d40f983e907d61a8a023c5ef015d00be36a80010a6a011c0178719053a1a84a8284bb025900be49085f5005d011e0098046817b248400980270bea02f401780478562011c20240bd8002080205dc6ad006102e600086b9006102be12b87190d4202bc01c40b78d5a02c205ac6b9001502c60038aef007e0f4451d8005158102a60388123014b1adc04440a389ce4482050c5510099026e21894ff0da6538c7d840978da614d47d88f010405011e63780468123100c01886bb0113001c9cf40839f7a56a2028c5b300ed011e2f986df0bea011c072403181220014028402b806200ac041408582d6540203ac6bf0d8a028a039c5cb010901360268005007e28ca035c45500ed012e00981f301860d2c1a891a5212a266426084152795011e36f85ef03ca0ac40968339014d) (q (ReplayFast.packedGroup 4 0x16ac17b86a70046018403c820f065e1ddca72852d08a500360048003000a001c00080428017000c00380090016027c00340018006001c00095c4800f000c00480072c6e5874057890c800f00141ff80050006019405680050006002400c961b07fe0114af780950155001600380130009002e0158038800f0074001400588020012001c003004a0244001c00d000a00c4001806f07f6012a001c00900320034002807f00aa001c1ef8cb90006003c3d2802e8007001c00683df1972001402a80310012006403f8faf11061f8435c8003001655740ea8010800b002400c8007011600e401f800507f2055c51f8a1d002e005405080792a7216bc047913914690056004801914621e944de4011801202840268063016d003e2a68ac5151e27340148a8680130024007803f0022010403280310d72009a008c03f00221af40134011807e283c00280bc801f00cc001802d002a006c003800f004200c435680870092100c035802f2aa6004440e80571d3246da019c3ff002900b601e8084802b003c00d802d007a008401886ad01621aec5318a81294e01ac00a95d9012618843948033006a46fc2a3804d03aa001c1ef8a43148a020c1084035870a0232019c7290a9649b48df9413103a0f844fb4015895a3f2c031400f80360f7c016803d0042) (ReplayFast.packedGroup 1 0xa0ffc0028403001a00240018005001618a40038001003e00e42e5807304e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41738 : (runProg 6 (evenMask 217) (s41738,get4 s41738 0) p41738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h79 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s41738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z5049 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6821,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7513,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩⟩,⟨⟨Z179,Z3881,Z179,Z179⟩,⟨Z908,(R (R Z5312 u60 60) u124 124),Z908,Z908⟩,⟨Z1790,Z6950,Z1790,Z1790⟩,⟨(R u116 Z2696 116),Z7826,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4500 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1072,Z5574,Z1072,Z1072⟩,⟨(R u7 Z1990 7),Z7114,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z2910 116)⟩,⟨⟨Z529,Z4816,Z529,Z529⟩,⟨(R u57 Z1239 57),(R (R Z5850 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z7298,Z2189,Z2189⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z722 7),(R Z5127 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6864,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 Z2509 57),Z7600,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z4012,Z247,Z247⟩,⟨Z945,Z5376,Z945,Z945⟩,⟨Z1829,Z6991,Z1829,Z1829⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u65 Z422 65),Z4684,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1107 94),(R (R (R Z5696 u60 60) u100 100) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2044,Z7157,Z2044,Z2044⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z556 28),Z4882,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1302 28),Z6716,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u111 Z2228 111),Z7349,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z806 u79 79),(R (R Z5206 u60 60) u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1695 65),Z6897,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7684,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z298,Z4124,Z298,Z298⟩,⟨Z973,(R (R Z5413 u60 60) u124 124),Z973,Z973⟩,⟨Z1905,Z7046,Z1905,Z1905⟩,Z2826⟩,⟨⟨Z461,Z4735,Z461,Z461⟩,⟨(R u7 Z1146 7),(R (R Z5750 u60 60) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),Z7202,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z3069 u124 124)⟩,⟨⟨Z583,Z4934,Z583,Z583⟩,⟨Z1386,Z6750,Z1386,Z1386⟩,⟨Z2257,Z7414,Z2257,Z2257⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),Z5274,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z6924,Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z7771,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4276,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u116 Z1012 116),Z5488,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1937,Z7069,Z1937,Z1937⟩,Z2862⟩,⟨⟨Z489,Z4778,Z489,Z489⟩,⟨(R u32 Z1200 32),(R (R Z5809 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2131,Z7264,Z2131,Z2131⟩,Z3325⟩,⟨⟨Z621,(R (R Z5010 u60 60) u124 124),Z621,Z621⟩,⟨Z1459,Z6786,Z1459,Z1459⟩,⟨(R (R Z2320 u46 46) u61 61),Z7467,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 Z681 94),(R Z5061 u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 Z1554 32),Z6834,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2454,Z7535,Z2454,Z2454⟩⟩,⟨⟨(R Z189 u100 100),Z3885,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z913,Z5330,Z913,Z913⟩,⟨Z1808,Z6967,Z1808,Z1808⟩,(R (R u116 Z2714 116) u124 124)⟩,⟨⟨(R u71 Z367 71),Z4532,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,(R (R Z5582 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z7121,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z543,(R (R (R Z4847 u60 60) u100 100) u124 124),Z543,Z543⟩,⟨(R u121 Z1268 121),(R (R Z5858 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z7302,Z2213,Z2213⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z770 32),(R (R (R Z5136 u60 60) u100 100) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6884,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2538 121),Z7614,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z270,(R (R Z4042 u60 60) u124 124),Z270,Z270⟩,⟨Z952,(R (R Z5388 u60 60) u124 124),Z952,Z952⟩,⟨(R Z1839 u52 52),Z7005,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z430 65),(R (R Z4703 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1114,(R (R (R Z5705 u60 60) u100 100) u124 124),Z1114,Z1114⟩,⟨Z2053,Z7169,Z2053,Z2053⟩,(R u57 Z3029 57)⟩,⟨⟨Z561,Z4890,Z561,Z561⟩,⟨(R u94 Z1331 94),Z6727,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u111 Z2234 111),Z7377,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,Z5229,Z811,Z811⟩,⟨(R u65 Z1703 65),Z6906,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),Z7704,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4182 u60 60) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z981 28),Z5425,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1914,Z7053,Z1914,Z1914⟩,Z2839⟩,⟨⟨Z473,Z4747,Z473,Z473⟩,⟨(R u71 Z1161 71),(R (R Z5772 u60 60) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z7227,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4946,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1390 u92 92),Z6756,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2275,Z7433,Z2275,Z2275⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z887,Z5289,Z887,Z887⟩,⟨(R Z1759 u100 100),Z6928,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2647 116),Z7778,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4308 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1032,(R (R Z5497 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1954,Z7074,Z1954,Z1954⟩,Z2866⟩,⟨⟨Z493,Z4785,Z493,Z493⟩,⟨Z1215,(R (R Z5821 u60 60) u124 124),Z1215,Z1215⟩,⟨(R (R Z2159 u46 46) u58 58),Z7268,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3341⟩,⟨⟨Z644,(R (R Z5019 u60 60) u124 124),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),Z6794,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7475,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u94 Z692 94),(R (R Z5086 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 Z1560 32),Z6849,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7557,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3976,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z921,Z5339,Z921,Z921⟩,⟨(R Z1816 u100 100),Z6977,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩,⟨⟨Z386,(R (R Z4584 u60 60) u124 124),Z386,Z386⟩,⟨Z1082,(R Z5660 u100 100),Z1082,Z1082⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7137,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u57 Z2945 57)⟩,⟨⟨Z547,Z4861,Z547,Z547⟩,⟨(R u121 Z1276 121),(R (R Z5864 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,Z7323,Z2219,Z2219⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z775 32),(R (R Z5163 u60 60) u124 124),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6888,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2547 121),Z7638,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z4058,Z288,Z288⟩,⟨Z964,(R (R Z5401 u60 60) u124 124),Z964,Z964⟩,⟨Z1893,Z7018,Z1893,Z1893⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨Z441,(R (R Z4716 u60 60) u124 124),Z441,Z441⟩,⟨Z1129,(R (R Z5730 u60 60) u124 124),Z1129,Z1129⟩,⟨Z2059,Z7183,Z2059,Z2059⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z565 28),Z4898,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1347 28),Z6735,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2243,Z7388,Z2243,Z2243⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R Z5247 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z6912,Z1723,Z1723⟩,⟨Z2632,Z7711,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z4220,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z997,(R (R (R Z5452 u60 60) u100 100) u124 124),Z997,Z997⟩,⟨Z1922,Z7057,Z1922,Z1922⟩,Z2851⟩,⟨⟨Z479,Z4758,Z479,Z479⟩,⟨(R u71 Z1169 71),(R (R Z5781 u60 60) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z7241,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z597 u92 92),Z4952,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6764,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2291 u124 124),Z7443,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3546⟩⟩,⟨⟨⟨Z155,Z3840,Z155,Z155⟩,⟨Z894,(R (R Z5296 u60 60) u124 124),Z894,Z894⟩,⟨Z1763,Z6935,Z1763,Z1763⟩,⟨Z2652,Z7798,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4362 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1050,(R (R Z5506 u60 60) u124 124),Z1050,Z1050⟩,⟨(R Z1973 u118 118),Z7078,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2874⟩,⟨⟨Z506,Z4793,Z506,Z506⟩,⟨Z1227,(R (R Z5835 u60 60) u124 124),Z1227,Z1227⟩,⟨Z2166,Z7278,Z2166,Z2166⟩,Z3357⟩,⟨⟨Z650,Z5036,Z650,Z650⟩,⟨(R u94 Z1481 94),Z6800,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u111 Z2432 111),Z7489,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z710 7),Z5101,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1592,Z6857,Z1592,Z1592⟩,⟨(R u111 Z2489 111),Z7582,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3988,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z941,Z5367,Z941,Z941⟩,⟨Z1822,Z6984,Z1822,Z1822⟩,Z2757⟩,⟨⟨(R u1 Z398 1),(R (R Z4644 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u54 Z1095 54),(R Z5675 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7145,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z552 28),Z4867,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1282,(R (R Z5871 u60 60) u124 124),Z1282,Z1282⟩,⟨Z2223,Z7336,Z2223,Z2223⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z797,(R (R Z5185 u60 60) u124 124),Z797,Z797⟩,⟨(R u1 Z1672 1),Z6893,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,Z7659,Z2556,Z2556⟩⟩,⟨⟨Z294,Z4084,Z294,Z294⟩,⟨Z969,(R (R Z5406 u60 60) u124 124),Z969,Z969⟩,⟨Z1898,Z7038,Z1898,Z1898⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z453,(R (R Z4730 u60 60) u124 124),Z453,Z453⟩,⟨(R u7 Z1139 7),(R (R Z5741 u60 60) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,Z7194,Z2072,Z2072⟩,(R u121 Z3057 121)⟩,⟨⟨Z576,Z4914,Z576,Z576⟩,⟨Z1379,Z6742,Z1379,Z1379⟩,⟨Z2249,Z7407,Z2249,Z2249⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),Z5264,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z6919,Z1735,Z1735⟩,⟨(R Z2637 u52 52),Z7723,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4246 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 Z1003 116),Z5467,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1928,Z7062,Z1928,Z1928⟩,Z2855⟩,⟨⟨Z484,Z4767,Z484,Z484⟩,⟨(R u71 Z1175 71),(R (R Z5794 u60 60) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z7257,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318⟩,⟨⟨Z605,Z4969,Z605,Z605⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6780,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2295,Z7457,Z2295,Z2295⟩,Z3566⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨Z903,(R (R Z5305 u60 60) u124 124),Z903,Z903⟩,⟨Z1779,Z6940,Z1779,Z1779⟩,⟨Z2658,Z7811,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4414 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1058,(R (R Z5549 u60 60) u124 124),Z1058,Z1058⟩,⟨Z1977,Z7103,Z1977,Z1977⟩,Z2878⟩,⟨⟨Z518,Z4799,Z518,Z518⟩,⟨(R Z1232 u96 96),(R (R Z5841 u60 60) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7293,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3375⟩,⟨⟨Z654,Z5043,Z654,Z654⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6809,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u111 Z2439 111),Z7497,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z5052 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6831,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7515,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩⟩,⟨⟨Z181,Z3882,Z181,Z181⟩,⟨Z909,Z5320,Z909,Z909⟩,⟨Z1791,Z6952,Z1791,Z1791⟩,⟨(R u116 Z2699 116),Z7829,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4501 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1073,(R (R Z5575 u60 60) u124 124),Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z7117,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z2911 116)⟩,⟨⟨Z535,Z4822,Z535,Z535⟩,⟨(R u57 Z1242 57),(R (R Z5852 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z7299,Z2198,Z2198⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,(R Z5129 u100 100),Z758,Z758⟩,⟨(R (R Z1603 u79 79) u96 96),Z6865,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 Z2512 57),Z7604,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z4020,Z267,Z267⟩,⟨Z947,Z5377,Z947,Z947⟩,⟨Z1831,Z7001,Z1831,Z1831⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z4686 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1108,(R Z5697 u100 100),Z1108,Z1108⟩,⟨Z2047,Z7158,Z2047,Z2047⟩,(R u121 Z2963 121)⟩,⟨⟨Z557,Z4883,Z557,Z557⟩,⟨(R (R Z1313 u30 30) u58 58),Z6717,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2230,Z7362,Z2230,Z2230⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z807 u79 79) u96 96),Z5208,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),Z6900,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),Z7697,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4144 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z975 28),(R (R Z5415 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1908,Z7047,Z1908,Z1908⟩,Z2827⟩,⟨⟨Z467,Z4737,Z467,Z467⟩,⟨(R u7 Z1148 7),(R (R Z5752 u60 60) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u100 100),Z7204,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3211⟩,⟨⟨Z585,(R (R Z4935 u60 60) u124 124),Z585,Z585⟩,⟨Z1387,Z6751,Z1387,Z1387⟩,⟨Z2260,Z7419,Z2260,Z2260⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R (R Z5275 u60 60) u124 124),Z859,Z859⟩,⟨Z1756,Z6925,Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z7772,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4284,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u116 Z1015 116),Z5490,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u54 Z1940 54),Z7070,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z2863⟩,⟨⟨Z490,Z4781,Z490,Z490⟩,⟨Z1205,(R (R Z5812 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2136,Z7265,Z2136,Z2136⟩,Z3326⟩,⟨⟨Z625,Z5013,Z625,Z625⟩,⟨Z1461,Z6788,Z1461,Z1461⟩,⟨(R u111 Z2332 111),Z7469,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z683,Z5063,Z683,Z683⟩,⟨(R u32 Z1555 32),Z6835,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2472,Z7538,Z2472,Z2472⟩⟩,⟨⟨(R Z190 u100 100),Z3886,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z914,Z5333,Z914,Z914⟩,⟨(R Z1813 u100 100),Z6971,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u116 (R Z2715 u100 100) 116)⟩,⟨⟨(R u71 Z368 71),Z4540,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,(R (R Z5584 u60 60) u124 124),Z1077,Z1077⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7123,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z544 u79 79),Z4849,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z5860 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u47 47),Z7303,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z771,(R (R Z5146 u60 60) u124 124),Z771,Z771⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6885,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2541 121),Z7634,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z271,(R (R Z4044 u60 60) u124 124),Z271,Z271⟩,⟨Z954,(R (R Z5395 u60 60) u124 124),Z954,Z954⟩,⟨(R Z1843 u52 52),Z7008,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R u65 Z431 65),(R (R Z4704 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1116 94),(R (R (R Z5707 u60 60) u100 100) u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2054,Z7173,Z2054,Z2054⟩,(R u57 Z3030 57)⟩,⟨⟨(R u28 Z562 28),Z4891,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6731,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2235,Z7378,Z2235,Z2235⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z5232,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6909,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7705,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4184 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z982,Z5427,Z982,Z982⟩,⟨Z1919,Z7054,Z1919,Z1919⟩,Z2848⟩,⟨⟨Z476,Z4748,Z476,Z476⟩,⟨(R u71 Z1163 71),Z5776,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z7237,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z594,Z4947,Z594,Z594⟩,⟨(R Z1391 u92 92),Z6757,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2281,Z7436,Z2281,Z2281⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z888,(R (R Z5290 u60 60) u124 124),Z888,Z888⟩,⟨(R Z1760 u100 100),Z6932,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2648 116),Z7781,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4310,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1044,Z5498,Z1044,Z1044⟩,⟨Z1957,Z7075,Z1957,Z1957⟩,Z2869⟩,⟨⟨Z499,Z4789,Z499,Z499⟩,⟨Z1220,Z5825,Z1220,Z1220⟩,⟨(R (R Z2161 u46 46) u58 58),Z7271,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R Z646 u79 79),Z5020,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u94 Z1475 94),Z6795,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u111 Z2428 111),Z7479,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u94 Z695 94),Z5088,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1566,Z6851,Z1566,Z1566⟩,⟨(R (R Z2480 u46 46) u64 64),Z7563,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3979,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z926,(R Z5354 u100 100),Z926,Z926⟩,⟨Z1817,Z6978,Z1817,Z1817⟩,Z2719⟩,⟨⟨Z387,(R (R Z4614 u60 60) u124 124),Z387,Z387⟩,⟨(R u54 Z1083 54),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2019 71),Z7138,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z548,Z4862,Z548,Z548⟩,⟨(R u121 Z1277 121),(R (R Z5866 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2220 111),Z7328,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z777 32),(R (R Z5170 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z7639,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z4060,Z289,Z289⟩,⟨Z966,Z5403,Z966,Z966⟩,⟨Z1894,Z7021,Z1894,Z1894⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨Z446,(R (R Z4722 u60 60) u124 124),Z446,Z446⟩,⟨(R u7 Z1132 7),(R (R Z5736 u60 60) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,Z7184,Z2064,Z2064⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z566 28),(R (R Z4899 u60 60) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1349 28),Z6739,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2244,Z7394,Z2244,Z2244⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R Z5254 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6913,Z1724,Z1724⟩,⟨(R Z2634 u52 52),Z7713,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4232,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z999,Z5458,Z999,Z999⟩,⟨Z1923,Z7059,Z1923,Z1923⟩,Z2852⟩,⟨⟨Z480,Z4759,Z480,Z480⟩,⟨(R u71 Z1171 71),(R (R Z5784 u60 60) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z7243,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u111 Z3257 111)⟩,⟨⟨(R Z598 u92 92),Z4960,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1396 28),Z6768,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7453,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3550⟩⟩,⟨⟨⟨Z156,Z3841,Z156,Z156⟩,⟨Z897,Z5299,Z897,Z897⟩,⟨(R Z1764 u100 100),Z6937,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2655,Z7799,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4364 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1053,(R (R Z5508 u60 60) u124 124),Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),Z7086,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2875⟩,⟨⟨Z514,Z4794,Z514,Z514⟩,⟨(R Z1229 u96 96),Z5838,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2171,Z7279,Z2171,Z2171⟩,Z3359⟩,⟨⟨(R Z651 u79 79),Z5037,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1485,Z6802,Z1485,Z1485⟩,⟨(R u111 Z2433 111),Z7490,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z713 7),Z5108,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1594,Z6858,Z1594,Z1594⟩,⟨Z2498,Z7584,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3996,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z942,(R (R Z5371 u60 60) u124 124),Z942,Z942⟩,⟨Z1823,Z6985,Z1823,Z1823⟩,Z2758⟩,⟨⟨(R u65 Z415 65),(R (R Z4666 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1103,(R (R (R Z5678 u60 60) u100 100) u124 124),Z1103,Z1103⟩,⟨Z2030,Z7148,Z2030,Z2030⟩,(R u121 Z2956 121)⟩,⟨⟨Z553,(R (R Z4874 u60 60) u124 124),Z553,Z553⟩,⟨Z1288,(R (R Z5872 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2224,Z7337,Z2224,Z2224⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z799,(R (R Z5188 u60 60) u124 124),Z799,Z799⟩,⟨(R u65 Z1689 65),Z6894,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7668,Z2560,Z2560⟩⟩,⟨⟨Z295,Z4108,Z295,Z295⟩,⟨Z970,Z5407,Z970,Z970⟩,⟨Z1900,Z7042,Z1900,Z1900⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨Z456,(R (R Z4732 u60 60) u124 124),Z456,Z456⟩,⟨(R u7 Z1141 7),(R (R Z5745 u60 60) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z7195,Z2076,Z2076⟩,(R u121 Z3058 121)⟩,⟨⟨Z577,Z4915,Z577,Z577⟩,⟨Z1381,Z6743,Z1381,Z1381⟩,⟨Z2251,Z7410,Z2251,Z2251⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),Z5265,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z6920,Z1743,Z1743⟩,⟨(R Z2638 u52 52),Z7726,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4248 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 Z1006 116),(R (R Z5471 u60 60) u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1931,Z7063,Z1931,Z1931⟩,Z2856⟩,⟨⟨Z486,Z4769,Z486,Z486⟩,⟨Z1182,(R (R Z5800 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z7258,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319⟩,⟨⟨Z609,(R (R Z4977 u60 60) u124 124),Z609,Z609⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6782,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7461,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3569⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z904,Z5307,Z904,Z904⟩,⟨Z1787,Z6941,Z1787,Z1787⟩,⟨Z2659,Z7818,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4416 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1062,(R (R Z5557 u60 60) u124 124),Z1062,Z1062⟩,⟨(R u7 Z1981 7),Z7106,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u54 Z2881 54)⟩,⟨⟨Z519,Z4803,Z519,Z519⟩,⟨(R Z1233 u96 96),Z5842,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2186 u122 122),Z7294,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3382⟩,⟨⟨Z657,Z5044,Z657,Z657⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6811,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u111 Z2441 111),Z7500,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R Z5054 u60 60) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6832,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7518,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨Z184,Z3883,Z184,Z184⟩,⟨Z910,Z5321,Z910,Z910⟩,⟨Z1802,Z6955,Z1802,Z1802⟩,⟨(R u116 Z2705 116),Z7833,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4506 u60 60) u100 100) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1074,Z5576,Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z7119,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2914⟩,⟨⟨(R Z540 u79 79),(R (R Z4824 u60 60) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z5855 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),Z7300,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z759,(R Z5132 u100 100),Z759,Z759⟩,⟨(R (R Z1604 u79 79) u96 96),Z6874,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u57 Z2518 57),Z7605,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,Z4028,Z268,Z268⟩,⟨Z948,(R (R Z5380 u60 60) u124 124),Z948,Z948⟩,⟨Z1833,Z7002,Z1833,Z1833⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u65 Z427 65),(R (R Z4688 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1110 94),(R (R (R Z5700 u60 60) u100 100) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2048,Z7159,Z2048,Z2048⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u28 Z558 28),Z4884,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u94 Z1319 94),Z6719,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u111 Z2232 111),Z7365,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z808 u79 79) u96 96),(R (R Z5220 u60 60) u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),Z6901,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),Z7698,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4172,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z976,(R (R Z5417 u60 60) u124 124),Z976,Z976⟩,⟨Z1909,Z7048,Z1909,Z1909⟩,Z2830⟩,⟨⟨Z469,Z4745,Z469,Z469⟩,⟨(R u7 Z1149 7),(R (R Z5759 u60 60) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u100 100),Z7211,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z587,Z4944,Z587,Z587⟩,⟨(R Z1388 u92 92),Z6753,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,Z7423,Z2269,Z2269⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R (R Z5283 u60 60) u124 124),Z864,Z864⟩,⟨Z1757,Z6926,Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z7775,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4300,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1017 u92 92),(R (R Z5492 u60 60) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u54 Z1943 54),Z7071,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2864⟩,⟨⟨Z491,(R (R Z4782 u60 60) u124 124),Z491,Z491⟩,⟨Z1209,(R (R Z5814 u60 60) u124 124),Z1209,Z1209⟩,⟨Z2145,Z7266,Z2145,Z2145⟩,Z3328⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),Z6789,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2334 111),Z7470,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u94 Z686 94),Z5064,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u32 Z1556 32),Z6838,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7548,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R Z191 u100 100),(R Z3927 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z915,Z5334,Z915,Z915⟩,⟨(R Z1814 u100 100),Z6975,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩,⟨⟨(R u71 Z369 71),(R (R Z4548 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,(R (R Z5586 u60 60) u124 124),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z7124,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z545 u79 79),(R (R Z4857 u60 60) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u121 Z1271 121),Z5861,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2216 111),Z7311,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z772 32),Z5150,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1614 32),Z6886,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2542 121),Z7635,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z286,Z4052,Z286,Z286⟩,⟨Z958,Z5396,Z958,Z958⟩,⟨Z1871,Z7009,Z1871,Z1871⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨Z436,Z4712,Z436,Z436⟩,⟨(R u94 Z1119 94),(R (R Z5715 u60 60) u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2055,Z7177,Z2055,Z2055⟩,(R u57 Z3031 57)⟩,⟨⟨(R u28 Z563 28),(R (R Z4892 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1341,Z6732,Z1341,Z1341⟩,⟨Z2239,Z7379,Z2239,Z2239⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R (R Z5233 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z6910,Z1706,Z1706⟩,⟨Z2613,Z7707,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),(R Z4208 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z984 28),(R (R Z5429 u60 60) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1920,Z7055,Z1920,Z1920⟩,Z2849⟩,⟨⟨Z477,(R (R Z4749 u60 60) u124 124),Z477,Z477⟩,⟨(R u71 Z1165 71),(R (R Z5777 u60 60) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z7239,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u111 Z3254 111)⟩,⟨⟨(R Z595 u92 92),(R (R Z4950 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1392 u92 92),Z6759,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7437,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z891,Z5292,Z891,Z891⟩,⟨(R Z1761 u100 100),Z6933,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2649 116),Z7787,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4311,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,(R (R Z5501 u60 60) u124 124),Z1046,Z1046⟩,⟨Z1963,Z7076,Z1963,Z1963⟩,Z2872⟩,⟨⟨Z500,Z4791,Z500,Z500⟩,⟨Z1221,(R (R Z5826 u60 60) u124 124),Z1221,Z1221⟩,⟨(R (R Z2162 u46 46) u58 58),Z7273,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R Z647 u79 79),(R (R Z5027 u60 60) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u94 Z1476 94),Z6798,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u111 Z2429 111),Z7482,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z700 u110 110),(R Z5090 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1579,Z6852,Z1579,Z1579⟩,⟨(R u111 Z2485 111),Z7579,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3984,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z938,(R Z5357 u100 100),Z938,Z938⟩,⟨Z1819,Z6981,Z1819,Z1819⟩,(R u54 Z2729 54)⟩,⟨⟨(R u1 Z389 1),(R (R Z4616 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u54 Z1086 54),(R Z5666 u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7140,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z549 28),Z4863,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1279 121),(R (R Z5868 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2221 111),Z7332,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3441⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z780,(R (R Z5176 u60 60) u124 124),Z780,Z780⟩,⟨(R u1 Z1663 1),Z6890,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z7652,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,(R Z4076 u100 100),Z291,Z291⟩,⟨Z967,Z5404,Z967,Z967⟩,⟨Z1895,Z7027,Z1895,Z1895⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨Z447,(R (R Z4723 u60 60) u124 124),Z447,Z447⟩,⟨(R u7 Z1135 7),Z5739,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,Z7191,Z2070,Z2070⟩,(R u121 Z3055 121)⟩,⟨⟨Z573,(R (R Z4901 u60 60) u124 124),Z573,Z573⟩,⟨Z1358,Z6740,Z1358,Z1358⟩,⟨Z2246,Z7398,Z2246,Z2246⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6916,Z1726,Z1726⟩,⟨(R Z2635 u52 52),Z7714,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4240,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 Z1000 116),(R (R Z5462 u60 60) u124 124),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1924,Z7060,Z1924,Z1924⟩,Z2853⟩,⟨⟨Z481,Z4761,Z481,Z481⟩,⟨(R u71 Z1172 71),(R (R Z5786 u60 60) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z7244,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z599,Z4962,Z599,Z599⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6775,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7454,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3563⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z899,Z5300,Z899,Z899⟩,⟨Z1765,Z6938,Z1765,Z1765⟩,⟨Z2656,Z7802,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),(R Z4376 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1054,(R (R (R Z5530 u60 60) u100 100) u124 124),Z1054,Z1054⟩,⟨(R (R Z1975 u110 110) u118 118),Z7088,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2876⟩,⟨⟨Z515,(R (R Z4797 u60 60) u124 124),Z515,Z515⟩,⟨(R Z1230 u96 96),Z5839,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2177,Z7283,Z2177,Z2177⟩,Z3372⟩,⟨⟨Z652,(R (R Z5040 u60 60) u124 124),Z652,Z652⟩,⟨Z1487,Z6805,Z1487,Z1487⟩,⟨(R u111 Z2435 111),Z7494,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z716 7),(R (R Z5113 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1597,Z6859,Z1597,Z1597⟩,⟨(R (R Z2506 u110 110) u128 128),Z7597,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4008,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z5374,Z943,Z943⟩,⟨Z1825,Z6987,Z1825,Z1825⟩,Z2761⟩,⟨⟨(R u65 Z418 65),(R (R Z4668 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1104 94),(R (R (R Z5685 u60 60) u100 100) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2041,Z7153,Z2041,Z2041⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z554 28),Z4879,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1290 28),Z6713,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2225,Z7339,Z2225,Z2225⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z802,(R (R Z5190 u60 60) u124 124),Z802,Z802⟩,⟨(R u65 Z1692 65),Z6895,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2566 54),Z7672,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z296,(R (R Z4114 u60 60) u124 124),Z296,Z296⟩,⟨Z971,(R (R Z5410 u60 60) u124 124),Z971,Z971⟩,⟨Z1902,Z7044,Z1902,Z1902⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨Z457,Z4733,Z457,Z457⟩,⟨(R u7 Z1143 7),Z5747,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u100 100),Z7197,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3059 121)⟩,⟨⟨Z579,(R (R Z4919 u60 60) u124 124),Z579,Z579⟩,⟨Z1384,Z6744,Z1384,Z1384⟩,⟨Z2253,Z7411,Z2253,Z2253⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,⟨(R u65 Z853 65),(R (R Z5266 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z6921,Z1744,Z1744⟩,⟨(R u116 Z2640 116),Z7729,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4272,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1008,(R (R Z5479 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u54 Z1934 54),Z7064,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2859⟩,⟨⟨Z487,Z4770,Z487,Z487⟩,⟨(R u32 Z1184 32),(R (R Z5805 u60 60) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2126 121),Z7260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨Z615,(R Z4996 u100 100),Z615,Z615⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6784,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7463,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3570⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z905,(R (R Z5308 u60 60) u124 124),Z905,Z905⟩,⟨Z1788,Z6942,Z1788,Z1788⟩,⟨Z2665,Z7822,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),(R Z4472 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1067,(R (R Z5564 u60 60) u124 124),Z1067,Z1067⟩,⟨(R u7 Z1984 7),Z7107,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2888⟩,⟨⟨Z522,(R (R Z4811 u60 60) u124 124),Z522,Z522⟩,⟨(R Z1234 u96 96),(R (R Z5845 u60 60) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7295,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3384⟩,⟨⟨Z663,(R (R Z5045 u60 60) u124 124),Z663,Z663⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6814,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u111 Z2444 111),Z7505,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3654,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z680,(R (R Z5056 u60 60) u124 124),Z680,Z680⟩,⟨Z1553,Z6833,Z1553,Z1553⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7531,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨Z188,Z3884,Z188,Z188⟩,⟨Z911,(R (R Z5325 u60 60) u124 124),Z911,Z911⟩,⟨Z1805,Z6965,Z1805,Z1805⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z7836,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4508 u60 60) u100 100) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1075,(R (R Z5579 u60 60) u124 124),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z7120,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z2923 116)⟩,⟨⟨(R Z541 u79 79),Z4825,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1265 121),Z5857,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u47 47),Z7301,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z761 32),(R Z5134 u100 100),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1605 u79 79),Z6880,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u121 Z2535 121),Z7608,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z4036,Z269,Z269⟩,⟨Z950,Z5381,Z950,Z950⟩,⟨Z1836,Z7004,Z1836,Z1836⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u65 Z428 65),(R (R Z4702 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1113 94),(R (R (R Z5703 u60 60) u100 100) u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2052,Z7163,Z2052,Z2052⟩,Z3018⟩,⟨⟨(R u28 Z560 28),(R (R Z4887 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u94 Z1320 94),Z6720,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u111 Z2233 111),Z7366,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z809 u79 79) u96 96),Z5221,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1701 65),Z6902,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z7701,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z306 7),Z4176,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z978 28),Z5424,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1911,Z7049,Z1911,Z1911⟩,Z2836⟩,⟨⟨Z470,Z4746,Z470,Z470⟩,⟨(R u71 Z1158 71),(R (R Z5766 u60 60) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z7216,Z2083,Z2083⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z590,Z4945,Z590,Z590⟩,⟨(R Z1389 u92 92),Z6755,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,Z7430,Z2272,Z2272⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z885,Z5286,Z885,Z885⟩,⟨Z1758,Z6927,Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z7777,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z334,(R (R Z4306 u60 60) u124 124),Z334,Z334⟩,⟨Z1023,Z5495,Z1023,Z1023⟩,⟨Z1951,Z7073,Z1951,Z1951⟩,Z2865⟩,⟨⟨Z492,Z4783,Z492,Z492⟩,⟨Z1212,(R (R Z5816 u60 60) u124 124),Z1212,Z1212⟩,⟨(R (R Z2157 u46 46) u58 58),Z7267,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3335⟩,⟨⟨Z635,Z5016,Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),Z6793,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2336 111),Z7473,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z689,(R (R Z5071 u60 60) u124 124),Z689,Z689⟩,⟨(R u32 Z1557 32),Z6848,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7551,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R Z192 u100 100),Z3974,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z917,(R (R Z5338 u60 60) u124 124),Z917,Z917⟩,⟨(R Z1815 u100 100),Z6976,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩,⟨⟨(R u71 Z370 71),(R (R Z4582 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u54 Z1080 54),(R Z5659 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2016 71),Z7127,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z546,Z4860,Z546,Z546⟩,⟨(R u121 Z1274 121),(R (R Z5862 u60 60) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z7316,Z2217,Z2217⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z774 32),(R (R Z5155 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6887,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2544 121),Z7636,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z287,Z4056,Z287,Z287⟩,⟨Z961,Z5397,Z961,Z961⟩,⟨Z1879,Z7017,Z1879,Z1879⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z440,(R (R Z4714 u60 60) u124 124),Z440,Z440⟩,⟨(R Z1125 u118 118),(R (R Z5723 u60 60) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2058,Z7179,Z2058,Z2058⟩,(R u57 Z3032 57)⟩,⟨⟨Z564,(R (R Z4896 u60 60) u124 124),Z564,Z564⟩,⟨(R u28 Z1346 28),Z6733,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2242,Z7384,Z2242,Z2242⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),Z5234,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6911,Z1712,Z1712⟩,⟨Z2626,Z7708,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z316 7),Z4212,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z987 28),(R Z5445 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1921,Z7056,Z1921,Z1921⟩,Z2850⟩,⟨⟨Z478,Z4750,Z478,Z478⟩,⟨(R u71 Z1167 71),Z5778,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z7240,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3255⟩,⟨⟨(R Z596 u92 92),Z4951,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1393,Z6760,Z1393,Z1393⟩,⟨(R Z2290 u100 100),Z7440,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,⟨Z892,Z5295,Z892,Z892⟩,⟨(R Z1762 u100 100),Z6934,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2651,Z7793,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),Z4312,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1049,(R (R Z5504 u60 60) u124 124),Z1049,Z1049⟩,⟨(R (R Z1971 u110 110) u118 118),Z7077,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2873⟩,⟨⟨Z503,Z4792,Z503,Z503⟩,⟨Z1224,(R (R Z5833 u60 60) u124 124),Z1224,Z1224⟩,⟨Z2164,Z7277,Z2164,Z2164⟩,Z3355⟩,⟨⟨(R Z649 u79 79),(R (R Z5034 u60 60) u124 124),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u94 Z1478 94),Z6799,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u111 Z2430 111),Z7485,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z707 7),(R (R Z5100 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,Z6856,Z1590,Z1590⟩,⟨(R u111 Z2487 111),Z7581,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3986,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z940,(R (R (R Z5361 u60 60) u100 100) u124 124),Z940,Z940⟩,⟨Z1820,Z6983,Z1820,Z1820⟩,Z2735⟩,⟨⟨(R u1 Z392 1),(R (R Z4642 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1088,(R (R (R Z5670 u60 60) u100 100) u124 124),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z7141,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z551,(R (R Z4866 u60 60) u124 124),Z551,Z551⟩,⟨(R u121 Z1280 121),(R (R Z5869 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2222 111),Z7334,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,(R (R Z5181 u60 60) u124 124),Z795,Z795⟩,⟨(R u1 Z1666 1),Z6892,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z7655,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,Z4082,Z292,Z292⟩,⟨Z968,Z5405,Z968,Z968⟩,⟨Z1897,Z7037,Z1897,Z1897⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z452,(R (R Z4724 u60 60) u124 124),Z452,Z452⟩,⟨(R u7 Z1137 7),Z5740,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z7193,Z2071,Z2071⟩,(R u121 Z3056 121)⟩,⟨⟨Z574,(R (R Z4903 u60 60) u124 124),Z574,Z574⟩,⟨Z1378,Z6741,Z1378,Z1378⟩,⟨Z2247,Z7400,Z2247,Z2247⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),Z5262,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z6918,Z1729,Z1729⟩,⟨(R Z2636 u52 52),Z7717,(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4244,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1002,Z5466,Z1002,Z1002⟩,⟨Z1925,Z7061,Z1925,Z1925⟩,Z2854⟩,⟨⟨Z482,(R (R Z4766 u60 60) u124 124),Z482,Z482⟩,⟨(R u71 Z1174 71),(R (R Z5788 u60 60) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z7247,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317⟩,⟨⟨Z602,(R (R Z4964 u60 60) u124 124),Z602,Z602⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6779,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7456,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3564⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,⟨Z902,(R (R Z5301 u60 60) u124 124),Z902,Z902⟩,⟨Z1773,Z6939,Z1773,Z1773⟩,⟨Z2657,Z7808,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4408,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1056,(R (R Z5540 u60 60) u124 124),Z1056,Z1056⟩,⟨(R (R Z1976 u110 110) u118 118),Z7091,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2877⟩,⟨⟨Z517,Z4798,Z517,Z517⟩,⟨Z1231,Z5840,Z1231,Z1231⟩,⟨(R (R Z2183 u110 110) u122 122),Z7286,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3373⟩,⟨⟨Z653,Z5042,Z653,Z653⟩,⟨(R Z1499 u125 125),Z6807,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2438 111),Z7495,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z719 7),Z5114,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6862,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2507,Z7598,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4010,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z944,Z5375,Z944,Z944⟩,⟨Z1827,Z6988,Z1827,Z1827⟩,Z2764⟩,⟨⟨(R u65 Z421 65),Z4680,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1105,(R (R (R Z5691 u60 60) u100 100) u124 124),Z1105,Z1105⟩,⟨Z2042,Z7154,Z2042,Z2042⟩,(R u121 Z2961 121)⟩,⟨⟨Z555,(R (R Z4881 u60 60) u124 124),Z555,Z555⟩,⟨(R u28 Z1291 28),Z6715,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u111 Z2226 111),Z7346,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z5192 u60 60) u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1694 65),Z6896,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2579 54),Z7673,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z297,(R (R Z4116 u60 60) u124 124),Z297,Z297⟩,⟨(R u28 Z972 28),Z5412,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1903,Z7045,Z1903,Z1903⟩,Z2825⟩,⟨⟨Z459,Z4734,Z459,Z459⟩,⟨(R u7 Z1145 7),(R (R Z5748 u60 60) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),Z7198,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z581,Z4931,Z581,Z581⟩,⟨Z1385,Z6749,Z1385,Z1385⟩,⟨Z2255,Z7412,Z2255,Z2255⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z5271,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z6923,Z1746,Z1746⟩,⟨(R u116 Z2642 116),Z7769,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4274,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u116 Z1009 116),(R (R Z5486 u60 60) u124 124),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u54 Z1936 54),Z7068,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2860⟩,⟨⟨Z488,Z4776,Z488,Z488⟩,⟨(R u32 Z1193 32),Z5806,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2128 121),Z7261,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323⟩,⟨⟨Z620,(R (R (R Z5000 u60 60) u100 100) u124 124),Z620,Z620⟩,⟨Z1447,Z6785,Z1447,Z1447⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7464,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3589⟩⟩,⟨⟨⟨Z166,Z3880,Z166,Z166⟩,⟨Z906,(R (R Z5310 u60 60) u124 124),Z906,Z906⟩,⟨Z1789,Z6945,Z1789,Z1789⟩,⟨(R u116 Z2693 116),Z7823,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4484 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1070,(R (R Z5570 u60 60) u124 124),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z7111,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨Z523,Z4812,Z523,Z523⟩,⟨Z1235,(R (R Z5848 u60 60) u124 124),Z1235,Z1235⟩,⟨(R (R Z2188 u110 110) u122 122),Z7296,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3385⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5046,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6818,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7508,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41738 ok41738)
