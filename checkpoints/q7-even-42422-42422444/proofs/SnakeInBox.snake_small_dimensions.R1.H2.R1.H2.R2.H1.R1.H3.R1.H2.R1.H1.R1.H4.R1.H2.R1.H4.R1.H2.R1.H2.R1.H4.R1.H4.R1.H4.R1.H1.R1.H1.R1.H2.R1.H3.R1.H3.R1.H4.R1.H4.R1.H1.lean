import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s32236 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 131956428636256) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082885) (lf 936849886690279432) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 1071957877524906022) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 79174032212100) (lf 16644137080) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351139264657915916) (lf 8634031101774372962380) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14698602707) (lf 7231871351402665394188) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 8191291228506517274698) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 891787501265010696) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 7231916391796985692180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277079)) (node (node (lf 12416393367) (lf 6845694010) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115941660810297348) (lf 8191020976244990836744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 828759098794573850) (lf 6913040483) (lf 6913040483)) (lf 3211601))) (node (node (node (lf 1204359) (lf 100064618266635) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 139654083887216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 8781541966586139164680) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 999900283755282474) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 918813498284261508) (lf 981896878281670732) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452199) (lf 1144026463994691660) (lf 11745452199) (lf 11745452199)) (node (lf 117112082825364) (lf 999900281742016524) (lf 117112082825364) (lf 117112082825364)) (lf 2040055)) (node (node (lf 14161240211) (lf 9371954879332323426328) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 720660610626617370) (lf 16711622839) (lf 16711622839)) (node (lf 794717) (lf 7674737328758622568468) (lf 794717) (lf 794717)) (lf 3391779)) (node (node (lf 119857371897994) (lf 1144050653250650170) (lf 119857371897994) (lf 119857371897994)) (node (lf 47833655337027) (lf 828747002958528520) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789637) (lf 828755800662294560) (lf 15369789637) (lf 15369789637)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 83571944243224) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1144030862041055304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 7674512144379207122956) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194289) (lf 7453376415266868084784) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302667) (lf 1144031962157006934) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 9150639019429028773972) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 828747003763834900) (lf 16577650839) (lf 16577650839)) (lf 140204243271902)) (node (node (lf 47832447049751) (lf 12214648886) (lf 47832447049751) (lf 47832447049751)) (node (lf 96114251522628260181950494) (lf 936857581996605510) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 6494001593950499291158) (lf 123710025195727) (lf 123710025195727)) (lf 3424567)) (node (node (lf 6375612447) (lf 125358016593996) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 6272631650169745866760) (lf 40136939708425) (lf 40136939708425)) (node (lf 2031844) (lf 8191246169420499304480) (lf 2031844) (lf 2031844)) (lf 3506533))) (node (node (node (lf 188423) (lf 14227767307) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1053967664244621384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118928) (lf 7674539165976971395084) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023635) (lf 936859785516154954) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 100065759117336) (lf 3288473609) (lf 3288473609)) (node (lf 1351829) (lf 8855464099248444571744) (lf 1351829) (lf 1351829)) (node (lf 16711852185) (lf 6493992585651732906004) (lf 16711852185) (lf 16711852185)) (lf 3178761)) (node (node (lf 7896026205551422750854) (lf 9150639002936354357302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 7453115184498247565320) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 7674728322658879438870) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211591)) (node (node (lf 14966841503) (lf 125358687682646) (lf 14966841503) (lf 14966841503)) (node (lf 129206509461699) (lf 6494019600652427411464) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071985919098699946) (lf 1071957877390688292) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 128658162139236) (lf 3422871587) (lf 3422871587)) (node (lf 114362968260804) (lf 7305766411889671651336) (lf 114362968260804) (lf 114362968260804)) (node (lf 61030076833839) (lf 8191237165519779430438) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 106507) (lf 116557292929096) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 8412679180088710447180) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 8781397853597086302220) (lf 14698569875) (lf 14698569875)) (lf 17114800375)) (node (node (lf 5570207763) (lf 981868287690866712) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 720652914045222924) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 8781442893991406600212) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 101715631349897) (lf 1144026463994478650) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377182403) (lf 6051207670890045292552) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024035) (lf 936849887898239002) (lf 6913024035) (lf 6913024035)) (lf 3342673))) (node (node (node (lf 1335435) (lf 119855827861515) (lf 1335435) (lf 1335435)) (node (lf 827429) (lf 981896874993221704) (lf 827429) (lf 827429)) (node (lf 14027448523) (lf 5534689831825006821388) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317913600174) (lf 855785096081817648) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 253969) (lf 1053954472319729740) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 9150666036628746534988) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 7674728317161321299980) (lf 65426780905495) (lf 65426780905495)) (lf 1007707)) (node (node (lf 5704425477) (lf 9150638986443679940632) (lf 5704425477) (lf 5704425477)) (node (lf 34638576050203) (lf 936836691275677728) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 8191291198819703324692) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 2214813709) (lf 14630469704) (lf 2214813709) (lf 2214813709)) (node (lf 56630687899719) (lf 6051252706886319079432) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 7305703374689027883040) (lf 125909249589412) (lf 125909249589412)) (lf 3277151))) (node (node (node (lf 10000343173) (lf 100064618414134) (lf 10000343173) (lf 10000343173)) (node (lf 100067236438150) (lf 1053959967663112264) (lf 100067236438150) (lf 100067236438150)) (node (lf 53331750363153) (lf 6124994649384040972300) (lf 53331750363153) (lf 53331750363153)) (node (lf 958563) (lf 7674755358550294872112) (lf 958563) (lf 958563))) (node (node (lf 1433735) (lf 1117012563684425818) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 9150593984532266614870) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 7674539170375017906196) (lf 122609976533143) (lf 122609976533143)) (lf 1148553160883421374)) (node (node (lf 84023517546408279848181766) (lf 139650191573046) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 139650796011694) (lf 1071978764957499486) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202833862871) (lf 6494019608349008805910) (lf 140202833862871) (lf 140202833862871)) (lf 3473723)) (node (node (lf 4228112407) (lf 136353133035596) (lf 4228112407) (lf 4228112407)) (node (lf 1477220814650114056) (lf 7674584199774221926408) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 61030076604459) (lf 7674593222366639472676) (lf 61030076604459) (lf 61030076604459)) (lf 3424615))) (node (node (node (lf 1237127) (lf 14630469643) (lf 1237127) (lf 1237127)) (node (lf 128654337392778) (lf 131948912361544) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728595) (lf 7010483400919983849484) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7305793463174249873470) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 8412535036313332006936) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 1117021358502264934) (lf 34638307680279) (lf 34638307680279)) (node (lf 136353804877976) (lf 8191093040436098662420) (lf 136353804877976) (lf 136353804877976)) (lf 3326217)) (node (node (lf 18143619768329) (lf 14227767354) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 5534689829625983565832) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 6125039693076896153626) (lf 53332689952801) (lf 53332689952801)) (lf 3408201)) (node (node (lf 6509830161) (lf 136353804124246) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478226456714) (lf 8781415865796572561416) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 893035) (lf 828755801064947750) (lf 893035) (lf 893035)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 15704342630) (lf 11476967587) (lf 11476967587)) (node (lf 114362968211596) (lf 7305793433487435923464) (lf 114362968211596) (lf 114362968211596)) (node (lf 110621361578709332567638062) (lf 8781541983078813581350) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1155211) (lf 123154362794056) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 9150566957436944203852) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262509879364) (lf 7674611223571009454092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114783927)) (node (node (lf 10134659219) (lf 9150503878454858579992) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 792710508485935116) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489179290) (lf 936849887495585812) (lf 122060489179290) (lf 122060489179290)) (lf 3375389)) (node (node (lf 6789122479188201341064) (lf 1117012562409111610) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377182341) (lf 7231799291609604079624) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 828752502127362080) (lf 15772442819) (lf 15772442819)) (lf 3473749))) (node (node (node (lf 1597603) (lf 10200743947) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1080976068271767624) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 6124985642184786214924) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 936849889374634032) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 1026937272333533268) (lf 647199) (lf 647199)) (node (lf 401425) (lf 8265123246295321624660) (lf 401425) (lf 401425)) (node (lf 14967038163) (lf 6493929535256949604372) (lf 14967038163) (lf 14967038163)) (lf 1711434936395595868)) (node (node (lf 10268876933) (lf 1116992771199549494) (lf 10268876933) (lf 10268876933)) (node (lf 11585104749883086422042) (lf 936845487368699952) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701903) (lf 6493974572352735019030) (lf 69825498701903) (lf 69825498701903)) (lf 3260715)) (node (node (lf 6241394701) (lf 15704342600) (lf 6241394701) (lf 6241394701)) (node (lf 98531217821735768226848774) (lf 7010483398720960593928) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 999900283084193824) (lf 61029808136231) (lf 61029808136231)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 9060286522) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 119853613269064) (lf 3288653833) (lf 3288653833)) (node (lf 101553901350691461298454544) (lf 7231799293808627335180) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 891820490707484740) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1144037459715145824) (lf 1695919) (lf 1695919)) (node (lf 12416606373) (lf 9372062999808240975958) (lf 12416606373) (lf 12416606373)) (node (lf 15101255893) (lf 828750302298767380) (lf 15101255893) (lf 15101255893)) (lf 3260675)) (node (node (lf 100615985504407) (lf 8043735279319965663286) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019320927797406) (lf 5903588682303826657288) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612375) (lf 7305703369191469744150) (lf 140202699612375) (lf 140202699612375)) (lf 3277119)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (node (lf 99739700883462732043010058) (lf 828753600028393480) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 828759099465662500) (lf 131407411962059) (lf 131407411962059)) (lf 3441003))) (node (node (node (lf 1677795333) (lf 1106022) (lf 1677795333) (lf 1677795333)) (node (lf 7315267627) (lf 1117021358502264904) (lf 7315267627) (lf 7315267627)) (node (lf 5704933395) (lf 6125057699778824273932) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 8191246185913173721150) (lf 958549) (lf 958549))) (node (node (lf 14026940557) (lf 112160387203096) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 9372063010803357253738) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189211) (lf 7231871355800711905300) (lf 52233044189211) (lf 52233044189211)) (lf 3260687)) (node (node (lf 1261025489527668744) (lf 15301640250) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8338874188302428700867) (lf 6124985639985762959368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600452128) (lf 7305631313796454940698) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195211)) (node (node (lf 88521290481808) (lf 14630568026) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535388921869) (lf 7305703361494888349704) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 7305703377987562766374) (lf 7315693645) (lf 7315693645)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 131957099724906) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 8781532959386884407304) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 7305703380186586021930) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155085) (lf 136348770959432) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1026932872072429644) (lf 11879702699) (lf 11879702699)) (node (lf 14295916741) (lf 855785093665898508) (lf 14295916741) (lf 14295916741)) (lf 206716307161204)) (node (node (lf 10403111059) (lf 9371909843336049639448) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 999876090942701580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 7305793440084505690132) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 6107389979) (lf 136347495743546) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 8781325793804024987656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134604257418382426148) (lf 828753601639006240) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 963853892201398296) (lf 1409359877) (lf 1409359877)) (node (lf 6912598055) (lf 1026937269984591944) (lf 6912598055) (lf 6912598055)) (node (lf 16040714439) (lf 7010429357724455305228) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171696) (lf 8781505959779352690736) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1187975) (lf 117656804704342) (lf 1187975) (lf 1187975)) (node (lf 131953275027600) (lf 9150593983432754987092) (lf 131953275027600) (lf 131953275027600)) (node (lf 16577716439) (lf 7674521155976508391444) (lf 16577716439) (lf 16577716439)) (lf 14093884496544902529086)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 114361558278224) (lf 69823216705591) (lf 69823216705591)) (node (lf 105784551419033653416149022) (lf 6272631657866327261206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506477)) (node (node (lf 1302559) (lf 116561923440716) (lf 1302559) (lf 1302559)) (node (lf 117661100425350) (lf 7674566185375712411656) (lf 117661100425350) (lf 117661100425350)) (node (lf 13208400238163494748198) (lf 7305793446681575456800) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 1105992) (lf 13221798021) (lf 13221798021)) (node (lf 162730942447624) (lf 1144034160575987784) (lf 162730942447624) (lf 162730942447624)) (node (lf 132505178579089) (lf 828747003226963980) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 909835988728627270) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 136348770959462) (lf 2214731789) (lf 2214731789)) (node (lf 12013838485) (lf 1117012562409209946) (lf 12013838485) (lf 12013838485)) (node (lf 15101255833) (lf 7674566191972782178324) (lf 15101255833) (lf 15101255833)) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 9371909859828724056118) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033746499) (lf 6493884492663606050824) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579551) (lf 936849887629803542) (lf 140202699579551) (lf 140202699579551)) (lf 3178821)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (node (lf 120410416455883) (lf 7453232278088559411208) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139978) (lf 882806693040783396) (lf 130857656139978) (lf 130857656139978)) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 15704612970) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315267621) (lf 1144050653250650184) (lf 7315267621) (lf 7315267621)) (node (lf 14430150867) (lf 8191093036038052151308) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 8191264204709729747014) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 123155503644696) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091763) (lf 738665113934135304) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 8781397857995132813332) (lf 52232909840411) (lf 52232909840411)) (lf 3195157)) (node (node (lf 101715631349911) (lf 16643981370) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042054213) (lf 7231790284410349322248) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 828752501724708890) (lf 123710025113761) (lf 123710025113761)) (lf 3342667)) (node (node (lf 1008894837821472912) (lf 139652607492186) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928820162573) (lf 855785093397463048) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856929895) (lf 891813892429758502) (lf 62129856929895) (lf 62129856929895)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 136354475212896) (lf 3422855203) (lf 3422855203)) (node (lf 114912724082829) (lf 999900281473581064) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 7231979452087373643814) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83572078723204) (lf 17046683659) (lf 83572078723204) (lf 83572078723204)) (node (lf 1433647) (lf 8855392030659290234956) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 7305658327697637818380) (lf 14430134467) (lf 14430134467)) (lf 7986798679)) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 666609718516678668) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 7305703368091958116372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293463)) (node (node (lf 10805780629) (lf 136347495497786) (lf 10805780629) (lf 10805780629)) (node (lf 97926681115943860034904068) (lf 8781316786604770230280) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181475939) (lf 8191147086930162090010) (lf 7181475939) (lf 7181475939)) (lf 3244369))) (node (node (node (lf 1335431) (lf 112159246352395) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 7674755336560062316552) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 1071957877793341482) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112159850864778) (lf 1008918475777507404) (lf 112159850864778) (lf 112159850864778)) (node (lf 12819226795) (lf 8855491109851092566092) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 1071957875780075532) (lf 1761367) (lf 1761367)) (lf 2039993)) (node (node (lf 7748434236364146507923) (lf 1026904284770107416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 936833392740794394) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241820749) (lf 8191246162823429537812) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 119857170497674) (lf 13690830920) (lf 119857170497674) (lf 119857170497674)) (node (lf 56629748359235) (lf 7231817306008113594376) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789605) (lf 7305676353091263610912) (lf 15369789605) (lf 15369789605)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 1080947482513244184) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360931) (lf 981902372551442504) (lf 100617059360931) (lf 100617059360931)) (node (lf 62127843418185) (lf 8191020978444014092300) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 7674737344151785357360) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433739) (lf 1144031961552699403) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 9150666041026793046100) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 7010456383720266088468) (lf 122609976631495) (lf 122609976631495)) (lf 140204243271870)) (node (node (lf 84022336846697872777953286) (lf 128655075131446) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833775) (lf 936859781019861066) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 828753600967917590) (lf 140202833862875) (lf 140202833862875)) (lf 3522871)) (node (node (lf 2080595991) (lf 13691043916) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 6493992579054663139336) (lf 44535120453641) (lf 44535120453641)) (node (lf 2031856) (lf 8781541979780278698016) (lf 2031856) (lf 2031856)) (lf 3539301))) (node (node (node (lf 319495) (lf 14362402902) (lf 319495) (lf 319495)) (node (lf 95668988559498) (lf 1080989262411497544) (lf 95668988559498) (lf 95668988559498)) (node (lf 8855446076609906966672) (lf 6051252709085342334988) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 999913478834339920) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 7822239225953552613400) (lf 5435957257) (lf 5435957257)) (node (lf 101167016476820) (lf 9150666047623862812768) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711950489) (lf 828752501322055700) (lf 16711950489) (lf 16711950489)) (lf 3211529)) (node (node (lf 1253401) (lf 9372062982216054931510) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 7674476113383164837896) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918370892693662) (lf 8191237156723686408214) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227975)) (node (node (lf 1318945) (lf 14362132566) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 828755799051681800) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194667) (lf 7231979450987862016036) (lf 7584194667) (lf 7584194667)) (lf 3457393)))) (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 131956697071716) (lf 6644097059) (lf 6644097059)) (node (lf 936861435992506508) (lf 7453340364479616499720) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291535) (lf 7453376409769309945894) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 221195) (lf 117653516124167) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 9150548943038434689100) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 828755799320117260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130775)) (node (node (lf 1812127763) (lf 1008889885857742872) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 747674511809495052) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 882806691967041556) (lf 120410684874907) (lf 120410684874907)) (lf 3522841)) (node (node (lf 10805780617) (lf 1117009263874179130) (lf 10805780617) (lf 10805780617)) (node (lf 125908377247941) (lf 6124994647185017716744) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 999900282681540634) (lf 15772459235) (lf 15772459235)) (lf 3375445))) (node (node (node (lf 1597579) (lf 123154362793995) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 1026932871938015304) (lf 15369281699) (lf 15369281699)) (node (lf 14027448519) (lf 5682263784414951669772) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762365821102) (lf 882806693846089776) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 385041) (lf 1117004867103031372) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 9372062994310682837068) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 7453376395475658784780) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1007675)) (node (node (lf 10182981044251920580612) (lf 9150666008041444212760) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 101166210785318) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 8781587009179482718228) (lf 53332690034775) (lf 53332690034775)) (lf 3375401)) (node (node (lf 1812111373) (lf 15033172040) (lf 1812111373) (lf 1812111373)) (node (lf 56630687883331) (lf 6125039683181291503624) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365639) (lf 882806692772347936) (lf 61029808365639) (lf 61029808365639)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 963870384875814966) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 1144031961552699464) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553310987325458780586000) (lf 6272568601973985820684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 882809992917844030) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 1026943869403299936) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1117010363385954390) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 8191048004439824875540) (lf 135804653068439) (lf 135804653068439)) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 8265060179407863906358) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650796011678) (lf 5460866824533992112136) (lf 139650796011678) (lf 139650796011678)) (node (lf 123710025162911) (lf 828755799991205910) (lf 123710025162911) (lf 123710025162911)) (lf 3506491)) (node (node (lf 6375596055) (lf 139651667968076) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142137864) (lf 8191093033839028895752) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 109412288176133265261609034) (lf 828755800930730020) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457383))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (node (lf 1053937981793255562) (lf 136347495743560) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 7231844329804901122060) (lf 5839167571) (lf 5839167571)) (node (lf 135255098540210) (lf 7674728344649111994430) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9731940489) (lf 10201022488) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 1117024657037197414) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354475983000) (lf 6272640663966070390804) (lf 136354475983000) (lf 136354475983000)) (lf 3162383)) (node (node (lf 18143619751945) (lf 14362001466) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 5682263782215928414216) (lf 15235342531) (lf 15235342531)) (node (lf 53332555735073) (lf 828750302701420570) (lf 53332555735073) (lf 53332555735073)) (lf 3457353)) (node (node (lf 10625756950164884619280) (lf 139652339056726) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8634058124478159274122) (lf 828759097586614280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194661) (lf 7010528451209908797478) (lf 7584194661) (lf 7584194661)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 16107044966) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 7453367386077380771848) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 8781559997477323096102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269899) (lf 125353386082376) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 8634085144969901506636) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 828759097855049740) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577650871)) (node (node (lf 10403094675) (lf 8043744270026546003992) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 855760902866583564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 1071957876316946452) (lf 120410617757850) (lf 120410617757850)) (lf 3391773)) (node (node (lf 1269787) (lf 1144034160575987770) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839618) (lf 7305586267904576503816) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442787) (lf 7305649331493499338784) (lf 15772442787) (lf 15772442787)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 83571943997464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691307043) (lf 1117004865827602504) (lf 3691307043) (lf 3691307043)) (node (lf 14966972619) (lf 6272559594774731063308) (lf 14966972619) (lf 14966972619)) (node (lf 62129856946257) (lf 999900284157935664) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 647215) (lf 116557293076564) (lf 647215) (lf 647215)) (node (lf 925745) (lf 9150566961834990714964) (lf 925745) (lf 925745)) (node (lf 14430134471) (lf 828744804740546580) (lf 14430134471) (lf 14430134471)) (lf 2089087)) (node (node (lf 14295441557) (lf 12214403126) (lf 14295441557) (lf 14295441557)) (node (lf 1564735) (lf 936845487771353136) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 828750302432985110) (lf 69825498701855) (lf 69825498701855)) (lf 3309867)) (node (node (lf 1279072873855795220) (lf 16107044936) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 98531217821735768159698950) (lf 7231844327605877866504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427854647335) (lf 1071957877122252832) (lf 65427854647335) (lf 65427854647335)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 9328721978) (lf 13221601413) (lf 13221601413)) (node (lf 3288637449) (lf 1053962166686400584) (lf 3288637449) (lf 3288637449)) (node (lf 132505178595533) (lf 6051225687487578062860) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007715) (lf 936856486981271620) (lf 1007715) (lf 1007715))) (node (node (lf 7600842271574581133446) (lf 125353386098788) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606357) (lf 9150593986731289870426) (lf 12416606357) (lf 12416606357)) (node (lf 16711868629) (lf 7010483405318030360596) (lf 16711868629) (lf 16711868629)) (lf 3318163)) (node (node (lf 118209782161559) (lf 8265096208204882935862) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 6051162634893771505672) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 7674638250666331865110) (lf 140202699612367) (lf 140202699612367)) (lf 3309887)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (node (lf 99740291179273090748661770) (lf 7010510420318724866056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 7305703376888051138596) (lf 131407411962027) (lf 131407411962027)) (lf 3457387))) (node (node (node (lf 4899020805) (lf 835595) (lf 4899020805) (lf 4899020805)) (node (lf 2885984269) (lf 1144042956669141064) (lf 2885984269) (lf 2885984269)) (node (lf 6107619411) (lf 6493992581253686394892) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 8191246189211708604484) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 9372063014101892137072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398212635) (lf 7305658332095684329492) (lf 51133398212635) (lf 51133398212635)) (lf 3293455)) (node (node (lf 88520954929301) (lf 835642) (lf 88520954929301) (lf 88520954929301)) (node (lf 1613893) (lf 6493920521460625080328) (lf 1613893) (lf 1613893)) (node (lf 1585320401323032608) (lf 7674566195271317061658) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244363)) (node (node (lf 1008894837821472912) (lf 128657491050586) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 7453277314084833198088) (lf 42336231399437) (lf 42336231399437)) (node (lf 893029) (lf 7674638259462424887334) (lf 893029) (lf 893029)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 136355146301546) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 7453376393276635529224) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 891813892698193962) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5167521805) (lf 954875280248963148) (lf 5167521805) (lf 5167521805)) (node (lf 11879702695) (lf 8634103159368411021388) (lf 11879702695) (lf 11879702695)) (node (lf 14295916693) (lf 882806691430170636) (lf 14295916693) (lf 14295916693)) (lf 206716307161204)) (node (node (lf 12013723795) (lf 8265123213309972791320) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 936830094205911060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761947) (lf 7674728321559367811092) (lf 761947) (lf 761947)) (lf 3178785)) (node (node (lf 85232590957989897410068490) (lf 1117021358502264890) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172895966150788) (lf 5903651732698609958920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604253569890156580) (lf 7231871362397781671968) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 981868290710913048) (lf 2483101701) (lf 2483101701)) (node (lf 6912663591) (lf 116555078336584) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 7231790286609372577804) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792661942320) (lf 7305793455477668479024) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302673) (lf 1080981567373705302) (lf 1302673) (lf 1302673)) (node (lf 131953275027600) (lf 8855464092651374805076) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038103) (lf 8191029990041315360788) (lf 14967038103) (lf 14967038103)) (lf 14093884496544902398014)) (node (node (lf 30238650343447) (lf 119858981978166) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216705567) (lf 936853183950094398) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424664121374) (lf 6493992586751244533782) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522861)) (node (node (lf 2214846491) (lf 117661435084876) (lf 2214846491) (lf 2214846491)) (node (lf 117661570228358) (lf 8191075019440519381000) (lf 117661570228358) (lf 117661570228358)) (node (lf 13208400242012120989734) (lf 7674728328156437577760) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 589835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 162730942431240) (lf 1117015860944044104) (lf 162730942431240) (lf 162730942431240)) (node (lf 132506252353681) (lf 7010456379322219577356) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 936857586492899398) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1117021359777448042) (lf 3288473613) (lf 3288473613)) (node (lf 1515685) (lf 9150639022727563657306) (lf 1515685) (lf 1515685)) (node (lf 16711868569) (lf 8191075026037589147668) (lf 16711868569) (lf 16711868569)) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 8412697182392592056374) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 5570617411) (lf 828739306377019400) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161194702) (lf 999900282413105174) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195205)) (node (node (lf 14966579355) (lf 136353669906516) (lf 14966579355) (lf 14966579355)) (node (lf 120410282221763) (lf 7674593206973476683784) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139946) (lf 891813892295540772) (lf 130857656139946) (lf 130857656139946)) (lf 3342703))) (node (node (node (lf 84122371432581) (lf 16107044875) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351139265060618276) (lf 8043735291414593568844) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 14698586323) (lf 6272640659568023879692) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 8781560015069509140550) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 101164197519368) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 6494019607249497178132) (lf 50033349713947) (lf 50033349713947)) (lf 3162391)) (node (node (lf 10805780631) (lf 17046683706) (lf 10805780631) (lf 10805780631)) (node (lf 55531042086981) (lf 7305577260705321746440) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 828753601236353050) (lf 15101206689) (lf 15101206689)) (lf 3391821)) (node (node (lf 123156108083344) (lf 125359358771296) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939109294114947084) (lf 882806691161735176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574827) (lf 909828290939273254) (lf 69826572574827) (lf 69826572574827)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 139653010145376) (lf 6644080675) (lf 6644080675)) (node (lf 112713566560397) (lf 1071957875511640072) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 7305793449980110340134) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83572548509830) (lf 112159246352456) (lf 83572548509830) (lf 83572548509830)) (node (lf 3288719403) (lf 9150539935839179931724) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 7453232280287582666764) (lf 14430134419) (lf 14430134419)) (lf 7986798647)) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 666609718919331852) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 7453277320681902964756) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 10268876937) (lf 1026932871938015290) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289283) (lf 5682272789415183171592) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 882806692369694746) (lf 7181492323) (lf 7181492323)) (lf 3260753))) (node (node (node (lf 1597575) (lf 116557292929035) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 954875276826345544) (lf 303139) (lf 303139)) (node (lf 7449731143) (lf 8781559980984648679432) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788374734) (lf 7231979454286396899370) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 112159649513604) (lf 1026932874287022156) (lf 112159649513604) (lf 112159649513604)) (node (lf 16040452267) (lf 9150639015030982262860) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 7231979437793722482700) (lf 47834326425623) (lf 47834326425623)) (lf 1040507)) (node (node (lf 1220629) (lf 8855464059666025971736) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 101165808132128) (lf 16711622809) (lf 16711622809)) (node (lf 761941) (lf 8781541973183208931348) (lf 761941) (lf 761941)) (lf 3227943)) (node (node (lf 981871590588432522) (lf 14227767368) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 47834058006599) (lf 7305604282303086018568) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909316706469) (lf 828759099197227040) (lf 125909316706469) (lf 125909316706469)) (lf 3162463))) (node (node (node (lf 4630683653) (lf 1116976279532273688) (lf 4630683653) (lf 4630683653)) (node (lf 95668720124038) (lf 1008923970718318664) (lf 95668720124038) (lf 95668720124038)) (node (lf 62128917192781) (lf 8781316788803793485836) (lf 62128917192781) (lf 62128917192781)) (node (lf 16174948529) (lf 8191246178216592326704) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695883) (lf 1008926172627337306) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 9150566962934502342742) (lf 1499315) (lf 1499315)) (node (lf 122609976631447) (lf 7231817312605183361044) (lf 122609976631447) (lf 122609976631447)) (lf 140204243140798)) (node (node (lf 84023517438318590189256710) (lf 131953610063926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551833759) (lf 999913474338046032) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195679) (lf 7231871356900223533078) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 4228112411) (lf 128656551526476) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 828752500516749320) (lf 44535120437257) (lf 44535120437257)) (node (lf 16644964580) (lf 828753601907441700) (lf 16644964580) (lf 16644964580)) (lf 3359079))) (node (node (node (lf 581639) (lf 14362001419) (lf 581639) (lf 581639)) (node (lf 1053937981793255562) (lf 1117018059967332424) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898670224) (lf 6125039685380314759180) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859795) (lf 1071971072872398928) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 8043600154838469885976) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 9150639028225121796196) (lf 1499191) (lf 1499191)) (node (lf 136354475983060) (lf 7305649324896429572116) (lf 136354475983060) (lf 136354475983060)) (lf 3227913)) (node (node (lf 18143619768341) (lf 589882) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 8190984947447971807240) (lf 15235326147) (lf 15235326147)) (node (lf 9371950412022486253726) (lf 8191246163922941165590) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260743)) (node (node (lf 6509830175) (lf 128657222615126) (lf 6509830175) (lf 6509830175)) (node (lf 8043708269824413548682) (lf 7231889363602151653384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742821) (lf 7305793448880598712356) (lf 7315742821) (lf 7315742821)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 87650737709102135901454371) (lf 136354743648356) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114362968260748) (lf 7674701293364533772296) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438291503) (lf 7674737338654227218470) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 352267) (lf 117656804573256) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8412697194487219961932) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7305676342096147333132) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 3422740499) (lf 1116976278525247512) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 747674512212148236) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 891813891221798932) (lf 122060489244874) (lf 122060489244874)) (lf 3195163)) (node (node (lf 12416458905) (lf 1026940568519524410) (lf 12416458905) (lf 12416458905)) (node (lf 117111747289221) (lf 6493929528659879837704) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 6125057710773940551712) (lf 15369789635) (lf 15369789635)) (lf 3391829))) (node (node (node (lf 1335443) (lf 9060532235) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 112157031759944) (lf 15369281669) (lf 15369281669)) (node (lf 14966989007) (lf 5903624713299868942348) (lf 14966989007) (lf 14966989007)) (node (lf 1144046262788145326) (lf 891813893100847152) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 647185) (lf 963886877550231636) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 9150548947436481200212) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 8191246158425383026700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1007709)) (node (node (lf 10268876947) (lf 9372062965723380514840) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909034) (lf 101166210834470) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 828747003898052630) (lf 69825498701915) (lf 69825498701915)) (lf 3457321)) (node (node (lf 2214764557) (lf 15301640264) (lf 2214764557) (lf 2214764557)) (node (lf 98530627489893313900199942) (lf 6493974564656153624584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 56631493189671) (lf 891813892027105312) (lf 56631493189671) (lf 56631493189671)) (lf 3342687))) (node (node (node (lf 13221568645) (lf 1008906381149601846) (lf 13221568645) (lf 13221568645)) (node (lf 3288653861) (lf 1008926169741606984) (lf 3288653861) (lf 3288653861)) (node (lf 101553901283135817486237712) (lf 6493929530858903093260) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007735) (lf 891817192172601406) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 123154362843232) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 1144031961552830550) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 6051252713483388846100) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 100615582834835) (lf 8412634131997808754742) (lf 100615582834835) (lf 100615582834835)) (node (lf 139650795946142) (lf 5534653800828964536328) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202833862863) (lf 828759098526138390) (lf 140202833862863) (lf 140202833862863)) (lf 3522875)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 6272640657369000624136) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 7010528450110397169700) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359083))) (node (node (node (lf 1630343) (lf 15033171979) (lf 1630343) (lf 1630343)) (node (lf 3288686629) (lf 139646433280072) (lf 3288686629) (lf 3288686629)) (node (lf 6107603027) (lf 7305631306099873546252) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 8191237178713918963774) (lf 991349) (lf 991349))) (node (node (lf 10805715085) (lf 83569729290264) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1144050653250650214) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475966616) (lf 6494001592850987663380) (lf 136354475966616) (lf 136354475966616)) (lf 3211535)) (node (node (lf 1261021641035644936) (lf 14630469690) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161633475) (lf 5903624711100845686792) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348688) (lf 7010483408616565243930) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490121)) (node (node (lf 123705863954585) (lf 123159932829786) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679437) (lf 7010555456314998652936) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 8781415882289246978086) (lf 7584194637) (lf 7584194637)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 16643981414) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 7674728314962298044424) (lf 5436465227) (lf 5436465227)) (node (lf 110621361574202983892762670) (lf 828759099868315690) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1400971) (lf 9060532296) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 9150593979034708475980) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 7010555458514021908492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1144050661371592886)) (node (node (lf 12013707411) (lf 8265105198911463276568) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 855760903269236748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 7231979442191768993812) (lf 6510321755) (lf 6510321755)) (lf 3440925)) (node (node (lf 3959676955) (lf 1080989262411497530) (lf 3959676955) (lf 3959676955)) (node (lf 954875284410613892) (lf 7674521149379438624776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876069) (lf 7674584212968361459744) (lf 1876069) (lf 1876069)) (lf 3359063))) (node (node (node (lf 1089541) (lf 918817895927611416) (lf 1089541) (lf 1089541)) (node (lf 6912532515) (lf 981901273039798344) (lf 6912532515) (lf 6912532515)) (node (lf 16040714443) (lf 6493920523659648335884) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 1071957878195994672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 981902375571374166) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879694480) (lf 9371927890719907987540) (lf 11879694480) (lf 11879694480)) (node (lf 14430134423) (lf 7231799298206673846292) (lf 14430134423) (lf 14430134423)) (lf 69826438225983)) (node (node (lf 14295408773) (lf 112162400469046) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148527) (lf 107764488511556) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 7305631311597431685142) (lf 52232909938767) (lf 52232909938767)) (lf 3391789)) (node (node (lf 1279072873855795212) (lf 16643981384) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 963883583311200390) (lf 7305631303900850290696) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400242012121219142) (lf 7231979448788838760480) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 128652189450298) (lf 11074183301) (lf 11074183301)) (node (lf 162730942447652) (lf 1080983764853276744) (lf 162730942447652) (lf 162730942447652)) (node (lf 132506252353743) (lf 6125012663782550487052) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007699) (lf 999906881764573252) (lf 1007699) (lf 1007699))) (node (node (lf 1187857) (lf 1117018060974129252) (lf 1187857) (lf 1187857)) (node (lf 1466533) (lf 8855464095949909688410) (lf 1466533) (lf 1466533)) (node (lf 14430150809) (lf 7231844334202947633172) (lf 14430150809) (lf 14430150809)) (lf 3326211)) (node (node (lf 118209782145171) (lf 954863183406465078) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 6124949611188743929864) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 882806692101259286) (lf 140202699612319) (lf 140202699612319)) (lf 3350935)) (node (node (lf 14966595743) (lf 14227914836) (lf 14966595743) (lf 14966595743)) (node (lf 99740291233317385788735498) (lf 7231871349203642138632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 7674638258362913259556) (lf 131407411765419) (lf 131407411765419)) (lf 3260783))) (node (node (node (lf 1677860873) (lf 15704342535) (lf 1677860873) (lf 1677860873)) (node (lf 7315218469) (lf 1117024657037197384) (lf 7315218469) (lf 7315218469)) (node (lf 5839151171) (lf 828752500785184780) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 8191291225207982391364) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 666607519493423112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 7674593213570546450452) (lf 52232909905995) (lf 52232909905995)) (lf 3326223)) (node (node (lf 10268893333) (lf 15704342586) (lf 10268893333) (lf 10268893333)) (node (lf 46734412161093) (lf 828743704423596040) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321425) (lf 6125057707475405668378) (lf 15101321425) (lf 15101321425)) (lf 3260747)) (node (node (lf 123156108132504) (lf 131956025983066) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535388872717) (lf 7674638242969750470664) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 855785095410728998) (lf 893005) (lf 893005)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 139653681234026) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 7674737322161552801800) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735759) (lf 909828291207708714) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 630797) (lf 954875280517398604) (lf 630797) (lf 630797)) (node (lf 12819243183) (lf 9150611993433217990732) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 891813890684928012) (lf 117112149942421) (lf 117112149942421)) (lf 206716307161204)) (node (node (lf 14161207443) (lf 9150566928849641881624) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 936830094608564244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 8191237155624174780436) (lf 6510321749) (lf 6510321749)) (lf 3244321)) (node (node (lf 86871821664394) (lf 1144042956669141050) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026937276964839556) (lf 6051225685288554807304) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 107598678076771388835266596) (lf 7305658338692754096160) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 1008889888475185176) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 1080980466318344264) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (node (lf 1657386792527724592) (lf 7674728336952530599984) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1433745) (lf 1117010364392734806) (lf 1433745) (lf 1433745)) (node (lf 131953275027600) (lf 9150611997831264501844) (lf 131953275027600) (lf 131953275027600)) (node (lf 16577650887) (lf 6051225691885624573972) (lf 16577650887) (lf 16577650887)) (lf 140204310388959)) (node (node (lf 47830836387863) (lf 123157516910646) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732412989545260630046) (lf 999906877268279364) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105785658228184424395685918) (lf 828752501456273430) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359031)) (node (node (lf 2214846487) (lf 119860458373196) (lf 2214846487) (lf 2214846487)) (node (lf 963883583311200390) (lf 8781370829800298774536) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712081637) (lf 8191237162221244547104) (lf 16712081637) (lf 16712081637)) (lf 3424613))) (node (node (node (lf 1105927) (lf 1138760) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1144037459110920264) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670284) (lf 7231817308207136849932) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 111830139851395718072385586) (lf 999907981276201030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 1117024658043895920) (lf 5435957261) (lf 5435957261)) (node (lf 1515669) (lf 9371999951612480929882) (lf 1515669) (lf 1515669)) (node (lf 16711950549) (lf 6125057704176870785044) (lf 16711950549) (lf 16711950549)) (lf 3514795)) (node (node (lf 7896026202252887867526) (lf 8412724203990356328502) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6644359235) (lf 7231754255613330292744) (lf 6644359235) (lf 6644359235)) (node (lf 8265145767599913156766) (lf 1071957876451164182) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227973)) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (node (lf 129206375243971) (lf 8191102041038283653128) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857655943338) (lf 936849888569327652) (lf 130857655943338) (lf 130857655943338)) (lf 3375473))) (node (node (node (lf 684626317392527492) (lf 16107266160) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376584917004) (lf 8412670172889455689804) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 14295916739) (lf 6494001588452941152268) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 8191291226307494019142) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 10201382936) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 101164197568520) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 828755799856988180) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211543)) (node (node (lf 101715094462601) (lf 119852807815226) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926090784102505085681668) (lf 7453151213295266594824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709957996704) (lf 7305658335394219212826) (lf 123709957996704) (lf 123709957996704)) (lf 3457357)) (node (node (lf 1335331) (lf 15033221216) (lf 1335331) (lf 1335331)) (node (lf 100344827939107644646129676) (lf 891813890416492552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826572574823) (lf 936849888703545382) (lf 69826572574823) (lf 69826572574823)) (lf 3506553))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 15301656676) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 7231979435594699227144) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833871) (lf 7674728331454972461094) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1138699) (lf 112159514787912) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 9371900864724097204300) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 8191102043237306908684) (lf 14698569923) (lf 14698569923)) (lf 7986667575)) (node (node (lf 3422724115) (lf 918817891968155672) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 693631316683603980) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 7674638249566820237332) (lf 122610245066907) (lf 122610245066907)) (lf 3424537)) (node (node (lf 12416393365) (lf 1117004865827602490) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 5903633718300100444168) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024067) (lf 891813891624452122) (lf 6913024067) (lf 6913024067)) (lf 3293521))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 1204363) (lf 1204363)) (node (lf 303109) (lf 963882476215304264) (lf 303109) (lf 303109)) (node (lf 7449862223) (lf 8191291192222633558024) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788374702) (lf 7453376411968333201450) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 139275) (lf 1026932874555457612) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 9371999943915899535436) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7305793435686459179020) (lf 52232641372183) (lf 52232641372183)) (lf 1007723)) (node (node (lf 5704458261) (lf 1116976278525493272) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475160) (lf 909815093511405600) (lf 136351858475160) (lf 136351858475160)) (node (lf 761933) (lf 7674755343157132083220) (lf 761933) (lf 761933)) (lf 3260711)) (node (node (lf 2214813717) (lf 14362001480) (lf 2214813717) (lf 2214813717)) (node (lf 56630151028807) (lf 8191047997842755108872) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369543845) (lf 7231916398394055458848) (lf 15369543845) (lf 15369543845)) (lf 3244383))) (node (node (node (lf 9463472261) (lf 1143997877296545816) (lf 9463472261) (lf 9463472261)) (node (lf 100066766635142) (lf 1026938369496236104) (lf 100066766635142) (lf 100066766635142)) (node (lf 62128917192777) (lf 6051207673089068548108) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124760752) (lf 8781541988576371720240) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302663) (lf 119855827959898) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 9371927891819419615318) (lf 1466531) (lf 1466531)) (node (lf 135804653068487) (lf 7305604288900155785236) (lf 135804653068487) (lf 135804653068487)) (lf 140203706269886)) (node (node (lf 84023517546404981246148614) (lf 136351656640566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015575691422) (lf 1071971068376105040) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162959) (lf 7674593214670058078230) (lf 123710025162959) (lf 123710025162959)) (lf 3391803)) (node (node (lf 6375596059) (lf 131955086458956) (lf 6375596059) (lf 6375596059)) (node (lf 1477224663142154308) (lf 7305649318299359805448) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1925227) (lf 7305658340891777351716) (lf 1925227) (lf 1925227)) (lf 3408231))) (node (node (node (lf 1122439) (lf 14630469639) (lf 1122439) (lf 1122439)) (node (lf 128654538793098) (lf 128649974825032) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898653840) (lf 828750301761896460) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859763) (lf 1071978769453793374) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 8264961083723387158552) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680295) (lf 9150666049822886068324) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159665344664) (lf 7674584206371291693076) (lf 123159665344664) (lf 123159665344664)) (lf 3260681)) (node (node (lf 13745439023113) (lf 13690830906) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 8781280757807751200776) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 6051252716781923729434) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 6509830169) (lf 131955757547606) (lf 6509830169) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 7305676339897124077576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742797) (lf 7674737337554715590692) (lf 7315742797) (lf 7315742797)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 139653278580836) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 8191210127429340741640) (lf 112713499443340) (lf 112713499443340)) (node (lf 110620845065368920025317422) (lf 8191246172719034187814) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 614411) (lf 119856096297032) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 8634058123372137234508) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 7453250294686092181516) (lf 46734814781461) (lf 46734814781461)) (lf 17114783959)) (node (node (lf 5570224147) (lf 1143997876692123672) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322647) (lf 792710508083281932) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 909828289731313684) (lf 122060489244826) (lf 122060489244826)) (lf 3277083)) (node (node (lf 12416393353) (lf 1053962166686400570) (lf 12416393353) (lf 12416393353)) (node (lf 125907840311429) (lf 828744803935240200) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 6493992592248802672672) (lf 15369789603) (lf 15369789603)) (lf 3424597))) (node (node (node (lf 1597587) (lf 819738704125280280) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 1053954470104891464) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 6051198665889813790732) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712696787118) (lf 909828291610361904) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 385055) (lf 1008922874092453972) (lf 385055) (lf 385055)) (node (lf 401455) (lf 9371909876321398472788) (lf 401455) (lf 401455)) (node (lf 12618104422856248573974) (lf 6124994653782087483412) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 893021)) (node (node (lf 14295408787) (lf 954863182198292534) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909018) (lf 101166881873968) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 6125039690877872898070) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 6241394709) (lf 835656) (lf 6241394709) (lf 6241394709)) (node (lf 98531217785703672605851654) (lf 828750301493461000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 936849888300892192) (lf 65428391780423) (lf 65428391780423)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 475147) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 1026940568519524424) (lf 2617548809) (lf 2617548809)) (node (lf 101553901350691461298487312) (lf 828744804203675660) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974947) (lf 936853188446388286) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1117015861950873696) (lf 1695903) (lf 1695903)) (node (lf 1515699) (lf 9150639020528540401750) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 6125039689778361270292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907)) (node (node (lf 118207768879251) (lf 9150503894947532996662) (lf 118207768879251) (lf 118207768879251)) (node (lf 1144019320927797406) (lf 5682227753418909384712) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862815) (lf 7231916392896497319958) (lf 140202833862815) (lf 140202833862815)) (lf 3162431)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 6494001586253917896712) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 8781415881189735350308) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391851))) (node (node (node (lf 1122313) (lf 15301640203) (lf 1122313) (lf 1122313)) (node (lf 3288686605) (lf 1080992560946430024) (lf 3288686605) (lf 3288686605)) (node (lf 5704933443) (lf 7674566187574735667212) (lf 5704933443) (lf 5704933443)) (node (lf 958565) (lf 7674737351848366751806) (lf 958565) (lf 958565))) (node (node (lf 11879456909) (lf 10201137176) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 9150666053121420951658) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 828753600833699860) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 1261025489527685128) (lf 15033172026) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 15235375299) (lf 6051198663690790535176) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457348640) (lf 7231844337501482516506) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162443)) (node (node (lf 123705863905425) (lf 125358956118106) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921925) (lf 7231916385199915925512) (lf 44535388921925) (lf 44535388921925)) (node (lf 925805) (lf 828759099599880230) (lf 925805) (lf 925805)) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 17046683750) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 8191237149027105013768) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735787) (lf 7010555475006696325162) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1663115) (lf 128652189450312) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 9371954907919625748556) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509764628) (lf 7231916387398939181068) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2039929)) (node (node (lf 14161191059) (lf 9150548914451132366872) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 909804098797781004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 7674701299961603538964) (lf 6241869909) (lf 6241869909)) (lf 3473693)) (node (node (lf 3959644179) (lf 1117018059967332410) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878448541828) (lf 8191029983444245594120) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134604257418382426180) (lf 6494001599448057430048) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424599))) (node (node (node (lf 872488965) (lf 954846692946640920) (lf 872488965) (lf 872488965)) (node (lf 3691372583) (lf 1008922871206674504) (lf 3691372583) (lf 3691372583)) (node (lf 14966972615) (lf 828743704692031500) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662171728) (lf 7231979457584931782704) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187979) (lf 1008923973335646294) (lf 1187979) (lf 1187979)) (node (lf 16107577518) (lf 8634085149367948017748) (lf 16107577518) (lf 16107577518)) (node (lf 14967038151) (lf 7305586274501646270484) (lf 14967038151) (lf 14967038151)) (lf 14093884496544902529118)) (node (node (lf 954846693886673028) (lf 116560447045686) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148511) (lf 107764488560708) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451415) (lf 6125057705276382412822) (lf 69825364451415) (lf 69825364451415)) (lf 3457325)) (node (node (lf 1279072873453092876) (lf 17046683720) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 113263053914246) (lf 7453205256490795139080) (lf 113263053914246) (lf 113263053914246)) (node (lf 13208400242012121219110) (lf 7305766425083811184672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 136348770959418) (lf 13221666949) (lf 13221666949)) (node (lf 162730271342600) (lf 1117012562409111624) (lf 162730271342600) (lf 162730271342600)) (node (lf 132506252353741) (lf 6272586616372495335436) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 1071964475802632260) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 136348502524006) (lf 1140957193) (lf 1140957193)) (node (lf 1466517) (lf 9150612001129799385178) (lf 1466517) (lf 1466517)) (node (lf 16711950551) (lf 7305631310497920057364) (lf 16711950551) (lf 16711950551)) (lf 3350935)) (node (node (lf 118209782210711) (lf 9150548930943806783542) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033730115) (lf 6272523563778688778248) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579599) (lf 891813891356016662) (lf 140202699579599) (lf 140202699579599)) (lf 3547567)) (node (node (lf 10671579287) (lf 128657088397396) (lf 10671579287) (lf 10671579287)) (node (lf 113813212455107) (lf 7305658325498614562824) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 855785095276511268) (lf 129207851638955) (lf 129207851638955)) (lf 3285391))) (node (node (node (lf 4899151881) (lf 15704342539) (lf 4899151881) (lf 4899151881)) (node (lf 3288637453) (lf 1144046255204073544) (lf 3288637453) (lf 3288637453)) (node (lf 5839151123) (lf 7305649320498383061004) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 7674755370644922777670) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 119856968712216) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 666607519896076296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 8191102047635353419796) (lf 52232909905947) (lf 52232909905947)) (lf 3178773)) (node (node (lf 88520954929289) (lf 16107044922) (lf 88520954929289) (lf 88520954929289)) (node (lf 55530505183301) (lf 7010429355525432049672) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321377) (lf 6493992588950267789338) (lf 15101321377) (lf 15101321377)) (lf 3293515)) (node (node (lf 123156108132496) (lf 136354072559706) (lf 123156108132496) (lf 123156108132496)) (node (lf 51132727140365) (lf 8191147077034557440008) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 882806693175001126) (lf 1957999) (lf 1957999)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 83571943604235) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 136355548954736) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 8191246156226359771144) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735727) (lf 936849888971980842) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79174300680324) (lf 963882479503720524) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040468655) (lf 9371972922318135263308) (lf 16040468655) (lf 16040468655)) (node (lf 14295802005) (lf 936849886958714892) (lf 14295802005) (lf 14295802005)) (lf 25233924212)) (node (node (lf 12013756563) (lf 9371927857734559154200) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 936831193717538838) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 7453376399873705295892) (lf 6510321741) (lf 6510321741)) (lf 3277089)) (node (node (lf 981871590588432522) (lf 1117024657037197370) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1630279) (lf 6125012661583527231496) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382180388) (lf 7674593220167616217120) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 1026904286984699928) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 1117009263874179144) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412361) (lf 7453151215494289850380) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194321) (lf 8191237171017337569328) (lf 16175194321) (lf 16175194321))) (node (node (lf 1695889) (lf 1117010364661170262) (lf 1695889) (lf 1695889)) (node (lf 16107577488) (lf 1117009263874326612) (lf 16107577488) (lf 16107577488)) (node (lf 14430036119) (lf 6125012668180596998164) (lf 14430036119) (lf 14430036119)) (lf 140203773386943)) (node (node (lf 47832447000599) (lf 125356540198966) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732696719070564040734) (lf 999906877670932548) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195735) (lf 7674584207470803320854) (lf 123710025195735) (lf 123710025195735)) (lf 3408183)) (node (node (lf 4228128799) (lf 123158993305676) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 6125057697579801018376) (lf 44535120453701) (lf 44535120453701)) (node (lf 1966308) (lf 7453376406470775062560) (lf 1966308) (lf 1966308)) (lf 3457381))) (node (node (node (lf 73735) (lf 13690830859) (lf 73735) (lf 73735)) (node (lf 7181131819) (lf 125351171489864) (lf 7181131819) (lf 7181131819)) (node (lf 1008921229322190992) (lf 7305604284502109274124) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 1071965575314260038) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1144050654123114616) (lf 2214731785) (lf 2214731785)) (node (lf 12416491669) (lf 9150666044325327929434) (lf 12416491669) (lf 12416491669)) (node (lf 15101239449) (lf 6272631656766815633428) (lf 15101239449) (lf 15101239449)) (lf 3547567)) (node (node (lf 7896026205551489900678) (lf 1116992771199909942) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13356277955) (lf 7305541231908302716936) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194654) (lf 7305793441184017317910) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162439)) (node (node (lf 14966579351) (lf 119861129461846) (lf 14966579351) (lf 14966579351)) (node (lf 129207314784459) (lf 8781397851398063046664) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207784521898) (lf 999900283352629284) (lf 129207784521898) (lf 129207784521898)) (lf 3408241))) (node (node (node (lf 684626317392527492) (lf 16643981323) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351139265060618252) (lf 954875278034370636) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 14295916691) (lf 828753600296828940) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 8781650087062056714310) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252833928) (lf 128653061865496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091751) (lf 891787500862357512) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 828759098391920660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227927)) (node (node (lf 10268893321) (lf 125351037042746) (lf 10268893321) (lf 10268893321)) (node (lf 97926681079912863791333380) (lf 7674512142180183867400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 828755800259641370) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 2617548835) (lf 128657893703776) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114897932) (lf 909828288926007304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856897071) (lf 999900283486847014) (lf 62129856897071) (lf 62129856897071)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p32236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac023807c9eaf1aa47ab46bb8d4a1aea775c0951dd53b8604a8ee09d4301b47504ebb81f63aea1f2c09707c9029604880a487cf025c1f3424b80d6092a123c06b048d09160358244849301ac1244263812a098a132c09504c9099e04a82669d33025474c4269812a09a20acc06902b1057e034815e82c301a40b0408580ce0212050c0910141028e04880a282bb01a40ae415b80d2056a0cfc093033d0676049819c8347024c0d143b980da0ee21ddc06d07750ed61b383b48103012c0404fb181ee3c9a03fc04d00fd3d1e1558f469f5f01a40e8817902b13eb635183269f5716440194ec783a207c204fc091013d1bae2bc8ec6816b02d42b486eb10023ea638d81ea9f4f01447d2c09101da027a7d1c57b08c93e860ea857703e53e7e2bd81f4877b01b41de4f9d83aa15927cdc57703e93e662b085630902144a7cbc6170d8d1d4e3d587528ef31d543bc4edd80963b727cac10302ca050a7c9c02f07353e4604981db1f193a760e880d29d3705340914a21841e08ba397c72f04c125de04a8e9a89f725dc5108339128913ce27d84f31d3902d6074841901691bc637880b49f1f03f421580d29f1b03f47c5c42d01a53e261e18f878c6a11327c2c08d1e7d3e0e3af86e09f03017c0478f311ee53da61ac8f689eff1d843b8c8030ee13c7e04a829901a50fa604b83e88ec702d478f81448ddf02d437586ef10021fc4370876300f200141d643eb812e0faa7bec06b0536034a7bdc3c508953de60e2808b02160bb479f4f77817e0af27b9c41500be0d647b94f7580be3dce1e183ae9ee31dfc22646f58dea02d27b7c2df062d3db624f817509d93dae02f816902893da62e483d49d5b15a47564f678dca1e0a7b2c6eb01691fa640487e90cb93d8e18f83169ec315a42284f5f8c620af23a8c7d70ea13d7632282b89e2f005405a8f170d991cce3d5873284d702541354f5b80d2077c25d815a8ebb1fc43ae4eb18c823ac23b3c7550ecd3d6632082bc8ddb1bb405a4ead816a114475686ea9eaf1454239852b09fd09567a882550e5a1fea7a8c66d1ea11d1e40487469eab03bc15a4f37812203bc79b46d78dae1e2234dc69b1ea71ac43fa8809100d1cb63f2872c8dbb1b743c94f518cea1a6a7a7c8170f3b20243ce47f78ff21fda379c6f301693d363cc87b710391e36404878c8d7719fc29786ba9e970b0c19c832e9e9303b478d4813902a204c7804f47885e034a799c0eb1e653c4605d80c11e213d1607981f08e5f02d478b872e9e87012c0414f41840e16c412047258fe21c92372c7f10dc93cfe03080b51e3e052a3a2c8150e893cf607d857b03f13a7632e86b11d3a1f9a79dc6bb1e731ac474e88129e6f014404f4f3590061cba799c091008e027a798c7670daf02d436b86f49e5f1bbc05a4f2d8fe21d8a795c359094e0eca794c10b1e393c9e0258eb29e4b025c791c42901a53c8678f80b49e3b3c7405a46ff8fe21bfa78fc6ff0fe21bba78ec6f11daa050a78dc0911e211bee40086fa8e1f1f5c3874f198386050a03ec06700f91c36401870c84d70844135475f90021d7a78bc8030dd9068604981a08e4f02ec15a47018e021f5c3934f138df6200437046f990061be2767c0951e251ca604b8ece8da71b4c39447cf90121f3a78ac729016a1b4c3794f138546099a0d2c09302320692788c04f013d1f8e03582a7041e091236dc6db0fc53c3e33a86b91d173a2c34c4f0d809a3a92746c09303490d2e33a8e8c86930d2c06683488e87033c1a646df8dbe1d0a785c219043619aa36ec6dd0ff93c2629081e70add3c1e0a983189e0b19dc34c4f03833206ca780c6751ded3bfe34183a909553bf610a80329df71a0435d473d902a1cf277cc78d10121ec277bc6a50d753bd609f82f49de71c543c7c7f90f1d1e8e34486c28e131b74384474b8f461edc3a5479b902a1e6a778c0f905691b6636c874105e93bbe27f87eb8cba1e7c3fc87ea9ddb12ac3c58795902a1e52775c2a304c53ba61ef84088fbb1a9435b8637102620543ee4ee78d32119e2b687f70ff21eca22ec45d017e119a772c67108d61242771c01b005e0e52770c21104c53b7e26484c302453b7603380f500f9020e03380829d570d9c7554edb812e10c41b383ea8e9f20043a74ed9817e033c0f943b780da0eda76bc7651dab1f5c3804ed3818a032c0194ed18d621ef43fc880a842b084c10a866a876b01b421883b49d9f10cc1f54ecd8d4606342764ecb8876034a764c11709153b1e2168ec583aa1572761c2d90cd53b0607981d102ee07ca03fc0f300ce062c03f4ebf830613b23d2c8010f493af60b98111026d07ee05c80c703ed07d60fd80bb03e93aee2bc8eb9885a119275bc2bd1d6b03340fb408180ce03d40404eb380ce0202758c0f905793abe225875f1d5b20043bf4eab812e10c41f24ea3812e0d847514ea98856157e036835f076d156e2af80cf0ab53a9e21584649d4b019c07b80809d47100421483e49d4310ac1da4e9f845a08ac0194e9d902a201274dc2a504cd3a6610b82629d2f19b434d85991d2b1fd43ddc8090f753a4e13d87378d621cdc3f2880c9d231aa428c83cf0a053a3e28a84fe9d1b1a6c35c8e8b8fe63a2640a88128d3b19b433c869c833f04840cf469f8cda1a7a743c66d0cf61a72742c47d08fe00ca34cc66d0d313a0e22184471529) (ReplayFast.packedGroup 6 0x3dac05e81f8a1bb0a9c1a350db8f6a201a86cc0e3082a1d8a86bc5c90c21435604a82a301a5434e081810b1855434614e8346a19f074c1a350cd8d9a1b8a3b1c0610ec5432e02c80329ed70d1c1a482ab1ed543262a48348a18f091400e8eb2a18b075c08c8160a18712dc860c437077542fe2189068a17b32ec25b8cb6a17706f4790cf21029142e60ec82a3068d42de2688394857f03bc05042b7857e02f415b50b59d121ada859c5810b3142c62358492a15f1ed440e50ad8902143a855c2a51dc141a61b383b6873b0224046906887270e4c00f839ca1531fb436d863ca14f03c405050a580a61014851c361072942863c98806a13f11ec25050958cea162c1ef850d212a176284ec47b21370e2c25050998d26133a84bc693062d42562fb85290d6d424e3f687d30b9d424616282e2a11f0e2c2d4508d82260672845c69302a60c5a844c5290a1d421e2c585d8a10b0f7c28650838f6215b2280c52d0a0142063cf907f8f1e124a83ec7f50d3141ee2c7858d006541e623d850ca0ef1984286427f8bde022404682b304fd41d60ec819ca0c7145c83150738c3e034a837d06f0a2141c61b98408a0df1984362906d83b240e2835c7d30fd9419e047808920cd41a61148280a0cf11141fd5065886a18a2831c46d0a051b2634786c8a0c3023c210876ea0bf024407680d2a0bb0d7c1de47218b6e1f2c390505b80a602821a0c329068141661f483eb06c210427dfc0fb1f7d3e2e0ea80fb1f15415e03084a710123b5c0a5433d85121bcc3a9833ca0ab00f41e083af20a73e0c03c5051853a4072023c0470141413e049854d0a86034c826c0211d19412e0eb81190339141e283819ea093047c0ce504781ea41160268eb2a08707241768142a083169c1cb503f890214fc286503d8976058281dc1cf033940e60ce81a1024214327efc0f91fbd40de07a80849f5703f415e4e818b263eaa73bce810832108c73b4e819d02105c73c503383a640ca81ac163206703e40f85031819a07c2817c643057940b634886c0a05703e40f880cd056940a61b583690cd5409e046828f0e5e1bd4009876707591cbe046828f06521cba812cf7b0729408e21583b6a0431874360501f88da13f2393c0cd0e4d407607e8f5ca03710643b7501986be12fc750501781de3c6a80ac06903ba034a809c68f0a921b127efc1d11fbd404631086c0a01f005c04f4fcf83ba0a747e7500d8c2e1772805c0491d65402614f8f589d3b01a474e5007853a3bc2802c2b52007034422f50018c8a11927ffc1e1068d3ff614e81e11f193b2e0f08eca9ff70d541d64ff98c32034a7fbc29d05693d1e0ee80691e8d3fd67bd83989fa710ec7e94ff3861e0c2c3354ecb85563b2a7f8c58b0bbd3fbe21b83bc9fa71afc7e94fed8b4619aa7f5c6310b7d3fa602480829fcf012c0c780829fcb0b443354fe3828a3b543684fe18856117a7efc17903e13f760288f409fb70d7c7ecc4b707793f5e10a822e9fab129c0a54f718ede3dc27e9c2ab0c593f463d586109f9f0c041a34fc39f860d1a7e6c6bf06913f2e21c855e9f93012c03e4fc78d7e0d327e2c349068e1a3c7e1c2ab0d813f061aa83ae9f7f15e40fb4fbd8d1e1b027ddc11102b13ee62f587b69f6f1dfc2254f958b4e0e627c7c7990cb93e26078840701413e062d3835f07313dee1b283630cd53de60e3876e9eeb1a3c7b5c5490d813da6024807c9ecb201c3da856c9ec303ec22f4f0f9e1e056a7a5c1691e313d06078809e9e771a8c2e14f2b897e0eea787c69306290c4e1898663063502d607480b49df71a9479d4eb781d23e22747c41d1f0120560718f7a902310647b0480f811e3da2406c2931ef1202e0328f409013107c795434b8d4a0d2a402c0f91d6d200e0de8f94900301b47c747f9837a3daa3f8c4171ee91f963558f4a8fb71a9478747d98d4a3bea03cc05f00f1173e35385ce8b9b1a9c2e645cb8d4e172a280c6a90a0113f635484fc8b3719bc2cd459d8cde16720cdc08b03350ebe03283ae87a7023c1e943ad80ca0eb21d9c06507650ec603283b08483018c120414b80c2052a0a2c0610289051e0308146829301840a4414380c2050a1e8c08f07a112563388494892f19c424b44938ce2124a130c08d04c10f5604783d48d6f1a9435b432d8d560cb2281c6a90a0513fe35484fe8faf1aa474743318d560cc2197c6ab065d124633884908d731a9435c459f8cde167a2cbc66f0b2d166633785988f931fe43e447978ff21e5a3a0c7f90e811c1e3fc87068f7b1fe43de47b790122012106c80904191dee404877a8e6b202439a471390121c4a367c7f10d9d1dbe4008f648d972004365475790021dba3a6c7570e991cee3ab873a8e331d5c38c470b8eae1c2a3dac7b70f691e663db87988f271edc3c9476d8f6e1db23e9c7e50fa51f2e3f287ca8efb1f943be476b8fca1daa3dfc7e50f7d1b5640a86d48f9b20543e647c5902a1f123aac7550fb51eb63aa87ac8f131d543c447ab8f561f623d4c7d70f511c7e3eb871e8d9b200c366475b90061d6a358c8110d61201e40786b0900b201c35847ef900a1ac23f6c80d0d611f9e40586b08cbb1fbc32e47218fda197236ac7e70cb90836390820c802b1b5400a46d18da20052367c6cf00291b3636680148d971b2c00a4fb586520714147833c9e33042c0308f189f67)) (q (ReplayFast.packedGroup 6 0x224047882316b610145ff51a38ec6209c26a881ea3430a541438c050c822faa8c9c0c70172019c18d86a310b2464c26984e103f246841e183bf17f6127c7339194a3431384351806d00d637e48cc8df30b7a463c4485193819202e4036806b00ce009400b919317fa37e485a83990b7a0af44465193819202e40358067004a005c1e183bf17a22fec1cc85bd0b4e0af48c9519fa16a2ff2866d0cd00f1467601e807906fe1d6c37151458be645125bcc06d16f20f0c1e28d1896f301b40338b7b077e2de2733c06900ce399a8cbc37917f542d61e183c51ca141562f590da9be720f422388429b930d5482a4dc780da01ac0338bd71127371c1298df0909301ac0338bdb1b92094c6f9431b8196031c034806710920c6c0b188930ac6134c41786a31a66399e4698e6716ea01a4033902f82ca2e3a733c06911a6019c5d74d338042005c09b48d391a605a40b58cb291a733440b38d32912b0904380814a91271a8c18d816300d220bc4498d5b02d236c2449c067180521c60b3816919b520ce0348067172e2eec0b28b80905f031c05c81f8863721c435086a3109201ac0348025002e224c26d84d3107a211c41988370cfa14742b687af1d123bdc35b83330bfa0c6c421882f0b7a20fc1cc823b06f237da449c6a31092032c063806b0ac637fc4248871018e032c2b186a300da398c89e8e5d0b62399a438c8410d46212406580c709c2136c2b180cb0172009400b8e6308ca16f444a88b311a60e641bc8e5490c742d43d7485182d205ac65c48498d462122425c0c9017240ba424c8491096134c42885bd112644f4322918f232e031c05c81f9233246744388862a33b019c44a918b0b62420c6024871a3320ea4438519b80ee2eba8ccc06d00d2019c6ab8bfd02d236b28cbc841106620e48c583a91121224e06380b900da396c0fc8893232b210441983a91071464e5e29191849a2faa8c5c06b00ce2f448c88deea10709441278dd090931a2406480c7004a005c84188510b7a0e64424913d068e1e8a424c06d00d6019c72d8dfd1802394c1e0884904762252428c0cb017211940338c0100d621446fe508380d601a41628318912701a40338d59180205a46d7484b8d12138426d83252316032c05c9193109611940338c0110a3032405c8251057a38c2425d1930d12005c01185bd045e009400b839900ce224442588951166234c1bc8bfb049e3762425c025002e0e6411d884b10a12246036806717fa093c6ed484b8b6201b4035806900ce397c1d486bf0636212a446c06d00ce22265fe82511c5921460358069111a2224448889511261a0c338846b0a3a08ec2c088490632214416086ab0fd2420a8c9c0cb017201ac0338dfd17a2119432285bd1bde463c8c8c2531b89463e00b8023045d46363418f8f1dfd462e3608e63227b032c05c913ca3131b9c3b283c3075a001403c518780ce3acc042801903da034a8c2c04d0105460e3ae8772a3033b4c1db517f88720eda8bec0bf017a45ee35f862ea2f310148bbc36107c945d634886c2a2e70a2c06d8f2ea2e30f4c30787ab0eed45be27c819aa2db070c085814aa2d7120c8b4c36f0cd505ce0b9815aa2cf0a341205165886a17441b783e68f431f4c3d0516383260cba8b0c06b048a00a4069515f8fea1eec2cb4eef8a361aa416181991ddd457623c915b8d2619aa8acc5830b2d455e240850d217e133a8aac657091e1672855c58b1fe242ac2ec515387be103a3bec5f5013a1fb43be83fe9f27006c7c9515180a6029272fce57180a0f0472f514f97a237dc1e08df8a29b37a46fd85c91c01452e33685210d35452629281272161451e13b8c8aa28b08a42cf5143866631a28a0c4430c6d44fe06280b7227b18fc232513b888a3d9286dd0db0add44e662c82731af1197632e91378f261242453c5f5114d33066688cc1035230da450c5270a36228289ac6130f561bca899cccd035230ba898c0970122115c206512f8cda1a6a896c0970126150c28848a7812e02542f485f3114d44ae1e784fca24311b42495119812e024c88c4ef58d0e3bd288cc47b0a2541ae3f686db0c6d1d263e987489e731fb43df85969adb41ac2e648a99e721ae2453c8a91fe2229a669c097012a4032634c6ab2231316e6348c5a85eb19ec17a4c69a242334c0d58c688db31b6440c4c5b98b635b217ac2f50d321b7e36f87fe98c306b40d38c60a2531b6c3f6507fa0fe1f9a893d0a10921449630b8646a24719b434c87f50f761edc3298598998706040ac4c5b998606b462d5121834e06a461c511f8d1e1b1274cc2a11d31447614d9114a237193c32b84aaa23317a412f87ef0e8a0cb288bc21d043e19aa88ac20f0489444e2b180bb08c544462bb8562a21f018c0ff86caa21b10841ac85b10765442e2d883b0a213042c3b15107a15a0faa882c08f083e1dba881c0db01ca2d42880c5c704c943fe07c90fd83a6034a87dc645056d43e607c90f783aa034a87ac439077543ce14c8ee0a1e336b47168e4d21df074c86850ed8bd642ca409c8130fe53a5674a8698914b01647fa4885a1da22141bc88a4a1db0dec1ba8892a1d70fc41f78c3a9ed73dac19350e98c72439e36d87fa9ed71a2c7b55053a0a60eb27a7cf4f09fd439621c86c0a1c703ec0768c4099f30a1c1458cf8a1c30dac1db50df89f20f427b5c1d3068e) (ReplayFast.packedGroup 6 0x1914681806b04a233ca684c23d078232b4673cd1b1a12343c8c78ce69a1f01ac1278cf49a1301ac67a85a71a01341662f8d01849e339a656c0cb0172117c232913d195a01ac6788cfd8c8a33ae1288d00995b0fb432286310802101c6568cea905f06344174ceb80d633b4618806b0192008c131826f19d532b665682511a1132b665682511a0932b62d88295084a0324011835922e2171c2e4826504a233ea446c23d0196032405c806d00d6008c4468d111a1a33bc232845f078218c41f68d0b080244f46878d13083a0d6414a85b122e2171c2e4826519f922364468183105d22368c98069111a058c8cc83c109da127c609cd5502d236aa446c23d2326223460988450d3e1ff43da85210ad922368c984e5093e032c05c806d047a37cc232806b0c8a22341e08cac9be7396c6bec3c11ca5304e11e806b09aa304c1e08d7d1bfa394c6f2cc5f049e37726bec3c1019602e403584650c8a306462f8cad9bee31b61288e2a98bf009400b8f949833420c8c54c13819602e40368e5b181f1194446c06d00d637e4322888c974b031c846423d847a01b4082806717fa2e9485a4bf79c3609bc7164ba580ce01b45fe806b1bf2093c6ed843f8b4e463a11ec105047a0b7421f8b7900d601b467980170046093c6728b858b4e08ba57fc0b9201d10fe082823d15fe0634036843f1b8206b4656806b00da383c06482511eaa391221fc43f020a2bfc0c6843d0196031c2ae8b85018e02e40368021002e02845d1c19d16012e1605c8017013e01b4206850916032c046b881ab18d92c060d681a718bd2bfe21f8835a32613aa21fc23d078a04148c9806d00d210fc0b18835105e2e146af884382d236e241ac43f02c608f408280c7017201a442181f31069210e0b58169217920d603680691a6a059c66b443f847a0f14082806d00d6009400b8023087e20d426a884307323814127822f1bc9210e42183c500da01ac7398e05097212c41278de50b463f92421c06d00d606344218d9d19e601b403580c70042069c0ce8d7c9087169c06480b900da093c12882b51ba520d61e281050882464c42288350d3e1fd43fd87bb0f96210c41f84ed08f2426a421c8410cee16042dc8611849e166a2b5c3df0bb110fe11e83c5020a10fc22484472326061c42288430d3e1fd43f987fd0f1a3a243da856b0a4215ba2b5c81f024a128c21e80c9017201b4035806900ba15ac24b8837093e39cc6af8e0508ea39a478088470d7e0ad4323447585da0a4c85d423d888e1104082806700da307c5d28aff00d62f5c5808069172610fc22491930196031c02e80251746058c0c3818d16f62ed408181bd17ee128c272855d0ac613bc23d86b30942303c78e8f2f0dda1bd417582ed0ee21d5460486bf1842184430985c70b0a08f48c684750d9e0f4401f8c1b16be10141f34c0f80d601b40338bd7052a0a4c61086bf18112fde033806d00d22e4c0de810300d62f5c06480c70ec60a541498c211f8e30225d2c06700da023c0458c1b174a2f2e284882c974701b40828067018e02e45d181f317692e8e033810500da01a45c981bd232613ac25184ed00d62f5c21f844917460b745bd810302ca468c14a8287184219045f84ba383ce37ca082d193020a170a5ccc4a108f615725cbc69f0ffa1ed47844b85830e209624f84ec8fd706340fc4105877e0f0c21f84410892111c8c980cb018e019c010810517f6305c3f58b850aba158425188250d66019c0348b9100d62f5402e808b0386203460386bf18320a542d89134970b11ec463c2dd09411fae03383bf00d20f0c5c884ed09ca3b340b1818709462ecc5bc81bd0206051437e87710fd613bc0d38ba30a12304c414c35907a11fae0338069172206f40358bd50196031c01085610fd620967468ba28fd7022c4069109180e0a5435f8c18820b0f0c21f84410892464c035806900ce2fdc27684e502c6128c5cb810517a2300c5c78823234215444168ba10473070c884410597ee464c2728449088210fc1e18b970d1e128c2768163004a005c1cc85a70b4201ac03480671d9a061c5e584b10aa219ac160882d047204145b88b6916d61fac0de880d22122ddc14a86bf170508e6035806900ce2eac5c38b9b0fd6070c406910917620a5435f8bbc820b0b0401280170732169c1e1843f089201ac03480670ad608e45c58b890fd6010c0ff8829170a04144128295050e2e643208b8c905b031c8264829818e01a4033802103763a345c2482580ba1bb437a86cd0ece0e8c4124239820606f40a287050ece209411c80c700d6019c01081a71d1a2e7a11cc10305821fac11c8762904b22cc46b83b30d3e0d643f9879b203e231a3f5c08f011620b4412882920c616b42d986710d5211b43f54bcb8d8219045e54b97a326139425184ed02c601b4035806900ce3c846018bdd172e3b345dd91af181e46ac349831d0cd2133a8d7c0c9018e0d32790d19309ca009400b83990b42032406384b1097219ac1a684e5094613b40b182cf00d601a4033805d17a22e3c4118bf9234207241768f20a35b0324063834ea35701741768293104242ea5fbc3c323552f2e035806717ba2f2c1268bf6a357031c05c81f7093e031c05c80670042005c04f819d234d46a61768f1ca34f46945b68b4b03522daa8d2d1a516a206ac5cd51a5835a069c5a7482380ce))) (q (q (ReplayFast.packedGroup 6 0x2f140738069171e06f420b80c9017201743b7877f089e18c412682bd17d532ee03382dd16d62fea458c10d1086019c790489b98460fcc5b14885910a226c1bb88b09943145c8904b7789a234ca59fc5d504c921ae421806700da21ac5fe48438c220434036806b10860dcc1e283c1167e37cc706824f05be379a59fc06d0aea0b7472e48438c220434036806b108615d45bb818709be2cfc1a88c6d9bca37f21a8c06d00d60f0c1a84b778c220434421857500da21ac5b58b3fa16a394a59ecdaf078636b258ecdb9078636ea421c843163a0f0c59e8b3f16d7127c6994b3f830e060c6d84b3d9cea15ec6de4b1d80da39cc72e8af7893e2dda421c06d0042005c4218e7315ee3972421c0df108601ac034805d07862c745b584d109be137424f8839103e21146b18b3d167e395470483a9074a19e425286990fe608241788293050e39b48288e3e96d72dac72a8b77830e34ca5b5c025002e0e542038d33030e2e946c581a919412c7601080171cea398c57bc49f030e04da421c021002e058c4218af5893e04da421c06d00d22bd41e18e731abe15dc4214af595ea39d46b0857702d236ea57ac5750af6358c0b48dbc9197149424b486b85ba0432428c64518d91846446886a86a337e462f8890821b01b40358067004a005c0868cf316f621446908b7911ae2bd4086806d00ce2dec4468351111a0434036806716f621446908d0d0d462bd446783c516f201ac6798af709aa0e2c45b861111952bde036806716f62de403588c119e52bd6086806d00ce2dec4288d21078a2de40358cf315ea2bdc26f88c198be230257bc06700da2dec0348cb71a4615dc66b81691a1a1a8c0358cf3108a2bdc27488370a9214fc423883b1ea22c6e28b87f50f1a125a57bc4d1071620e441f86118cf21a643fa87f30f761e5488d861095eb01b40338b7b16f201ac6798025002e235e1cb88d58b4e23061278ce490a301b40868d230aea2142459c06d10e3331c66b81a918792146086859b80ce01b45bd806b19e6032c05c84650c8a082e1288d02821b04341e0820b195a166a2d9c25119fd166e1e083c319cd0d4603b883c841704341e083c300d601a410583510aea344467a8d1b0d4615dc66c80df10a2166c26f8d048b372c6c58e806b19ea34440348cb900ba20e440f88450752129425483a50d321fcc10482f1052a0a4c6958d170fb6343a1a8c20b00d601a46948cf7197634742bd8cdb10e216b4200859b199620b4286849906a116b60128017072a137c8ca459b880e06a4621420b80d613441058cf71a3a0d4662f824f19d1082e268806b0aea33d46828d1a821b043410584d72325082e44680671702043410584d9119e20ac0b184a315ee01ac5b8806916d22bd45ba80c9018e01741a5859b16fe105c26a8ecd16da06f4073847521760bac5bb82e517061afc1a8459b82c6128c033909b1181082e251806700d62dc40348b690416152429f85770aea2db45bf81bd01ce105c1a5882d16d6022c085880d1e7e2ddc17291ac8417019c57b806b16e201a45b48af516ea017441588cf203e2dfc5bc84170b36082c1758b830b5a2dcc033806b16e2170412685a716dd16b632085c28417031c05c806701ce082a2cdc06900ce2da406380b9037a082e0fc8b6c821b019c5c088b3106a019c0358b7100d22da45ba80cb00ba15dc5b681bd0aea2dfc5bc8417077e039c351810d07521294254820b06960bc4044808f01162d2c5be8b6b0a1245e21a5c06700d62dc406480b9052a0a1c5c18f5916e50bc60de86f30da60bc2105c06716ea1a8c57b806b16e22bd40ff820b04122dbc3dc87f30b4e166c34c88d485e3090417283268413082c10486d4821b019c57b806b16e201a45b48af500ba209c45e82eb05e20a4c1768f2f1e7e3cb4008810d021e0ecc2d985ad11ad0bc60338b8315ea0d2a175c5b1052a3cbc79683b300220d741ad8f3f05e20bac46bc6990daa1fca459c06716ea22cc460c18d16d922ce033806b16e22e040348b691eaa15d427184df16fe0efc4608b830b6222ca460c06700d215d45bf84df01ce0efc20b84e302c62da446083a9116523062fb806700d62dc40348b6915ea017441388bd08ea0d2e5bb834b0d7e2302459c8d7116622e425284a9092a1b7434c50bd859e19aa7aac88d19f322dc1d488cc911b032c06380b900da01ac034806700ba159c11e888d23263d545bf8b7b16ea2da45c0846508be0fb480f818d16da06f485e84e50aba13bc23d84a10802101c5be8b4b011e10741ac83d101b2191489e877916e633e437a50bd82c6019c5bf85670946426e034806716d206f406580b908ca01ac5b8806d16f60174322913d16e62e0c67c80e5084a16c482683b3001a00443b1504d8eca3cb476a8f2f0012051280fc0cb0172117c232806700d62dc40348b6900da2dec02e84ed09d6128c23c882f09422db42008407037a2df45a5808f083a0364322913d16e62e0c67c8f3122193d562b382dd111a3d5403382e11789403e2c185e50b313f9606480b905693d5606580b9111a3d5423286451fc93e5603580671f293f96035806705ba3e568c88bd08edb1a7c1e5876d0ff93d56033823d1e430b746004f018a123a3270dc7710e4534262c08596911b223416e8d089a1f1afc4234d09847a032c05c806d1a123484232806d1a42) (ReplayFast.packedGroup 6 0x22406c86f505262fe40d48891a0ea2e8231dc06700da2ff40348b8f094e108c06580c90ece1eb41d9853d0b621acc31d8c0490a30b745bd482795fe2d7a1a8c20b06a204323ffc06900ce2e441df8b948fd7019c5bc8b7e8c7718fc316435185b614a40f1857d002e1a8c1a890a708ae170a1a8c1e30afa0324308901d00ce0b745b942eb841601ac0338bd105ba2dc2105c06d00d60bac1058cbb1bf1082e175806d06a2082c68682e11121082e064806d05ba4074105435186a20f14175806d1cb60b74690435180da02d41758e5105ba34621a5c7fb0d3d0bae03b834b07860f0408680b5019602e4036806b06a21ffc6f98df705d6214423242eb80d637dc59b8b35094e072c211805d08ae15ec3f58dab09b2138c06f88bb104e094445e82eb0d3e439c31d47ff816a0f0403587ff030e33c47f28cea8fff043405a83c107860d2c1a884a710723cec3ff845716ee346a3ffc2dd195a346a3f5c8390396159c26b84d1108a20dc34f87f50f1a1254238846d028a1c2e29c87ad0e090d460348d5505ba32d21a5c0b507820f0c1a582dd07860f0405a80cb017201b40358df31bee2144230434b819602e40358d1b19e233f423040b5804a005c1a58395093e0e5c05a8351021a032c05c806900ce169c38584df09aa063422f87eb16d22db45e68b7e8fd701ac1e18d0119e91c2e05a87eb0e1601dc8ca470b86a21a8c3f584eb002e00941a58067072a127c05a810d0a5201a45b484a70ffe22e4385857c8fff227c06580b900ce118445d844316fd1fae086852900da01a4012801706960e5424c84cf0d263eb41a8434b86a22bdc1a5459b80d6019c5ed80e717550d2e08680b506a20d2c2cd88b3094e0dcc03386a30ffe2dfc1e584570ed61fec34f88dd117a1fac2688c5f16dd1ffe1a8834b0ffe166a46acc31116f094461a47ff8d463f943ff84570b8a169c45b806b04a2094c66e48b780d633b41278ce08fff1ffc68348b3819201a465c88b3203a32c2459c06900ce2da40358251195d166e1a58067016a0dcc08680690b36129c5b48cad1971166e1a5810d016a0dcc035859b195a33d47f282511a0d1ffe035825119e9166e033842300d22dfc5b487ff0802101c0e58b7d1696032c05c846500ce01ac5b8805d227a19145c18b73221a3cb48b9434b821a02d4211835100ce0f0c2cd838b0696159c2b48ecd16d90d2e03387ff0b4e2dbc1a5806916d2072c1f680c9017201743f586d701d20ad45b946d78dae113a3ffc089011e2d2c2028b7c8fd718c4033806b16e209344588b728b3702d41e1835100ce1a8c086806916d2129c1f68423004a005c1cc859b1182019c1a586a300d22da40e580cb00ba1c2c5b680e7089e1dfc3d291050ede14e45be808909de45e45a5470b83c6063441784d1107222f40b8870b0ffe1a7a2cdc351016a019c1e1810d018e02e42b385690fd62db205ac351021a031c05c806d0b3622cc69080b50ace15a43f58cd6816b01b40338b7b15fa1a8c0348cb703961064071806b19e601740128017016a22dc37a878911aa0e5c1f6844f118318c42e240b580da019c5bd806b19e6009400b8b1b19ae235c036806716f601ac679852907da02d461e84050a1a11ec46040b580da01a465b806716f605a457e81cb0832038c02e80890dea1e2405a844f1a0618c44584b1b818e02e40c681f095fb01ac0368cf3050e0a546818d250c8222c245bc0cb00da02240478c3d22f2347a459caf706a122b636e869e8b6701b403486650cbe133a2cdc351021a166c57b806d0af6031c010801719ae16cc853819d116516ce0368529018e10042038c3d035240e4663459b86a22bdc2cd4351819602e40368025002e0d442d98395080e22b46868c9d181e01b42bd8dad174a06a46c348ad86a2009400b85b3072a1004033810d0a5201a44568b75171e2ffc25388b71a662e9426c8ba10a2213e445a48b780ce032c05c846518be19147ca8bc4915b22dc1a885b3021a14a4035806918be2bf445684a71a86093c69e4afd819602e42328645183122b60128017072a10041b98d33174a13642718511115a22f445a8b1b0d3d22de2d9806b19de317c1278ce28b670d44033810d019602e4036806b00d2127c5ba8d0d196633bc25388b719a215ec23286450b6522de0358cef00d232cc0338b75019602e40f18169032220e412884d1200233fa1a8c06d00ce0d4424f847596ea34341e18d1086a3019c035835118da30021a8c10d06a2019c29483c316ea2dac5d780e70ad215f40338b6b175e01a45c784a70396009400b839507da208c57e8afb00d62f44211805d116e34cc5d2816309b62e8423a88cf02160bac0a287db0e0a1eb429e435180da0d4472d4b6b83062daa1a8c06700da0d445fe4ccb8cd2198c2674cbb85ba33ca45cc06700d62dc40368b7b0c7e2e0c2d888b8979b15a425388b6911b0324063834690d70ab41288dc69027204c7a8484380d6019c14382851799184606480670046098c3088b5304da2d5a308c26f04ee2f02086c611021a019c421886b0aea0b74601486b90860434033886b111a309c60183bf030e2dac60b48b1819202e415e488d821a1844421886b111a032405c806b00ce15dc45883bf1976061c26f8bd1175e332c14382b517d5332e1df806717f6009400b839507da208c0358bd118be)) (q (ReplayFast.packedGroup 6 0x93c7f28b7718e5202606580b908ca017412881031006410c17281ad0c8a223464a42bd8192009400b84df15fe13d41ca8457035a032405c824f057a317c63944f5835a407464b420384660bac1e080b50072058c44884df09b2138c57f80b500d621242ba80b502060bac035805d004a005c1ca83ed08022c7462f81ad161a2c2c6428c8718e210741ac84a7104222f437e87050d3e1dc436687670fea0f441028203101213d433b87e891232bfc44880cb0172117c2008465037a040c035913d0c8a2cd446781ad18f9233e0358b1d11a2233a59ac425083a384a58ec089011e3212468c06b051606b464448cf81be00e4035805d0dda1be40d68b7704a631c2448c06b109306b4640423385d60f0c1e080b5020a06340b1806b104622441198e071fca10fc424483589de0f42119c3c304a208cc127883484670f041e182330def3f941288e3c84670f0c01c810300ba009400b8b770b4e1bdc7f283970df610141288e49011e08ca448c3c1078622440d6843f195108ce0de80df0072040c40187f9046e08cc1d083a51e2d22461e188911fca2122448c3c3049e094441acfe51ba9208e1e083c300da01ac58e8d9f087e093c6ca463b8f1a124218dc2e511190aee245866a83f7100c5ae4105820a02d40928e6702c6209a082c2eb016a019c00b8023166a0c6c60083bf17f604140218b85178904160fd882300ce2cd405a8069171e040c18d8c0105d6105c1df8bfb020a072c253883517d6224437e863b00d62f4406480b900ba233c62f8bc503fe1b341ac8bff080a2d6c06e876323420aea467c0c7017207dc466c4d109be20e20fdc067166a0c6c60082eb077e2fec31d80c70172009400b839503f6213626f81f090472cd403382eb063630041df8bfb0112208c5ad83ed16f120d60338069171e01ac5e88025002e0a1c07487632346208c1f68394820b18ec59a806705d60c6c600806b17a201a46018577020a464c46788cd109a0c4c1998834919b464c4678067180601a45c7806b17a20bb441a8bf8912318ec59a806705d60c6c60080b500d22e3c081806b17a2410c5fc8821180615dc0829193119e20d640988d10d7e30142d888cc8c772cd4033831b18020bac20b80b500d22e3c081806b17a2049406480c7017201740c88baf103e06f407388b9107a18ec37f9043100605145fc82e5094e300c0d3834f209e2e8231dc06700d22e3c0de806b17a201740108f2f0526069c4488bf88637019c0348b35171e01ac5e882eb016a049418d8bfb06aa20d438187051daa1eac3b38b7d03222ebc40f81bd16fe159c2ba863b18052dfe0338069171e06f4175806b17a2032c05c806d00ba119489e91a10c8a397c5f5842501ca1bc25bec2eb00ce2fec1aa8069171e01ac5e880cb018e02e4036857b08ca44f431891a11cbe10942d8861307661acc25184a72222300a41acb7d00ce2cd417580b500d22e3c081812503222ebc0de81450946129c5bf88348fd70264207431b816a019c0348b35171e040c1758b7316b600fc5c183ed08022ffc20e835917221bf418d81c30fd62e825c8c06b00ce2f44064805d00461dc442883d322022f8a18dcb3500ce02d40348b8f16e62d6c5c182eb080206b45d78b91087a040c0a284a3094e300c18d86eb09ca11ec3f58512972302d40338b3516e62d6c2bd81ad175d2e0e06580b9004a005c22f839509a215ec5bfc06700d22cd45c782eb016a04940c88839094e15d46014b3585d60f0c036806b002e008c59a8df31bfa093c5c28ddc966b0bac1e080c9017201ac59a8df704a23d747154b35917610fc60c486b894e20e2410c1cb094e0512175c0c7017201b41758b3510d6208485a8e5b0af607da5bec57b03f5208605a806900da21ac6ab810305d6059c0358df90072208437b824f16ee376a410c86b05d602d4034806d1aae059c0818b3516fa396c0718b7f0aee39740e5841910420ccc0f186fb02860b94878806d00d609446fc4b7f83f62cd2410c06900da355c0358df900ba0c4c726829305da208478e4b7d819602e42bd8c0e96f302e400b80a096ef317c246812a96e7005c7c44b718396050a5b7c57b105d22e62b388b896d706b405a486b85d60b6c7f2886a96d31bfc081880304661b3a435c86b00da371c59bc24f1ba52cd605a80c700da008457f8ba2917315a411e4851811a081c36647eb818e00840ce42eb8fd60bac413c0c7017207c23f5c06700da2ff40c682eb816a019c0368bb500da019c0d6882684170a1c36b410d8cca128205ac06d00ce043405a820b05d61fac45c885100d2019c351882f05ba2da45b684a72136058c57ec4ed09d62bde23c84a09173032c17580b90fd6119410580b5021a01b4035806900ce01745fe8bd1171e2fec21181cb094e0d5489e86451cbe2fac2d883b30ece22cc45c47eb841602d403680670fd62ff45fd83bf18011fae05a820b0fd52376036806717662ee41df8bb491af0efc5ed461196c60efc5ae435197de0efc5fa42eb841602d4175835100ce1fac2bd8611175a22ee32288b08c23019c3f5857b16da0b7c57f86108fd70b743f548b381120a1c06d86f486a30bac10580b500da019c5fe8bfb175e0efc2bd8c0085d70bac2b3820b016a0434036806703820d445fe8bfb08460efc1aa8c010c7622cc45ccaff16b522ce033805d0042) (ReplayFast.packedGroup 6 0x22e441e8023216e4652011c1050d46005405a81fb02ca22e407381bd0206008c1c584e909460c6a011c0b503f6059400a81050d46211433683ed117220f440f80e7037a0bac20b83c306e6040c0128017073220fc46683a9074212a425286990fea1fec3f987bb0e5a082c1788043004608f48878fa8847b01ac0338350804705940648023047a098c42142f180d6019c02e8bbf15f23f941048bc3050e0bc2105c81f00ba088c2cf85eb04b6082c12b42f996360412119c6a30b8907ee00a882705d6041400a80250786019c00b81fb072e169c5d482eb0786019c0358bab1fca09345d641fb8786019c0358bab03f60e2c7f28bad0407463c1268ba883f710f40128017073202cc35185a109d2209c2be84b1097242f2059c6a309d9005617580b5020a080c05981fb0466105c21e818d00d6019c00a859b17562f6445c808f05f20d467f28bce85f3019c035818d175606f40b1810300420be43b1828917a6069c83a8b9e85f3019c035818d1756058c06480c7094e2f7411e828905162f4c7e38bde847b06f4081805d05f100560598025002e005426f8395016a0bac082820303f608cc21e8aff0819005617580b5020a080c05981fb046606340b18103047a128c26a8015037a039c45c831b828a1bfc38e81ea802b009400b839507da105c08180cb0192019c02e8bb7011e0d6462f8fe517522eb402181ff01d20a1c00a87630ece1de40e581c9221a0f4c5dd8bb1177a171c8bd423d85d602d40828203016607ec1198417031a058c081806706362edc0478351047a11240e584a70ec60a1c7f28bac86a333e4175431b816a0bac0828203016607ec11988b919f10be640481ea84670634033823305f208cc0c68163117601ac033831b035a2eaa18dc09900ce06b45d68bb722060a1c20e831b038607245cd8bb1004241d218dc05d035a0264044810300ce008478e82ed176241d48d24233831a058c08180cb018e01ac033805d04662dcc4488b6116a22d541f6808f083a0d640de88bb16b2039414388cf074a128c253877116ca0f44181c57509de1572119c18d00ce2ee41198fe517e908ce0de806718461074047806b17b6058c081805d01ca0a1c78e82e505da223460641fb8166080c082818d016a02e40338025002e07ec119839509be135418182f901422d8a181c2eb0606228c44f84a704790c0e2208cf885f306b45dc42339fca02cc20281fb040604140c6806b00ce08cc0448b6316a22d545ac88b91056137c62f824d16a508ce059840503f6080c082818d02c60bac05a806704662ee45d68b5101d20be40e581c317762f2c5cd42f9807e019c0358bab050e040c02e83a50df209dc5bb8ba8846702cc20281fb040604140c68163016a040c17580c700d6019c0108b6b16c62d545ac8417050e233c2538b651e0246920fdc401112102ce1018105031a058c05a82eb1fca08cc1a888bd016607ec17c80cb0172117c2018067060610940d6913d16cd0c0e06580b908be100c0de810300d6019c02e81ad16aa2d6414380e506363c7217cc163031a0d440fd80b3020615d426f830305f2019c2018611084606b45b2461180ce18440d68b588c23040c0358067035a2d543088b6485f3005c85382f8860706f4035806717aa2fbc60b828701ca129c211876285f3032c01283e707ca2214424858b111a142c18182f90cd507ee059810300d6019c00b8bab175a0a1c0fd85751776072c21184a70ec6440c20190a683f7032c06480c70172117c89e8403109220b44468509069a0c0c36040b38206019c02e81fb06aa235c05980b1015a1094211880911a22ef45dd85752279234606580c70172019c01081eb0ace06b40d3819d08be100c5a741fb8206032c05c806b00ce01745ea8bb317de0a1c0de80e5101207ac2b381ad03f6117a45ec2eb040608cc1a88fe5020a06340b180b5020601ac033805d117a234420e835911ae2f545d98bef180e0a1c0de80e52351235e081806b00ce017446b8bab175a2ec414381c905da3c7457f910291af040c035806700ba06f446b8bed179e0bb41498f1d01b22bfc5ac48d7837a011408181250196031c035806700ba039446b8bd30d460a2446788090946129c0f58bdd0ace2e6427248d781ca06f402e828716d23cba468c06b00ce01745db8bd917e6302c0de80e5050e0bb440481eb1e3a159c212913d184922f645e8104919f06f40728762917b0c7c446484980ce4692308c1cb094e0394143876286a3022404680c900ce008c57f826316ad08ce10182eb00ce08cc044861084670bac101823300ce3f941a88287020a063446e80e5037a058c05a810300ba0e94424806700ba30541aa80450d9a07fc16d8bc8874b1bf41d286ec90930bac101823300ce3f941a88105031a23740b180b502060efc45c828701ca06f4033805d004607ac38e88090dfe02348218be51dd6301a308caff0c21202638e871b0dfe1dbc1d2c3a5028908ce035806711ae2f52101c20304660bac1e08105031a01ac4048d9b087e363445d82531b2d20267f28203020a20240c682511091224606580b9004a005c22f84df07292126127843f1b1d202610182eb078204140c682bd84a2369a101c23305d60f0405a81630406094415e8aff019602e423282510782202432281ad192d202612880390206202437e86f9035a)))) (q (q (q (ReplayFast.packedGroup 6 0xf9a5b7d0a1092d2dae29790da96d30d9c21883e696cf1a9c2c185e516c73b442cc4b5d8556191a5aac63f0d812d46347866a969f42bc2b6485987d610a42084015802a21623a5c74b06611a6e33c869a969b07641a64b378bd62c6a59ac36f07d522d63c987c090132024324864b0b9e1e8428148098fde22d43cd8808917b22f440c41a583ae069258ec0fb08c92c6e3db8b0d8fea1a7a585d16b07d52bfe2c085eb1e712be633e85fd0d6d2bde50c85fd142129be68986351a2129a67188da50ad238ca533c5fb0c0a29a247dc49109560efc2b648dd890a19aa46bc6892041234624281552131233e0748f70919b17944fd443f887e29ba45ec7f71ea122ee0e780d29173018485d48b58d4e424a459c6a50f6e1fd47a848a383ce23ea44fc6890d89224e0e781f68efb149c3be489180b24102446c1df20791cbe0e2872e857b10d415e488581c64622435c0f3230d21460449172909310b488948478396415a1a0c28f0681211620d8eb69087038c747484180c6214241fc1c722dd20f6212910a90770a7487f451583aa4442280c5150a0120e62f690669023039c408480f883a203a405c29110151b4610c86d0874b01641d242eb882a0baa41bc18b040504ae0ed812a9067076c780482f81de01a2416c29f1d6105ce0e8817290571474858482783aa3efa401c0611005208e1518ee08a0f076c283481f82f63b62404c6570a051ffe21d82a501a51db621b8fda8d3b1b7434e470b841e092a37cc2290be642ca37bc29b04911bbe3778001001a414a368c2fb048d1ae610782468c771dbc00683ac8c4f19a418c46259e2601e2308c0f1014516ce21a82a50baa18a22d6c43b03c21afc2b0459f840e459a2cdc551215913d634186790cfe2bb2247c6930771112621f8a6d0bf229ca21fc5fd0bf6299a1e5c17f1f65011e0758046874b169c108822e86a311ec287431b83b6423217cc51b1e0507ee33a81fa85d70d5c1f783d0857b1754883420b9126094459b420381e602120d7c34d205a0d1a095c4330a121582082c59107ba1762064c62501a2189a05cc5fd0d7220643a087c905e619642db40b58cbe199478580b385360912034c053013d0176026807c804b17c42cb40238cee16048af8698802b009400a810505d602d4417802307822bfc033806901662e1a011c105004a20bc0348067002a0bac011805d170d02ce0d68b4c80bb019c00a806916d62bfc5a6402380d201ac1e180b30046351c21f805c816702cc034806b117610fc05c824f04a6350205cc06b00d234dc1288d3a816701a40358d45117609446a74025802a0bac05a8025016615ec034806b017234bc45d82511a6102e61e08069035a02e457f8c50817301a40358b73189222ec1288c4c816701a4033801515fe2d340348067002a00942bd8b6b170d009600a802500d2019c1758023016610fc5c440b380d20054033802501663f945c640b380ce01a4035824d171501761278d3e804b00541758069078600947f28d52804b005403482eb078601ac1288d46804701a43ff83c10786358200ac2eb004a0f041e18023002a01ac37b8e06802b04145b78015016a00940b382eb00460414092805d025602e202ec0b5004a0bac1e08023019201ac2ba805d037a02cc704825115fe13d2059c567016a00940b382eb078200540818423094e208441c88cd0e0a135c41b87ad108a14e4105869e80bb01ac6cd88bb057900960118015016a040c08282eb024a019c00b805d02ca1a8c0598025040615ec2ba88bb0b662eb40d790a708ae171411ec2db0b5106be033857b035d080e01180b5002a01740b2882711b9032e1df8c26804b1a8c27484a108f6009458d88dc804b032c03380250af615d45dd88bb094e2eb445a882d173613e45db83e5080606be5a8910306a102ce35180b309d504ae3518af709d901760118015020a0bac05a805d017202ce059812515ed02e618d84ea80bb0054082805d0d46211202ec01505d6465400a8023016a040c17584d1106e1a7c3fa878d00ba0efc20b83a10946159c033883b0a7e305c0e5870b1041017600a80230d3e1fec3b587f3016a134441b866d103e040c175806b00ce01741e58355008a123c1bc883f0256211c33a81af17b615d405c41af8d4a3a2410486d11daa20848218ef682570054268883706f220fc0118549017316cc11e85a88047005408280b506e6008c35180b902ca21143b681050d46005405a80b902ca06f40818039035e13ac27684a3091a051437e86f9025506be05c80b5020a1a8c00a8165108a0bac0d784d1119a12a434c87f50f760dcc1019145107d080e1c585ac835f02e405a81050d4600540b2884506e6009400b8399106e13a42d081af064e1a7c34982c50fea19ac3c68469092102e617c81050d46008c1b9801505d602d40128017017221148ca8841094619dc34c87f50ff61ff43c6876b0f6a0f2c10188cd216e208c41b8401207e20ec1d0c51708da1242101c2f1107902e63518103024a032c05c806b00ce059c5d58bb916e622ec5a88bad22060d44276845f0716080a1a8c06700d62eac143808900ba159c2ba88330396108c25388b31e7e1eb417282ed0a7a2ec435991ac863721ac8c942f18a4215ca11ec2db0209082e3fa851708da18ea0fdce8b0d6d008e00a82eb016a009400b81fb02ca) (ReplayFast.packedGroup 6 0x445c1324885882e22121a0c1c50681384e0b29066998f14a47094ab18bca331a41cc5251561147e28f883893271a944c9499d8d4a26720b9c11102e513ce35484f2a04f071481350558cde415278ec0611e390cf60df833ca09b01848265067837a38f282cc3c5007a01e2829c169110a0f0c76a87f90022000c8294239811608e282bc56d215e3bda5b7c67116dd41462a4857ca09f015c7718136a0831a2436082ab113d31c62918c70a07b015c1ca502f8d7e15f2816c6c10d8a0aac867501f8c3a41ca779c51b08da049c2498ef305f1401614f90f89fcb150c2be4fdb8a5a1f627e3c0cd019e18aa7dfc091012e103a7d4c093012e144a7ccc15506313e5620f84f91051237616588dc9f13053418c4f778cc2198c0914f299e5226f429189ce9ecb26bc30289b095a7161450a4ac983c20d32562cac9158a2b4a7aecdf5049e2fe27acc58f1c7d325611d89c2959b1a4c64a44f589ea2b327aacd310c8d3d3e2978f649e9b083c48a4e978c363a5c3234f398a7e42b2794c5170a3226e2469c8d3175e40bc5ba43c980ee0f22790c3a915a1267635586a71339264e35486ab13253c4e1c48f0f88fa1282784c5f50bd227126f3c25d1bcd3c1e70a91471b9539567258e550d6a395a724c0971c913c0e21685629df314742b94ecd816e030c15a4eb78902456a758cf990a21397e0688e5e9d2f0a6414f85da9d2b0a641314e8f847627c2658c0bb19613a2e0eb815a993338a464c82771bad39d66af8ff69cdb03f48024e679a62402272fc0bf0569394e0eb811902b139460ec8e8c9c930d840194e4386c22ddc1f24e3f803a00c45c14e3d82060512709c41f1ced38261b683e49be70c6418a81dd02b5120e6dc88dd090533ce05d8cf29bcf17dc2ed4de582a6245484b8dd5854e09126e9c2ab0c5d371e25382389b7b19b458d4dbb8b16421c2ef82111aa536e6162915a9b4f0f8c8434d9b9e1e0c4a5facbf51c7a0f047214b3d967a2eba6cbcb7707d136566a2866a9b1f00e403c4d8d911a0642697c2691aa6421a682cd2f1a09358e18c8d61823a19aa6afc0bd01760d326aacaf104be268210ac4b10972085246ec69311b9354e2ef861b04c5351616382c900650b2e1658d449a9f014c7c442fd85fa19aa6a3c4c1096a19aa698c0bd017e18ba697cd311a5d351616680329a8310b422f4d3f85520912699c9790672251a562c52f158934c6129824d17a1247e3498485059a19aa48dc52903f524563498f069227244c48d85371229246648f852b123134be6f7908317d51bbe03286ee9a571a543354d2992d20ce449b415782ae4262692c9f70a5a280a3a0c7411031348e4b6853712d5348608a81170cd533e633a8cf89a3f07542b14d1d83a60d32191c3230629346e103872e96632cc48544acd8cee2b3268cc48707cd0f5e206905907ae1ca268bc3791975344e4d38933027e23ba687c94311fe04fc4f24d0786be0ee2682cbc51b8a09446e849df88da11ac4ef4d018cde2cda678c37b19e133f61999012991332243f74ce78cfe339c35b4cf98cfe1a044ab4cf58cfe14dc2398f4f0d6d33ce05f856499e30de45194ced86f60de4514469b8cda1a6a5d2c67b17490e161c284a099d700c41174ce79e9a12b25d2c5830bca2e9245ec8bd0d75339602c8fd699c7058c193434b8f7e0d2a66ec6f10f5214e266dc7bd21d9334677c83a090c719fc2fd88630add244e296852f1225331e2c185cc99771a9c76891589973161434285f9196f08ec2db45538f4610ec44f43d98aa60f6428847a1886615722e5c7a10b95122e018848a953717a454d4cb5a0520ef25b3c66f16cd32ce05f85629963033c22f4caf8bee14a45c8448389063a7a656c43b0ab9057608e815c9953120c5a84c9788660fa231cc2b30c713256241866a99131e6c27f4c858a5e2be251ec445088228f2640c7b7102e1ada63ec6a50d4e2bc2639c43307cd31c61ba8ee498db084460a47598d961d641bf4c5f8bea17a45404c5188da1f5a624c01d00620e5256ec651173122b63538adc84f70acc13d40b98d0202e224ac8ad0929309e2358b98984b02fc2ae4c23811e4362110c58f044130660688f7690b321642074c1585320992607c51f2275302e1b083e6954f17a42fa8aa6954717a45514c0380c23ca25eec5e917b92fce2f485f515492fb68748f5097cb10e41de4bdf8a5e07ea56ec6a50d522b725eec5ef15dd2f662978f08954717bc2fa8aa297a712ac3cb879e979f39d473e83c1184d008e2f98022979b11cc27e4ac98a6e14b45644bcb8a42146c5694bc98fee3c125dfc07702e12ef62908a02977702744e54aa18cea19dc5504a958a4e148454a49bf8a42149c4df4a978a42149c54b4bb988f6016402a84a09563146c2908ab088cf119c7a84bb78bca3a548ac4bb38f7e1be25d8d159175b44dc3e04b85970a0fa25d1c42917452eae02c83989753181433e86b6974b08a474b4ba388ae0fa25cfcc3d094e310a5bccb790f812e6e29786b691f71ed43cc87930cfe11ac29788fa973319c48934b9588ae15f25c8c6890d812e365c283e6971701440524b8986da45a25c2c0d1017e2e125c3c5850c0a172a1fec09d07f92a6e2f985f515352e1615a8b768e6f1cdc1404b83872a16a25bfc52715092df629389b896f31e4c24b4b77885210d43234b738852)) (q (ReplayFast.packedGroup 6 0x922873d01d1881130e5a580df1872033c0669227185e094c61a8c372456311414b9229187a091474c90e71866128c261808d1886109c45c522b81764022914c1b9052e109491484a71886076c61590d301163c72914c8b9011a477a913c0cd22290db62ed836ca44b07740b0522382c6050c0de818d1859488607c8e9ca43f10541ab83d2a43b0074122521b8316021244ac3290335003e0e4806105da002c7978f3f0e4a003c120400b8012002c44a521985060a6c14e8c311872081c176916d84821c048b648cf8c6a233a90bc07d16954856379875305ca0c147da8c29185605a478e81010339484e0de81bf18520c3461c4d6182363582908c0fd1882105420b8419083630fc61e8c43188a0d9c907c4c917c9483620a8417083230fc61e8c4309860ed2905c16302d205646144ead88323ab2904c1e10d7e17542898564a40f47d461a406780ce03d40695205837e0a243b75203833a30aa900c08d051e3cba8ffc181186d47f61288c30a3f740a475051f9849e30dc1828c30a1973dec86551f7986e0c146144f5b823205fc7ad51f59d6230da8f9c1df02b547c60bf9036a3df0efc61d804d23c2020a7d0c18b1f4147b65a5818981e602140c48c36a3d7091c8f4c305186d479e219836ca3cb054418b51e385ca30cc85c8c2a9fcf0934617825116963f9c61b51e1831e30da605c401181541d608c9074a3bf3a6461951dd84a630ba7d7c1b923ba30b47d781790232057c61581c51ed630e28eec1bb185606047294fdf9fbe30b28edc0f523b302140be8c36a3af16c41aa8425076547562bb84ce9a77034c80f9021085a191a4c7c6a7131d330662c8cc0989b24fc19c8970898f12f4259866a8987130c2638f0a92df34cc511493d927a0ce44b74c47988e09cc1368c4c988f311c1378d3aa3a71334335498f8d521aac4c74c1398262fea693d1d31a4e0fcc62051d387ea0fbc61f414982d2052271fc031043638fc1cd51d1887234fc01883bca39f040c78e4c65811a31928e6c54d2041472e1f7910d0b921e043b883d2a21b0fbc88650d78522435a8e4c763209a420600883ac89fb11b484084fca2670a6c15a41f983aa07e27dfc0f71ed133d60cc8cf49d6303d46b3c18f0109323e27184db0ab5315e292852714fd231618f9090915f11b4093849290ab097c04b8091012a024c04e8c8f18ae0f3c0cc88549143228488c889d8a4a149c290889d226222ba450c5210a36228489888c499c30e2c7df4ccd804e006409b45cb879e179c2e584fc997b0314060809701263ac2632c28f1e39318e139826f19c10ffe04e83fe97ef44cc65e4bc398c6359c0d58ccc97830314060911909ba134c2ae4197832a065c78b4b5983563192580cbf7193921c6580887096a72f045e18b5304da2d625e1c26f04e62f0a8e3c49f0731471606180c1068d2f8604b80930a212f065ab8bc104ee2f828e1c0c301820d328e0d0bf20461032086c38b021a423a8dfc6a70bce149c3db51bd805e121c8ddc513226e14324e8c52113a146e6290851b13d946de04a80971fe13ef62a88fbca36b3a6405a85daa36714843db51b18206072c0a251af8a123b120a3c103028d3e0e7c18266a35b101c82d51ab839238f265dc0e320b124862f28cba9233155c8104913922624644904cb78d0a32da8d4c1e10ab9469622190a8a34712dc1da436d86da14141f551a18a260c6c2865005809e02921a5c2290696403a46ec8dd00651da621d90048ab31a3c2ac86c48dbf0ce433d90b70dbe3d421e3c3c70ed20e8285bc23b216d4666508825f12e5465602f806100ca2e4a8c9c05f01c20a14378518386ae0f4c8c1837ea31701448534eed9dca11ac776518786720b0c196512b88e644aa62cd18b230e31628c8c6410b65045e08981170a1d463e22b8408a31706b462c4c55835a069c62a4941942e25cc19c8940a3130324314843b0d8935be21583ba98d719c429287b698bb31740d581a718d5317662e81ad1add319e6338c30999f3a8400f8eb2997f33140d48cd498cf32fc0d48cce98b3319c0d38c58a30f06ac6b5517b8b92225a8bcc03b00f145ce1248245060e3c2a8b8c10b028945be88b8262a2d710cc2849176a2d310cc8bb516786ca0e5a8afd1171dd508ce2d38232a2b70d6420e83aea2b300dc03c44618176033c2305147823a0582605c429181544f61e6850ca2770b0c197513783b6067289ac1df02bd449e07b8084842f085c150824a9d1704647455123816a44742d45121884e185288dc3df0a25444e2a1850ea2230aa4124510f83ba057a886c41508993d3618f82c51e9a3792327c66f2246193c3268b62a21719d4352912e86df1994287851306de31ca884c2f305ee07240a2510388660f92880c5f70fb52dde5bb86190bb143fe1f1850c916719b429388b297db17ec5f64b1b8cda149c58d50f180b239226f2c31f1bc91b6634086d90fb13c8e0e7809301f63c8a876c0e91f0d43a67858246a1cf1b441de8cb500620c1c1234267883a0d641d6421f84ce098c10f85d89fab072c7ea50db8b16176a86cc6170bb5433e11d85ba8ed31e343b44477820611dc256423f847e16da85ec5d507cd3d5e0cc8f56a177043c0818492a16f0b0c17950b39bf2129c6ff509b8a4a44ba849cbd10b622ff2841c78d1dc941ce08685a897db0acc2f78beca0cf) (ReplayFast.packedGroup 6 0x13246218423083e30f461f8be522da474a264c233241e30f420b8c410992107461f44c98daa116422d8c7322ca185c33584cb0ac50d76056817d023230ac0e291ef1862018c04591d9005e1bc41ae8c430e62105c20a8c3d187e13241da4731805e02b408c8c2b038a022c8ec91ef1862018c0be86f1004e0084119841301a60d746218c411f1a03dc61a825116951b56314862d0ba21af4335435d884645fc61e417d8042009c11980d5101a034c2178c40815b046461581c523de30c48ec8021004e00b41198c4502fa035440680d3188210ac2168429187a310c61f85b10d6a13e405687d50eea4484407835b8b8e099461940ad901a31042168c43085230fc27c80ad0f5214ec2b381e9103e30b20becc45023230ac0e291ef1862018c04591d916062c1476f86f31e5e1b4c796817d0946053c25f8c3d0b62475c41e83b31876004c1ae835b04820bbc1739185186e1b545a587f300ee1a64351892682fb0464615808b23b207148f78c3100c63b7c37987ab0da600bc3988c4302fa16c41dc8c3c82fb1ad48f78c3123b200b411991210b8e0994619859f05ca05f40af47319dbe00bc7f78c3d186e1cc40c091348e6347bc61885b100c60464615808b23b2071437986d305ca167c1208c3303fe3f9c61790f3186905f608c8c2b038a47bc618806301164764080802f005a0994619820706521cc41308c370b9205f461f8b4b1dbe1bc43878251033630d42778e5f07d53b7e08d8119005e109c20d84251886310461e8edf1d411cc604591d902021cc479a870f0dda066c212842109de30f476d8c3ea3df47a4016824aa3db0f0c8f78b4aa3b3476414191df805a09128eccc31052630e41468c33005a3baa8b6c4350ba2441a7d7c1cd1f5e0c0461c4219a2da086410d84c6a3a33acc5a5516d80620ee2756c1c11d59439e14a84a70b6245b2826cc3505523f7e88a91dc9fb30724030880d02d23f7c82686e10dca1bec0a48143094600247ec8c4523a230f420b90c7a402477a826c80d20b230ec7bd8079078630f405a84c707713f7e01d911d185d3f6620d82971e5d3f2661c81c9185206fc7ef4f0f9fce30d2416c17b1e79189682683ac89871b4c2cf42338372130c61891f9188208cc61e880d105a310c0ef81e103b630a461c8c2b21a60a4c176808b0c4a3c7420a90bf187d18964168c430c4a2d2c1198c3d019e02ec0b1807d003e3f62416c6251696130c61880bb105a058c7e48c2f049a431a416c625169602ec41691d9185120b68fc8c41083218945a58189185a20341198c3d098630c4067882d03b230e414982ed077642fc2518c3f011e22e2416c6251696130c618882d050e481a416cc2b23f2310420c8625169620341198c3d019e02ec11c84a3077a30dc00f818f00f9189631291f9188208cc61e80cf078a157c61d4625a3f231043128415187e10646218233234630f2312c625169647849188625905a30b48fc8c41101a130c6188f0f011600040048c2b03ae07646148c3902d218948214f3b8f12112a787cf0f188a130c6188251186a30dc3208f3a9e1f47e4620880d046630f42618c3100c606e40678f0f052a3cbc372905900f230ec001835f077a128c3b184bf185120b68fc8c41101a130c61881b9031207440e781d3169630a461590d31872022c14982ed1e3a09447878c35105a3112406c0e301ce47b2119c4c31862203461481dd18720a4c0dc81d71856022c8fc8c4103a230b407381df1886018c8738b4b07863ab431884171e5e3cb411985b124663112119c3af049e0d546178c37046630ea919d1f91882203461481d1185a039c0eb8c2b011606e42618c3100c6077461c829303be310c8738b4b07863ab431880cf019a18b444f85c2a1cf2034614817f21cd359e1df8ffa901b47e46208417098630c40dc880d185a039c6b384a7188607840ed8c391856434c14982ed01163c740b181692463439c5a54d67a3f231044068c2d082e039c8298b4b0176359c61b480da3f2310420b84c3186206240e781d503a62d2c6158c431872038c253880ca45b108c9188c3ca3f3130c618922d16963ec461780cd049a47e2918c427083e311461f836722fd48be066901ca45b130c61880cd04a247e2915cb3f187d489e07280e123db47b4616520da1e630ca863d0371869130e06690c71696130c7878c45222a489a8fcd01d1869431e05d80cd218d130e0dc80cd169644541228e99049230bc9138c3305ca094c8fc8c45011a0a4461a8c29186e0bfc80e84c3188230b490680e3039e434c78e5227985e094c9158c34a1cf02ec0424f0f9e1e439c6164f0f819a05a46148c371e1e30c418282489e1f033c0b1922d02d230a461b86a3245e30f406f81b900be077461c829703ae30ac04586f10f521bcc3d58f2f1e5a077c62186b5244e44842e3923109463c3a918c07710793c3e6218c2b0372033c27584e90ace0d4429d84f9187e0fac1b08f0ea45f12fc82e83bd09d20da425052278b623cac61e50e7a45a03340e881cf03aa074c6148c2b188630e49138c31245e038407190e7186948be067880d0946129c1dd8c3ca45b10942138421187a310c8d18c3ea44f05a4616806100ea489a914c4a70761489e0e98c39052e075462186b5084e073c615808b03720334378875104923a6417283411865130e06684c305ca))) (q (q (ReplayFast.packedGroup 6 0x1d461491d90202006c78e816304a2485a19ec17d18620d6c61e8075185201848ec829f0532311461985b1011a3c542cf42e781062d2a0bec00b1886477c1508c330552311404691d9053630d49138075185201841538c3903921bd43bc83030ede1c6c379875301a20404016823302fa30b417381c9094615742b285670d6607ac09f833e860702b4615835b187a13bc284880f187d05f68ef82a1186602348ec829b186a489c03a8c2900c20a9c61c81c90dea1de41548c4501a2002c62180ad18560d6c61e817d094615dc0598ec5187e13bc407417da3be0a6c61a922700ea30a41538c3903920a84619808d23b2040401682e681ef10ec35f8514816710cc8d740a78042009c11980d5101a034c2168c408017002c61880a7054e477a053c00b186200b40598c3901ee0d6c61e810100ea30a40538fd50dfe002c61881cb094e02b4615811f00c247640168f3f240230cc15082090496311418b90970d221ad446140f786b630f408080751852029c7ea86ff001630c40e58061218e02b46158121244e30d414d9172814f002c61882e5005a091a005c0751852002c17680a71871002e7f38c3506b630f40be8c450b620d0403a8c290396129c8ec810101ee002c79f40a7814e30b47f38c3506b630f40be8c450b620d0429480ad185601d461491d90202006c11982e5186e42e41a78c331722023418180d501be4742181c1cb094e338c3b140a79fce30d41ad8c3d02fa31142d8834100ea30a40e584a723b208cc18180a70016003c17286d486073f9c61a835b187a05f462285b1068201d46148233067a0c0c07b434186b630f403a8c2902020a6414e8c3318720bb41a08fd4867b0d6c61e8fe7186a01d461481cb094e47640808233206a1d8a0becfe7186a01d461481cb06b630f425391d9020208cc14f817d04123cfc181c2e50e010826016808d011e48ac619419b854a2cfa056c0ad18623c3c0cd8c45015a30c403a8c290386022c1ad8c3d23b20404010802704660a7c0be820901a6019c07c80fd169630b46208169082e371c78e8c4305ca1322104c19b188a01d461481c301160d6c61e806123b2104c21a843b085e1bd461f8c4318821d9c1ac84a723da0eb20cdc0ad18623c3c10480d106b630f40568c310b6201d461481c3020208cc14c829d186630e4103921906520bb487384a310160cf46218723101a1c346208303033508261ad8c3d015a30c42d88075185208cc104860f01ee1c0617686d5868e30e2307c075185202b4618833d05da30e410484ca867b0d6c61e842500ea30a40e191d90116018437a87670de61b4c0568c310b62040478e82411fce004c0ff8c35075e30bc03b8081169508261ad8c3d084a02b461885b100ea064c61481c3011601848ec810116062c1417282cd024611a407b86f30dea3c7479f86d30ece12a47f38241002607fc10483af0e5601dc12d40f786b630f403a8c2902020084013823301aa20340698c41085a10a46218847187d02b601680ad0167489c0598c34815b03dc01691df05420a9c14d8c33187230d4056833c89e710b4266c5750ab903de1ad8c3d0042009c1198413084a108c20b8c45188631041548f8d01a603dc8268b4a867b0d6c61e80751852022c0e1810123b23cfc2538c431e3a058c0308329067a3e6c61644cb84660d1a264c2ed1f9a30e21aec07518520084013823306b90d6e017835b076d0d767fe80fd18723df41768c3086b70d74172807518524764080802f003600b406880bf082610dc218842b0496310c61f8c411862072c047880d05da30e461b835b0ec6058c1dc807d1ed62d2c0b48c2c86b700bc1ad435d80ea30a48ec8101005e13242098437086210ac6218c3f1882072c047880d1e7e0d6e25183b886831c042cf42e79e7e02b6172824680eb006c05680bd00ea311414f8c35055230c412882e682f343ec620407586ba02b41ad8c35053630c4031811918560a7461c829918660ca41a0808b23b23b7c37684cb187a16c48ed8c371696037c03a8c2d02f223b2265c0ad01a2132601783b686bb046461580ad06b630d414e8c39053230cc194829b1862081c1a080d123b204040178f350e1a09840cd85c70b9213bc1f58c3e86b73f9c618802d23d50d0605680d1023230ac0108027037607146168c39031220ec15388d5169502b60568c3923de30c47f38c371f9e30d2177cf5f0c1d0b9e5a5817f00f902b68f78c3100c60464615808b23b2040401681c5015a05f41ae870f05ce104c21c843b086a1bd461e8c43187e1de427c883f06b20ca41ad83d485cf009c010823301a60d7438780ad02fa046461581c523de30c408e811b020200bc01684c9099a0b9c61f873104ca1ca461984ef11290b9e01780ad099a483c61e817d023230ac04591d9038a47bc61880630236047401380210466034c26486f50ef20d743a8870f020200b45818359099609943178c330d661af41038329068219ac397819b05de0b9c2bf85e909e5132e03182330b8e0f5427784cb0cd6174c36a44cb8d7a132c2b244cd815a05f408c8c2b011647640e291ef1862018c017811b023a009c010823301a6132437a877906ba1c3c080802d18861dd461f84f9107e0ca461982650ba6171c33583d506b230f42668be48eeb30ac398850f07d51cc603185c70baa1b5668d8c328993) (ReplayFast.packedGroup 6 0x1b9c82c406b801e30a401a8209169605a461680f9116d003e01a80d504122d2c02f800b046601ac251800f01fa03e46208c2d00da1d7c0c48071241607fc61b8c31060212fc61c8c3d037e0a4c1e1863a80e3029c6188071031201b401a800f01f230b406a82091696017c1278c2f186e0c0461c81bf05261dbc046920c831300d4908800e82f315a429e40a7a3d201c6007803504122d2c038806b014e12fc61e40a780da1d7c01a800f01f230b407e8c4100d6128c06a82091696002c1e18417107a099c6228c3f232230cc14686ef03820622036c035001e08245a5806d00e305f4618406d8efe08245a5824f185e30dc01a800f01f230b407e8c4100d608245a5800b046612fc25d86a3014e30f462185a307862304408400f84122d2c61a91fd001608cc00791e902b1003e0358153186a00d405e8209001e2d2a035c00b046647fc0ad406782f6056a01ac06700e2019c03682a9006a0ab461b86a30c8e170a01ac06d006a030c033806b04122d2c0058253185e30dc10786b9060e05e201ac2091696019c01a86b923b900d61048b4b00da0a8461982a7187200d46168c370d4615ec0c68afc82f30b44865406d80ce08247ef8b4a80cf30d417e806d18620a6c033406d8606310461a82fd00da08cc19e8179083610546228c3f053e025c0694179986a05e48048c4482f330d40bc829918660a341818c41101a08245a5805f060a023479787250b3e0b9419e8c3705fa01b40058233040e30fc04b80d3053a30e41768cc31851081e61a8179053230cc1468303188220341048b4b00be0c140468f2f0e4a167c37987330dea1d5410382ef0b920a7430a8261067230e2182cc37060a30d219ec29918660a341048b4b186e0c0c620880d186a0bf40bc805f01a2104c21b84310872310c61f8c4505de3ebc0e58c2885df172404686f50eaa0bba14cc29918690c0e87d8c3485fb43ec72f8c3d02f208245a58233188220341e1841705fa30fc7b98f2d0f060cf461980951efa30c41818631089a43ac1d2824f185d0cf612e82fd187e30f41048b4b18820f0c72f8233067a30c405a807d1efa17848bd8c44867b05e41048b4b051a210c61b83059fee3f22181c23311623c7a17ece5f0466025c7be8c3104122d2c61b824f05b630ba0a5c14b18590bee3d5861282f305e417d829985320ad217dc80d2012311417d8c310b6230f485f8c3f04122d2c61982fd1876397c2af42fd8b9210f4210803d078a349c1ab9183239616547f542fb84660a6c72f916085cf3c2c122424185163cba104d1f5186a01c48f082088433105c1df8fc08413021404180bd24390506351818f064d019e10c8244806b30dc01a8c3505360a3c04681ff2426037c172806b04660c140a08c291882019c45c8c6521a6024c7c88801173d019e07e82330826019c7be4035851e02340ff921301be0b94035805f001608cc1298c37185e48541078413041200d403c8241187601641734035882601ac0058035007a30ec173ce490abe30fc20e8c3c84830f0411ad22d187a430c6214209801608cc370874f1f6a480a0ffc16923ed05f60be86f683132234621417d81f230b407e8c41029730dc0a0c2e5060a0bfc18382fb18523f6461c40f785fe0d1a056c58b0b51029e0c0815b02b212d426082fc80fb0aa48b0407581f618fc2178fa28043070488240139696004c010884b1869004e033823300260a7c7c64067801600a400c802b012e30fc20e91811879008603591fc80272d2c61a8251209a30c2007c70b23b9002e017835b187a02b4615811f0242002c20984250846107420b8c45188630fc620850907d6174433586bd0aea04aa005c00b1886003c0538013015a30ac1ad8c3d00ea30a48ec810100360084013823301ee30d47c88c41028230b40de90531696019c07a843300fa30fc0b1808f0ec50506007800b1886008407b8c35004e397c87c40f782fa01c67f38c30801f004c0be8c3106b630f403a8c2923b203dc0388c450b62003c0ff8c3881ef0344009817d1862002c621835b187a01d46148101015220349138c41186a0d7414f82990296311461987030b62130a038c01302fa30c403a8c2923b2040415582a5187230cc0e482ed1f09004e0be8c310016310c1ad8c3d0466128c009880d244e029c6208c3501a215d41ae829f053215746228c330b62167c70d830280270d6c61e80751852128c0be8c310016310c0568c2b020200840138013037a07240a08c2d187206242bb80f7169602cc6228c3f0b620d640388f8b188209443f88c350eca43e476a8ed9244630da038c577017a224a009c17d186201c461c801303ff0a74787401380260b9403884cb1871004e1ad8c3d00ea30a403091d90202004a038c35b187a01d4614817d186201848ec810105da004e19e833f188a08243768f1d00260eac0b1817d186201d461480610202006c11a86cd00e20b9a009c075185247640808f1d02c6018479787251e5a05f4618835b187a090400981ff075e30bc03b8f4316950cfe19e817d1862002c62180ad18560d6c61e8075185201848ec8101004216c419f8f2f1e3a3cb439281631fce090461a801303fe3e441d78c2f18820f0c76e8b4a867f0d6c61e817d067e30c219ec17d18620d6c61e833d011a30cc1528c45067f16c4439433d867a30d405e817d1862)) (q (ReplayFast.packedGroup 6 0x3f42324895916222527b5c8291efe099a5bcc52306f62de40124f61881a01a42044f5f8be617d454e4f4b8c82436a79ac6910a861b1278fc4730a564632779c1e71de504860d181a1034a048401780cf076e133a3ebc7470f3a0cbc32d87d69e2b076c0d04f0f8d1e0d7c2ab83b69dfb24fc2f889349ddb074c2ac4b5d81e63c9a0abc1a3024200bc0d080cf03b60edc0ab434d869a0a745ae45e38bf6178c8354edf8cce19940aa81229da3146c4b6462785420a9c3134ec580b23e0270dd0c91f89371e1998529223d36ce29087249acf199c40749d18a4a27426b1cfb3230a449c2084d5d93aa18144eb4d398b5202b41b7459b890215447de859b1a72143421a904b21c24262466c8cd13fd0a4e2a8859b0d1e1b140ec8722851f0a4c1478de8967f2cfc4ff4d49a2ca143269cc4810aa2166c34786c516a2349e0ec90489a373ce429f903b0af9345e25d904b215931366268a0e99c715442cd868f2096455a661c6171f79328e331866920cd155e2ab90e49913046c9124c7b823e068a632c3390fb1256633d867512b1310e67c868712c52f4e2398bd3188522be28b88ae9897108c9144149837a0522623c42121ad2e6e33f8b9a89fb145c27e4c4587b646f2621c519225531060469192987f106c8764829883a20a261ec3ef243d30ee20b8d668e1f0c34387482d83a220b2033c1d100cd30e606b9158986f0a7468e44f58d2e13d248cc68f12311976338865c90131aa44044c3580ca409a5d8c2cd1ac529362f28bb089eb19d427a4a43948629642978a4c986703b482d42ef8a120bba618c0551df930be2028046985b070c8b84c2b80a60d8420283969853076486a4be58a121ca25dcc2a50baa09aa313c6610c4d2e7e8cf8e5a96970a9c12448c38b02230a59fc1e711fd1d6629790568b1316042c48758960b1a1485b4b038be62bce76886f895e314bc19c8efa95df17cc89748c391863b9212cc23b04b12bb631a8db295d71a8c6d742d183aa0b4247dc51d11f510e62f6843895d30ea47764ab98cb20bca48ac6870752433a476c67120fd238628d819919110cf6338833c91ab17bc3f348c3916a165a460c47b17723f5a13dc5ef04f522e63dd878d0b321abc85848b79c46328c1378e34916322c4575860515dd22c62fd85fd15d122565768af30bf22bc2446cdb31aba05a4602484b87b60e1c2074847a0721442421c66f0ce228e241fc5f5236520f62ef85d9054a18b241dc57b1ec1207e02b91c68ea31d446238c4a901f0c5c18c82a705cd20366cc8d4302d22f42241c2c509051fa635582c30fd1200624090848fcb105c22647d5882e414a3d0c4bb22691dd623d83df234212823aac5e51a2d052e2c5817d015a454c108805102951d4e0ce81a303b614323a8c099188e34e413b8d488e9f02641378f068e93007401681368e6702f4818473180ae3fd2397c0ed01451cae0298ff48e4b1aac3db47239f861b12387c1dd21b91c3619c89b68e1710a41f24701883e437a377c0b7018207da36ac5cd0e920cb231dc04f214d028602780a08c6f027412f823b18f5185681483b88c2712242438e9e8c1f185c2f0c68f0d850416018826304d20a94082459f87be403229ec59302f9132e5f58e31078a38aa264c1851f7d130e016801b045d10e62228636874b185c361438d8c363fe2012c37b00490d761c684a086b70b1418f813105c50d3e162831f21150d06162831f12290cfe208840d06c20faa19ec525024e41fa182c67713e10c0e04b843321ed0bf66ac8d1102ce3002177c1db0f410b4676c8562854319843348316853334fc2ed428d819a0912130c1cf03e5090684391670bb108d62fa809d0a4e1cda119c5f721b5082612f9186840f1f9419c81932112204a0ffc46b06f6148c248418983c2158a0bec3df0bbd052e04f80bd01e23ba413241438a4a148455c40f79e82103a059c6670cbe0c52038c419039a1dba036c2ab21f901ae0898e8c806b0394120401391c2241419c88ea801f039c80d400b80a63922004c0c90c5a10d42ef4005880a416a001c003000a30c41438295186a311432082b6800b000c0028c39051201aa001c003046a082420b84250846310462280131885000e0018c310016001601a80bd046603dc61b40038016003c614803501aa02fc1048b4b00be09441278c35185e03f407c8c41185a05a40de80090ede3cbc3708f2d20b201b461d800500063c743b1823b09461fc482e8c3c8013003c614803501f230b40de8209169605a4046808b23c60022036c03501aa02fc104806d1695002e0078c29006a035405f82091696017c61c81c9001630d407e80f9188230b40b480b318620bb41278071185d02ce005806b986a08245a5817d0069002e00582091696094c128806b185e083c618406b806a02f41048b4b04a2092c618400b987201ac0058c30814f15dc059400b814e022c615800b04660672053c2e5001e30a40e4803501aa02f41048b4b00be3cbc37f8143014e3f7c61a4143801e30a401a82091696002c11990e3185a3d2c90140a7806a08245a580f9029501ae172800f185230e40e4803501aa02fc1048b4b00be01ac1278251185e30d407e8c4100e300243b78f1d0dc2000c036d05900f230ec1e1855f1879002601a80fd1882003c61480d504122d2c04680091866050c1d28ed51876) (q (ReplayFast.packedGroup 6 0x942cf85f30a4a210c7c681fe920f17a4897459f8c2e0f7c2cf856b043e197c45ac2a307491f0630b8f970d82198432f86910a1e42e486c479f8be217945174721a0ee3e8a2ccc6170a863e8c2e88f970cc21a4486c90b9222510e64d289b30a4a10e401288431f1a26b42f586b10fda1cec3df85eb045209ec5b3859904ba26c42bf817c8cb30f7c2884439936610e4236c5250a4e289221cc9a51f1a210c0128439135a17ac2a881ff8fce1e3c4d181ff134d10e6421802512ca11b44d686591f1a17ac5c885f70f6e1f7c4d184391355196626b84e3134a227c19985eb1f1a1fbc3a2872117320dec32c8a268e4311a432d9163222519667c687e70f1e11ac0ff890720fd11b64da89b3134a26b47c685251a010c1628e912e804b210c0128a351472146c51d8f8d160500961828839004a210c23689a9135a26bc4d58ef311de136c4d385359eae1e7c3de86f88a2f1604161868504763bbc657872088db3e344bf8b0313010c1601289ad1352138c4d788ef0df222d445741298cc6199c16383a51dd64362012c843004a28d451c8a3f0be6146c6844025804a20e442189ad0be626d47c687e70fee3c144d740258f82196401288431f1a04a42f9846d14ae0c1484d446d9f1a06644be4129949e29940cc851708da0fb47c6897d0bd2298430b8f75148e19e434c87f50f1a1e7465083a109fe140c0948535230525f628b846d0fde2e643cd83730a060f348c747c1908625fc4be89830a2e17cc7c687e70fee3c144c04659934a1f04012884312ca26a44d689b30bd6145c2368f8d0fda1fbc3df879b0e8a066447090630a520f345c8889f0bee0ccc835832f087a196483885969453014c7d247c1934a210c3e08a2914aa295c2928a2a94531f042f9884314522bcc5354a2b9f1a2cda514c9b50a2e2f223e0ca5f149e298c53285171f1a19dc2f7912e804b00944d145059f220a8c10f850522bd00964d285c11452210c4d680250f82294452947c186f617c42918cec804b0dec2f885230d12185c1d28b91066607847c8825d05460d1c51580250f721f043a28793065a196c2484025804a15fc51e85d89f2340347c890d89a1328ec5e4cf8d17921f9a51ec2c50a0a19aa483c127120d28de51e8a3699db11b47c68b9895e73e3428b8dbc94a30dec2918920891700b424545058cc238242829010946307743914a2b92fa260468487c10f260e82514ca51145228c45128a2d0a2e28ac2f7884315e529467c68a511f7a210c28c89ad19da28ec579cf8d15e533b628c8fbd06f63e3485083a095ff188c1314a51949e28d452a8a5119da148c57f4fbd8bda17c45314fb7814a454402784a09f6b02948a88051015933c651f8cf114c93ebe00a8c7b21fe00ca2e8c5430cca197c28685d11f453eae3358e81802a3a027d1c5430d813e462c89102846709741194f8d8d5625927c5c3190fc6396a7c2c77907a93e0601e80df2199381e088815a9ac335840ad4ddf8782381a6eec35506f90cd623588ec85eb36446ef85691bb904ee09d81cd05e902e611d80b8846f0b0c11b833505e50cf6236833c9eff105c1d64f7d8cd212827bcc4171dcd02a605480788d3b1a742c44f7382c613b22c4c5251dc9161e2c3858895ff19bc57f4f638bb2177c152916e99470a8c6514e2f8bda450266cc3450ab12fde78e909097872f0c5fb4c6f98de06ac0d48cd898df000c0d38c6e98a7172471748bb812622ea5e1cbc3035a069c6294f4584da31d278ec04b1d6602f488a4625a39200343124f0182263c02601c08b1805141628284331c11202e2b4880a9ccb10941d84e638dfa1d6c1bf4e618cde19c455e49598cf22562566ce850941237656688dc9cb70b147b14e1f88e6273a6acc02f106534463358c7b8912121c0194aed95da3692631c41b0c6a114207ecfab01a203f261bc0cf07c92dfe22d864694ff0c1c33549a18d4a1aac4d04a4b875221c2467c43521791ffe04a87fe9083022c7bc480b882a039c0108fb68da728b453f837915310bf605d80cf08c90bb6296852b14950a7e2928b7e82cb106c467415998c6000a00bcd11002e412c6c4815902ca42420acc01720963624688815902360b8c0b2cc7b0356327a0acc0172096362468881a7035636bc64f81d101da07dc0ac84d902c1005e00b8e31053e05947d38f331bba094c6004017853e02440b28f371bba0b8c8488fa50cc6199c00b80530b5243bc72782ed04523132176c6c30ed21b1214fc1651a22327c14f82e3059240ec78e429f9a22327c01f81651ab2040c7308e3121e603e48998e1f1bfa0bf461b8e4f05da410c37e870310821b4c1a98e5f056a0a7c1db8e651016396a61bc1d3053a30dc1a382c50d220c6217ec1631dba0bf2730cd11193e02246ac80db1cc6084474c8ee11dd60a946fe80cd0506393c73281c905da398478ec1ab1b1139860b28d111ab2040c0d08f451e3a10842138e609cc7327c1378e1e9cc3398c2848e609e8b058c7a282fc82cb34446d78165035a327a0b2cf33180231ec6ee816501de094c718416598f60b8c1648663212236bc79981911a2235640b280a31ec2069c6c4904903b220cc72786c5002531ee028809f01da03ac6d78d11180203bc71880bb017a31ec0d38d8898f706740168251048a37f2063d04918f6031c6228d44916302341428f2e81fb) (ReplayFast.packedGroup 6 0x36f47ef85270a3624d40b7893a844f10640b8416d82da089634b85c282df35141c582e1213d05b633d86a702de05b447981978bd2426a0b6c16d0cf61a643fa816f0bd21d1c353909b18a905b64fd88f902da15243478f750e463bb431f905082df19ec34c89fb11f21fd43a3816f11d63f6c161825f120a0cc40c9819914ca23da0b7c9fb11f213440b6c67b0d321fec3e587fd0e121fcc39e872d0fea1d1c0cb89af233225cc4f18077058604fc198816d034e05ba0cbc67b0b0a08fc11d8cb70b72181c0328d1300ee0e8c1d4825904ae25ac1588225044e09b416181970661344e4b28d131fb123e634b84ed0cf61a9c47c867b0d321fec39686a70bd240244d580771f8626fc6de4fc39a8a088c12b823b13f93f0617084a091f317a447c4f7187121ef25d2c58504760ea42dc49fb8cf62e9434c87f50e8e27ec4b88fc31f820b0c1968331141e0ccc0c9819913de444c2a18db38cc21b124fdcba50cf61a643fa866d1faa27ec6d9897082e305c45df80e31ee140461288e28a01314846de4ab184be18145584ffd9e4644ba47cd14b11f108fe2c28609047d35168478ce11a8a0432451c8a313f5318e2ab90e081d303a46314c438cf2310a787cf0f1a0d05e620c81788b97083c2e5436d88660db23eac0df0fa93f163318fc49cc307640d04e3f88ae10422abc68f0aad32263368e6086170c2c644438588fa0e120cbc08b032d35b63538d6c8e9f10ec904416585160592156c2ad0e9d37960729204801f07040074179838205e22e5c01d1c7d146628c85ca919b0b146f245e5967e179445188cc8bbb34641f380cf211a17727e2c6691f8a444a1cdcf7b00ae0e6a24ec66b1ef6127481e4ff98be631327f7c52713952ade2908ab6881711942054feb8a4a146c4a84fe78a4227ea7ecc2c305ed387e63589cc9ad3279434e89d698cf387c4e64a938a36149c547462b8a42149c549446388c618aa470c4730a6e2382546c527151931567ec89dc94f7146c53d4a818a4a149c5404a838a4a2a0a4aec52112b92536293894c9507149c541462b885e18aa563cca121622b1a5accc6718aa2d646b445598ab21fac2f04d378a4a34da4a5c5210a4e252a543c5250a4e2a1a5bec52516f93f7e292893692a7149429089529fb723fc10488ea9fb325a410489d69fab17cc2f48a089f9f01540194fcd8a4e27027dfc09d1f7d352632f8d489f9311fc2cf4a2f8bd217d45174fc58a86349c3624fc39412097c4b84fc1941208244b84a8d8a362a327dfc12700053ef6242859e9f2319542484535858614d2684c11123e516962d28d089a9319942a18d491f453e261a291e49e4b348409b4f238d561a9c4ba4f058686187c8ba4ef58bea271a777ca470a193b2e5c38529227935162c68d44857302ec15c4e498cbe199c332880f0222056c06681dd1c91118e05e80d108c53ad652a857c9d3f15142be4e918b16247a742c5f513710a6674c82988c3318648bb4e498b1e09140594d95845a0d6a6a5c59f0b1a120a6a2c58f189d34f605f80cf03ed153e34883450a9d34ee018801f045d34de2938a7c8bbb0d442198d18843f087c2ee4d1988f64682659c0bb1965344624e866a9a1312643354d0188f619aa676d083102d32be0c6817b0631313e09a8c4e8e571024395840c98f707bc0364c4f825e00ca618c2cd1f1130a635288a89793044418c4a37976237ca512ca3714491f5e19c8fdb0a5a06643eb8816948b00944db4a35948614b429b8a448db304fc16183390db23bd23a2c3391d121d1451a87d88db31cfc36c8747146b14a489d874b83260d42386c5250a3628d22aac9330e1a259229ac25f0e95145e88b8268852740a41db4025804a170434482930a2e11ec2aa88c109c20c8416284d3212204bc0ad880e8a2f17040128bc9135a134c4b289a7135226bc29a89aa852726b42e08689004a138428b847b0aaa0a4c460815f21d226bc4998d13047608a469b45178b8226b44b28c291352145c4994c298b82134c0124bc98b82137401245558aaa227c0ec83508a2f145c4d74b678aba1c8a28bc66f1f1a145c23989a68e970f3c23981990e96140a282c3a50a0a1b025b0d1890d852cde3dc87cd15612c0e0cc8e9095e70adc6d24acd82662312532c47b22250d76091835d0065298e05e8eb494c31b1c0e981ae94ab02fc06781f0909b21340fb4a53989e34f41398d4a94a313e47b5489b91360fbc1fa8b60949f353469e8253171d153e2a786c4949b03bc0514015802a2b323ffc0150ffd22ee00a88ba949300546884a47802a31ea46ec01511b928f600a8c30947300546144613802a184a181c015060528ae00a8d94871b00541c64a27802a3c92005c0150015260600a90ca92ff0054878406d802a01b24bec0151a75248600a907a9087005479147eb802a407a3b4c0150ed11f0e00a8e488907005424147bd802a3512165c01505951e7e00a90f88e77005482f46d3802a3b2a2cfc0151d3d034e00a80d2806700540194583802a3a12140c7cf0f8d07fe2c88ca8804b26940128ce3135a25940ff85250b3e269c23585f3136226bc2c18a4d06e6097c11486f90f721f0c3e6873b0b9e0a041e687ea8b3f210c4d681ff0a4a167c5138a4906f624822cfc79f08d6210c7c687e717321ef41bd86f90da510e62a191131a3214420ffc9ad0872)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e09d910b1166008c5b18b9706e61dd2577c6af15dd24f649e8a04981b34c45bf4a9f8bea2a7a56fcadf1205295e5388a33079e295a104c13b1436251c10489788d3b2d64574869d12dd301e24f8c06849703441254c09887615923a8c75102ce2d4a5cbc51b13f224ec19c8ed0916722cc4b3421fa17e087c0188b96980f250c4474bff87223dc25f7c171225d2f6e6c6857c92cf24d419c896697ab097c4cb416f871e05ba5e1cd3d1639292e2aa8ae91496250256ccbaf15b236aa5dbc0ff01a52e967128de304e632924c5cac104be262a4cfc7ed16de2e643df91548b231644082c105133d2e7e05e80bf0c592e5e2c88ac295d327ac49c833912d52b9e3528c8094fb17cc53e437187c60dc255ecae715d22af253ec5f514f92d8e2928b589567149428d8ab282e314940b84b599a52277259fc65f15852c5635286ab162a02744c44afd8bbe25d42ec4ae986ea0de454e4ae786ee0de45424a199d062862570c0ad0f863d8a56fc1e714052b661e08dac94ef1ef40828a7695ab19bc5b1421f876e45fc85f80d1043d181e3038bae9587354c2ec4abb8f86354c1204ab788be18aa53dc6210d8d265635486ab132124964ca892494ef199c4cf87bc931b1aa4355898c94e7072c6c5499f87ba177a36ac2c304be181436a433d924e2afc19e8ad892572b0c56f899f12563bcc5714a678bde17cc57349258bde17cc49249958bde17cc570899515763bcc56a440b8122025c05b80c50815065e0cb914c9213169c2e0452d9212243c296890a94cb12e43354a5d893e413a4fdc9fb234d252e02c894a94b72d446548fbc93e7296c4f983c1078a39ba52dce6b180e0f0c7344a3590e2469c1e08c5d000628d40d48cc494870f141e18e3a946b33541e08cd6943b00bc1cc4a1994ea28cc2228a5a836708ac2d381b29423163c2d449fb9786093c5ac49f398120efc60649df9f0a1bd24e2c2172222436a4dcccf514ad24b64dc8bd08fd3245c48e8537125910fe3f4843e937f436c2e049b99bf20f0c6fe40098012176a065cc170196307a4bac2a504c525ce02b8f24912f16141618f1e911f015c1cc4887912e221c4298855111d181e3038dae92bb169c4a5419792ba09440cb495d9c2a314c71a49059c5a38ac1e08bea91f323e448249538d0e2ba24a5cceb0731250e017801f026d24568148ed3196924164828bda85db28d452182ed14b924165ea83bf17ad23e647c83c50786381247ccddf1c1923ae01c8037000523565f783bf17e11fa622487e890f3037c0f5462b973e18ac6be8c0090eb430487a8b90907f443c89a86c48fd3299c53b47559f8e10ec2b1470988822aa2315d0b5077e2fea303c3c51b55178633787548b2f19c43f687bf06f2165c32b8b98887f10fc5394573a31e0fac3948a55172915668df8a7a8697146c55a43378a4e146c4de43058a4e261217bc54f0d22150c7d18847086a0f9c21c802f033908de3488fa282e3146c4e7416d8a4a273209dc16d128608dc09d816d1fbd04ee0b88305046e0bdc0b6813b032a254a182c16d046e0d2c4ae42f782da252c11bc6a70bd236f2103cf7d05c505b609d8607040e065411b816d0a4a275a103c237040e05b409d84df150108de384816d0cf619b434c87f7046e286479188d4846f19ec34c87fb0f961fd409d8607032a05b410384d908ae27946b4897513620dcc2b98e3f1e6e284432385f71229081e303816d0276081c31581950a4a2ada0cacce10329081e303870902da19ec09d816310f227fc7918975058606544eb83050d3217bc3fa8a190e8e1e7411b820713e61f5c7ab8199143a27941978dc718a1081e0b6813b10f2181c33d81950d2e1a643fa874712ea184c1038a1d19c6139211bc67b13ae1a643f9873d046e1fec3e587f50f1a0b0c43b887914221b7c11d8b05143a0bdc1998337217615cc251868f0bc2156436285f701aa14a42dd8f790ec515ce4eb867b0cda27946b4846b06e615cc3f4419582660652384c67b1e123ff2303c16d1faa19ec09d860709be275c2928ffc8c0f05b44ff8fd50cf619b434c87f51e4646ca2b9c57f0b51089e7998bd082db19ec09d816d09aa13643538226866326e41d089bc84b3199c16482c70b520e1c1c78032836708b400a419797fe30142e48be282db05b433d86990fea1a9c0cb85e91c3d065e33d86990ff61f2c3538197036508fe4ef8c6682db05b40b8c4df027505b6353867b02e205b4113c9d1120d06ce4d28ba513a905b609d8133036617a40b641b3a37242744df4195871635141c28fc9094105c633d817113a21a9c0ca41718cf604ec09986a702e206567ea912e82e346e484f8373176e3f9a0b7c3870f7905b6353912e827705b44a1816d11fe05b433d86990ffa1ed438487f30e7a1fd43c687470fee3c8c4ba82370276275c2928127229222bc24989e513e611a40b78f390326081c89d8cfd143905be093852510ee21d4389866d167e27fc0b788d5107e2e5c77c8195044d04ee0b68975058619ec34c87f30e7a04ec2688d0f05ee08ec508413b836619ec34c87f30e7a05b44ba823705863c8c3fa887710ea1ff43da87090fee1a5c3368b3f13fe148441f8b9711aa15cc4e2813b083205c41c5812515f906ce0b68a090cf61a643fa87bb0df228420b7cb3f13fe14840d9416d82da1a9c2f4834b127e) (ReplayFast.packedGroup 6 0x2ec1d2813b18a622d4051845304be38746bf8c8b1c4213e411e43a5930e26644988991133608ec1e78dfa8547170c094868f074a183c30b82a3137d0cae0948ce302521a3c2e18c5309a20c9c45a872902761ab44bc819983ea2b7c6b58da1164a0664194832b18d22b6a394c617137d1c2e0fa8adf1ad606644fb46ad99c62f2a28dc5270a362a42343c6650c2616a2342c22915a906ce1938d048287050c4ab868312bd050e3428687159504a62e081b302520b5416482c70cce198c33485a9071e0e1c3e187bd1da6170c04980c12262144c5b3412983660b5435681b30592199c3348129028616a429a91bb0d7b0d845c641438d7a04ec0a146bd8276199c2d48bff22322152094c1290b851ab635682d503651ab60d98fc50a6a199c59f80ac8c6f46dc5ff80ac8a9b29f434c87f50f1a42c42f985f5151108fe1148996836706cc11f44fd94ba16a211fc23f09c9114e09d8a1a836706cc11f813309d508fe2e081b30c6e04c4099812d08a60b84495823f0b86115c898877512420f5c4ca90170d7a191a11fc1b308a618dc170892b025a04cc0988125236e1fbc056867306e6170c22b854d0eea0f3429484fd047e1abc3568bee847f1a643fa87f30f1a1e5424b823f13aa273477f89a488a706cc31b812d026604c422985351a920b8454e88c9093918de0d9863705c2351427446378366114c29a854309d2045c09a82e114ba2a72229c1b30b16170c2cc854d21b230dc7cb916905c202b211ec09d1521050e0a189db18ce2f7444b41b38b82114c27285c3047a0b8c116822b0366065431b8bf50a6918de66985a70029114e2e0823d05c606cc115822d0b8618dc22b882f14f6114c3858fe488a7114c3944a7b88ae00bc1b08e3f1e663e945ed482f8b4e463a31bc637225a150c30985990a1e14348628b8d005e40ec0ce819101763c9a31bc6370a691c2e7d385a70821114e2c584528c6f137c11586170b161c2c86d802f1046254c7cb80bd019a3a5c79381610af2064211ec23d0b81063e0c789fa8bb3293430886468a9b185c80685d90cbe22d211ec1b3047a20bc2a681b3047a20bc2e18a7b09ca20bc84f8f13031a063c8a882db166a2e3423d91bb005a09a41238947142a25e44e4863714352cd630b87c1210e0bbc4e289fa94f704ec30b90db042e421c7da87c1031a063c16d82ef13f5254e7708f5904c5225e33887b70f8e04ec4a38a15143e32e450d482f8b86166441785c108ae35242a182db0b5218fc6058720905f06347f243e1819a098a11ec5c10b8606cc11e83e10276263c417819513ee276c4a38a1513d225e450189b5143619c444b482f847a06cc2e183e10a6b04ec29a43e18c2e0f8405690db210e0d8453d854d832a139211ec5c3036620bc11e819505b62acc628818d172a14a42a68b3506e6276c4a38a1513d2254c4da4b358b522cd48c74c5188ae185c2c58e97015a421c32382491de21014823872718a108f62e1882f047a14d2417c13b0c2e162c86d8217047a115c16d8e970c8e02b47788727105e411c628c1a113f508f630b908721b6162c61b8f9722d208f257fc2b3143d29ee61b8a7a83672bfc0d94bf58b4e427a57fc093012202dc06081f1064e3302521cc5f0bea17a41d08a8e87c3185c115858b21b6290c1f08afe836713a40d985c094871c2c229c45321b23a5c77041b3864e06cc17148d597ea290c46a4b5189022d42533cf2114f129863488f888e531ca41f58b9501a218745304995857616a2495c12d0262150c8968183124215f42d4840120de468227ec9db09fa27da19ecc8914ce2654559892b141a0cf466d87e697ab0fac3948eb49753199c3de838f0b5122d662b88b50749187e7ba90130a92187c1a381d317292e267658ba895cb41043144ad7a3420f9c63980cf211a143a556caad157e0ea451f4abd957a33c254ecd390b52024c49048c98cc2197c2d491a118921f0a1d2c61718a20e92404ca9b153a2b944cb8ad7119206641e7880891932f5457248ab81f6224a42bc371006517762ee8b891a31215646d8857115621544644c819902240a542c09d1509317662e8cbf000514d64a389c913d225e419b89f70a6a286a654c577205932064e48fbf13b5319e35586a713352d565aa857c98af25dc76786c296c30d1c5b04c558cd645948dd4c53834207640ed86c4986f3bac1518347006230da554c5f50bde2aa21f0c3e10c421762628cfff0d81216642c804f1e82027c20480bf1669305e2ac867718ad1566336912f0d322a0429285590fe92e5e0ac8cde85773dec15d4b3f8cd2198c7b183611f8a0f948b480cf0e4529ee1f2916914f51fae2a787ea92a3027c0778c0c908f10d442346518cda201c89787930ca219dc4a840b3a38602ca1b8ca4706e12a7e2f98a9e820b3a0408280328eeb060c2be470b8c2e1c2c3ba86470cbe3a5486c44538c2e115c2298aff21b2197c1d291a90d812bfe7708eeb019a15747cb470b8eea1c2c59f47ef9d02260433580311d911f163e287ee93033a040198b890bb22bfc2ef414d8d22160c00a8981029a3a6c18b834503412636327898d1b7916de2c085b692a320e424989d4869714941a5492f9e6a153c2a1823706864194423450392a224bc0cc85028a0b185c3478cc30a091dd630b85048dab04ec4b78a151436251c51186d512f1)) (q (ReplayFast.packedGroup 6 0x2a1c34c87f50f1a0324742836f8b1227aa19ecf5d1bad029631b813a804704a4011802d003602941b783e706f63e4c4b78349157a063c5d28abd042e3a54701824d06790dee094802300360f9c1b7802f06f62e0a1f3c5c1004604ec1b78ee301590e6e19382e286df008c00d802f025204bc23f84a1072e0dbc34a866b06f715fc2c58bf30da90dbe094813b0b1634aa19ec393157a38da17acfe91a0909e615b8d0483ff08a46eb418f87262af46f14153a1b6421c13180d122ed032634c87f50ef644bc88586ab07fa2622011c0c902521a540a9818f03fe0e6c011812912de0d2416e8abd1c95008e0948959069240140928023162a0b746eb8279225e08a469b42798d5e1532134cded1b9e093c5f4421b950e2a0c5f68a8083ff04a434a81530192063c0ff8f59067a007c02b868715ad07fe09486950192162c24e80ac831f04d46808e810bb9032606485c0804731347fc894116b2063c011837b1395063e6268ff912822ba45ac8b7d118503260a982e303fe04a41a48695043604ec5f9829f12de03247ac833d048e09a400f8b8d237611a4343837322a204ec4b7899d06920c9c0c7819d0e4e09e45cc898a84f3385c6e6824d1bd5063e0c6818e81930adc0648aff112a38e210dc12905c61a547da858b0cd6170c7ac8ac30c2a142c1a48327031a292c62d41ff82521a5484f8d0108f63dec8dd836f18aa175c4df41538b82054c094869503fe04d44908d110b51054e2e081290d2a07fc0a98f1320e60e440198221138a14d20a9c5c102521a540a981290d2a3c4c83983910066126488b41ff829a14d20a9c14d1eb209a20a6c58b132904a60ff8129029a170c48c815306820c7c26a8f05058a298434888cd1e9a3a648b0880f0436231424090d91616136413c82f508b21caa17ac12903fe0c7c2e1814d09aa0d0448c88cd1e9a3c141628a6122c2054c348880f118a3a6410d90d90902136413c812508d22a6c6448839131e0bd440488ed0fda2ecc55f42f59072263c3284279890220e44c781251eb2284422c8373067e3d2480b84b104f2187c5b789da84f320e44c7865104f20bd41f3427984f229a41f3c5e913fd0cc60c18b94829b170409481ff0b863c141f39115099a05340948691058a0c7c18c817509ca169484f414d899a04a416285c307ce08ac116869103fe0c7c78291151862245409486910b860b140ff831f14c23c1444b9021045a30c41158331063205d40bf84e5063e0b14115822d0d2206540a685a5016e2adc44344cd87ce0b8409481ff063e0b1434885c3239a298478283e7222a30c40ce822d04560cc465784cd0a8610e65ca8438899b07fc0948691058a0c7c2e18f0507ce44546578c3114c206742668f371981133634882c5063e32bc8e6831514c22d54266862287cf04a40ff88c5026613940ff8129118a04cc2e18f050b2609141f3892b1eb1164e09481ff063e0b14462869102ea0c621f3c8c502661a441f3870f0d8634fc2458f0a87cf0c7c1628e5b101e122c6ea4345843624840618244867b24845244331a36e260217fc22d0b5107fe1f381290d2207fc19882ff0446083c88a87e31a7e030c0668f0520261b242a881a1067a0b146a5848302aa3dbc76f42ff82520cc40ff83e70b863c14122874921220bfc80984ec866307fc1f381290d220b148ae821b1a7e1c2a0ffc33105c207fc19885c309da0f9c7ba82dd1fd2190468241ff8b8204a41f381ff19c6263c1988135025e0b148ae85c31a8a2484453862083ff04a41f385c306621a4416281ff19a60d1445085c08a0b17cc3424345858a45742c98c4e8663170449884ed07ce04a42cd833107ce170c7ba8617025224c41a2898f2262227435643318b820f9c0948ce30b8624647828cd912620cc42768f750a92115c30b8b950e760cfa198c93109da04a41f38ce30b8624c466c90910d22404c180850508b61fbc1988c808a0b15240f88b5486631524282869108b615f44928331161924963328c6323a90cc66dc85a908d20dcc794878d0f3a124419889cf12d22c0c4eb433d924a0cf441c898c868b0b146a584830d223b7c0aa81a1068a0c72498c3e7025211e4162915d094216842e048b58aea191a1f3c3e709d122862c58973015920be8db859f01590f9e27583e7025e04a42a7815b09361a4416282dd101d188e35f864687cf0f9c311882f09d108f68db823c905f04a434882c508fe17042e1822b1e0a09144174855931e18864508dbd10a90f9e31186210b810dbe1b791bb033a033c1f348978e52157415a80c512f920be16d8df28fdf1cbc81785d88e5302ec61246238c461702385cdd50d851ab642a88a71b791a3e1d48bd28c4704a416286910cd616842d1907309d10f3e48e83cf1221188633285a9093213a230fc5e91435183e1058bd7049a2fc2229c12d026200ca1d2cb37201d0cae1ba83a9194d0a8e4e48a1b079e27da11ec6230c42034a0ccc051057d04a6094868f03321544362872303b242b20ccc2a30252066426a84d90d1e04ec4ed845312f2251c3388bcb058608f412f85e917962b4c6b6423d8bee450c36141998252338c19585c302521a3c151813b047a187c4bc813b15660c9c62988b5033108f6151813b064e04a43478c53047a1c2c4bc423d854604a42e1891907d204ec193868f1eea404c2a48e1b2222) (ReplayFast.packedGroup 6 0x2ce33680b30fea1a643268adc81671e3405942f981a21d0a169c3a90417082c3078bc6857b19946b342a1896215f2121d15d09d5086e78682d28013090c004420995d215541d4894083df07b40f7838c831f0f7c2b5883d173e10bc7b040b39f221eda02dc49909a234aa011c6970252008c02d80b30b520dcc2e188c5024a04b41ad818f058a086c10482a11ea21fd43c682bd069e3adc26c833310721f6c24b8d5c857b1a5c1b985c3024a0af4294833109c90b4e8238f5520890af67a887f50f1a232c6ae81fa85431a5c094802300b6231405985a906e604940c782d306e6049427a82bc8413008c02d88c506b604b434b8129016616a42e1821b04123a5c15082f9060a0d041a78e990666440486d43058d2e063c27242f9863e1a5c09487750a522b240ba81fb062617dc74c90da8543008c02d8697025202cc2e185a9118a0d6c096821b04123a5c1b98125031e0a84169cdb908d212544ee42bd8d321fd43c688cb13b90a8634b812909ea049418f817509ca1dd4294831b15920c4c1508e9922363fc41a583cd20fa1e343ce8ac7155e2f3455a421b86e6008c0c782c50d2e04a4624849d157619cc464899d04363d4436e836e8437267417c41579cbe191a02dc697057a016c2e180ad0b5216340c78129060a13b471f84570ae6254400d8d1a80b70cbc011818f057a02b434b85a905a6086c7a887f50f1a19d42c68129133a13b45c6903f0ab2290c4538a2f18be0dd4196805b024a32842f48a8e80b716a405681292122055c76f892100b6449c7588f5501090cb60518d310bb10af6011818f057a0d1433a8225065e3d443fa878d06f60e1c34b8129058a0cb21bdc697025226741b98ee30d7a0dbc24091ba86df290c2ac421b8d2e04a410d8aa322150d16011818f057a089434b8129058a0c143498f7b05a60cb6276838f08ae25442d0840d1d6e2f52169c6970252267454382d2860b1a5c27442f9950e2a9c89742bd865a162c34b85c3230a0dcc0c78023058a3d443fa878d060a16441c782091d2e0cbc7488eb71b72068c23482bd02e2124215ec0231b720b1475b8f510fea1c4c0c786971a8e13b4258857d03c63e94778840d0c8e0af44b489cf05f21d44479432f8d2e063c27443058b86162c182432d8b16008c0c782c50d2e04a419684e91d6e264c1a58dbc865b1a5c01186af0b160dcc0c781290d3e1fd43c684e91b7211a424889dc860b312456182cf1c863adc27440b38b1e163418f88c506b604b4229834501650826200863f210d063e0c79073026a04bc0568d450d2e16a449088a7223221542e1418f831e008c1b98acd1a8a0b14182910b066e08242d08eb68413442c7a887fb0ed60822182c18f00462b341b98d45058a0c142d0915c860b3d443fd876b060908262938208860b17d4104c9c31376268c10488f0831f063c6a28697025226745538fef1b790b4e5538dbc831f008c6a2858b058a45740c7425d9d3234120c7c69702523fbc0c7420987520f220c7c697025213d434c818f0d2e04a433687f50e4a25ea0ffc63f1d46421a011c697014a008c09d80ad06e6351409481ff04123d4449b87f31d121fd43c6813b0b160e8412e87db0bee15ac49d425d874204ec5b1849108d2425449d42098d2e02940118d45027602b41b981ff025204ec2c582091ea21fcc74487f50f1a1d1c1d082d30fb617dc2ed856b04ba461c4b642d3874204ec5b18339092225b4234909484133d443fa874702762d643ed85f70bb609748c3896883ff1a5c09489490d2e02940118d45027602b41b981ff0b8e19ec34c87f50ff61fcc3c687cb0e7a04a46a289dd0946149424884970cae196c08481270b8618c410482f30476285a104c9410aaa08ec65b85b922120a5c1d38fd10e0507fe09d858b0d2e04a44ac869d0d321fd43a3878d0f3a07fc3ed88130bee176c2b5908704ba0f34691832d230e196c7f584910a0507fe34b812906de2772052d1b70275008e01180a502520cbc1698f510fe60c145be812904120d2426a832703fd0c1654683051a6e1d144a6432f85a6442c33a86a515de0cbc77e86df0bea2a62197c5f513090b4e1698a9709a22a1a169c97b0d562a7c897823f8cf62522052c0a5004608fc09d82090fb6204c2fb852921b602b47ac895302a63b8c066848106f508fe09d89c5015a04a41a4802309aa0c9c8c2833d0413259c2fa88b2814b04a40528a8712f62524355867b225e063e2fa89ca8193067466040a58046135409d8637015a29741cd4023814a08241f3802301920a7c094896f1ebe26846448cf9115217dc77d852906920a7c6448f5f02522684358874d05820e4c55e818f1caa0b4c68a823f065e06ac0d38ca50e5e36d21f3c2090192029401182c102520ff454a84df07cd0ff6094896f1ebe33e44d083e709be0ff43378a0c87fb1ac477d89790e9a14a4562874b065d0f9e4b78349064e375c1148a0c859f3a547a54209814a0f9c064802307fa04a41a4896f0cce0a7c2d4915108b20b1c12389a10d621d3410486670b520b2416386630cd22b8402682cf067911663388a8516250ff62fa89c887cf008c3338bff0b5103260528129144502962e08023014a04a416482c70cce198c334813b015a3d8c1e6837301920dcc09d869d0fb6204c2fb852921b6054c4a980cd06f7067428740c992b2))) (q (q (ReplayFast.packedGroup 6 0x3ec6fe80d50efe112c07483f51c0225de7e58df6911737bc05e826f12ee3412003c08901f637f46ff8419017a222c25189cf0eae003c02f800717a203d46f783b51bf60fc41e9827704de171c6e2826b1bd1273e48080fb1bfa03543bf844b07e226661da8dfa911737fc0e0808901f637f420c890101aa222c3b78cdd0efe13bc22583ed07e22662445c901097e222a4e0ccef132a37ea4ccceab1bf524064cc80bf120203ec6fe83c517a203d407580f31381273607a80eb138336646f7899b18fd266607d8dfd125a37e41df89991bed26fe6bd8f5b1a8526860bf8d42933f17548be426d86c2233c1cb8de90b4e09b46e2499b84ee06b46e28cef030a3d0a4ccc0eb18fe03cc6cc9185030a257a4cbcfcb1bf126560d48f011af526462ca802481f703ec6cc80f1131f31fc0d68cef131b02ec0d4908d1af526260d48d7a930b05d4703498180ae2bd24bdc163101a05ac25d8d0919dd0ec65e88d991872058c406816b19de381c25184bf076237e24bbcee11bd125c683a8d4292db381c67749678976350a4afc1ad19dd24062af8df691fb36645e8880d02d63eec67746c38d122e447ff86c286471a3419147338b3e008a091ca550e6622ec74e81229007200c4804819903223f211ec62d047a18a24acc5a70725255e3368677145e3d4a154c2a92229254e2978b4f173525362849102912f12641cc42f183ce0bc2001c75100062e5a3ecc8971c9d1d0630483d287633fec1d88e570b6237da31cc5ef0c710bce34082f30e821f624a4ceb306b60212498c3491be924ae16d8022924b0c84492492786722c12492c3251f5924761598a0a9237179c5c349158b160a648b9847b1eb123c65ab8c8d0786324233bc6991ea219dc53648eb82062dc2466c8eb00f1232e3098a2a919302042d48f0d208e191a040cfb10102191a461c5bd025122ce5358a790c0a29c2415c065011e1074797481983ce27f2401c1e7140116768248cc08a3b0c8484841538336054a255c5ef0d0e379c74943ab88d619f428e852f173616746738817103220743c687970f6a20ac255856f008a200c1d58e6291430fd47578218913b02f405d8346912f0f0c72640099d32002414c4895882a0fbc40a48878e4e42323f2c3bf0fc921563ab82ea88471bec3af84a708464204410483d807a01e465d80df1b3d20e60e981d5113d204e15989d890130acc48042b9a1a20a7415c47ff8aee40ec28747ef8a4241523f6cf411469193665a91fb0c991f6e34487228def1bdc88886468f871c9c32090d10f451dd600d8a1c8ed73b6458e4759817a400a3a5cb4b22221e8a3a3c1e713551d168d3869b078621c23a1cc9d16b60f0464d472f974236241e18d868e5732745ad83c3193d1c9602f806517f91c3e6868b750782342a385ca6f19fd1b0686090f50d810d161a28dd88e1310bc316470399323c1c19491388bb319842ec465f9bf2108c6ff432f82463eaa09ac65f0d260b1423c915d026a3c2c197465f858a0b8c115822d065e2372326c4370af918de556898b150a3232195c9dd142e27ac4db8bbb0656272a30fc9b50ce226844038793139231c44f441579ade0eec87a815681ef03dc22e45a589c2137430f868d058a0b8c115822d0b4a0052146c2c50d1a193414682c50c6d0af632f82bc8dbb2b945c846d598ba21c41df869b98de35cc6378c61199118ce6ea8d3f0f45032e0658bce865f19942c6869305960cbc01940cb81960f0c1e28e7288cf1a9434d8bdf0c66119a166c69305991af61ba8c268d5b17bc77a46ab8e4e397c2b245cba246172c122468f8b163d645c185a9005e2aea2e9c927123a244434789288b9b43041da83b906d21432140c2810b99066e4bb85d3033634ba34ecb33166115ae2c5856a8d0b17bc2fe86848d0f17bc342d1290c7119ce297856d215e2be20bec5fd0fb905362c586730d1a37cc3118e9905320534056817d189119ee10782988ce71a340168299176117c62f88a368917091424582e68ab3083c2ac46558a4e4692329c4d300520b1406180270d1a09146f946518d1a05d4327c2c51f15193616286190c6f0b8c26186239be61f8c88a8317019a056a310c4c305c5187e162868d09ce0a36146812f09363c2c6f946198e920a361468dd5179237ca146c317062a0a34703459b8cde0de42cd4159810a449c7aa40038006056413b8cfa8be3351c18c45dd896a3fca166c2cd1f3117663328669146d164e33785eb0b25175e3528f4e8b3b33b45cd45938d0617f42c9459b933e194c32a8bad0b39164e2978ae68b232864571870914e91626842856b02fa446c65981db0ffd15ce09b90908ab334fc88e86468a9b1f8c18c4535819a033c31745238a4629cc69645238386071c6ad45198b2a1a5c2e044cd8ad642142fb891a88e7008c23984cd1381140e36f8970899b008c23986970252283c33a86a51f9a17d489744958c2e3dd21a7c537069d11ce34b812908e6272c2398f510fea1eec37c89c288e7149c2f882290c9d11662518c4286db19941b643fd89c604a21f3c5ed181d0d761c2835c8793017c7c043a78cfe2bc21d0c0e71d590e6e5f08fae86f7070c60140c78126031a1b7c67f0eb10d3e2398518869717f47174345978a0f046ed40b38a460dd405943318f863bba197c155101d0c6e0b19184860b162c2ef861921b5) (ReplayFast.packedGroup 6 0x105c48080d5165a078c057826d02f21dcc3c181b11bee0a4c22581a907da0fc46bd916b1bf50a4e07d8dfd0ace1ca4277828f07e237ec2848988851f02ec0d68829138106c661c86e30eb61b843af8037082e0fd461d81ad089a37740d885ef0669090600380011202035407580ef01da2f440bc826b1bee014c1208d0500f200e4677849f12b9090607d8dfd0002001c6fc80eb01da05e41358df7082e240406a86e10dd21e24149844d08a20fb4120426d894612ec3ea8d428483159c3af805301da36640778def01d603ec6fe841700ca24041478df504da38041208dfb074230aa120c3cd04823d9452283a18b4e3412136c90104da1afc6fd8cb30946099a149c001000e03b46cc80ef1bde03ec6fe8df9082e019448086310c6a38041478fd31be90a3e42d8de484d703b46cc80ef1bde03ac5e880fb1bfa37e420b80651202035405f80bd007a01e437086e90dca1d5c3c4826b0c6218d47008fd30c5237d42e381bf240230f46f485d51bf509ae07d8dfd0ebe30ec25180ed1b3203bc6f7841700ca240406a910d08a237ec2b382ef1af6022c0dd8de5006a22c46fa8e01133e37a20bccd9912f62f42003d0c3000302fc00080071bf20eec006c4bd0525001e05d80bd017e03ec6fe8dff0ad2366439d8c7f01e603e40038dfb001a0fb41fa800f9bee0d844488d04801b001c6fd80bb017a02fc07d8dfd0ad2366439d8c7f011203cc5e8805f01f237bc20c890104ee09bc6e28de9177209ac70085c7051618d40b288450a663f443c3400781f637f42b48d9901f237bc05d80bd017e1cec63f841906b203ec6fe83f11202035405e827704de37146f4826b0b8e0f4c3ab877f05661132000cdff000e37e40008c7f001a366407980f911150036006808900ca03ec6fe8419120203540e08179001e3cbc3bf80af08962f441f683f107ea03d46fd8df71bde01341364179801a03ec6fe8419120205e45e880f51bde0a146f4828f0f061e047968771074237ec1ac83f104ce1c041e884a71af613bc0d28d42874302f42ea827704d63712147c90101f637f406a844b08a20fc431885b31bf505e60e0800d0bee03ec6fe84191202035405f8b2b165a02bc3c187a708960fb41f883f707f20fd46fd8df706c245dc46784ef051e14ec29c867f115102be03781e3120203ec6fe80bb016e3cb43728c3902c620340b588fd19de044470384a30d2612d461d8f7f1bee0d4c02b849f147a15ca006c06501f637f420c890101aa38040068def01f203d46cc8bd1015e37ec1ac83f10896202c3c1878107421dc43a040af9c0200346f780f517a203e46cc8065120203ec6fe80bb015e0e9440887830efe1b941d087a5187218340bc8163101a05ac251896c874b00346f780f91b32070407a8bd101f637f420c890101aa02fc2ff8603114237dc1d087830f4e112c29d83ed09de45da1d0c90101763cb43728e65189630e42518d4302c605ac4b640af97a236640e0808901f637f420c890101aa02ec0078f2f0dc21dfc7968c39089605ac1f68cef0762015c24f90a2801b022403280fb1bfa106448080d5051603a43bf876f00e221040e58df512e235ea000c0071bf201946ff890101f637f407780ed1bde36640008dfb011e0034700828b0c6a0e82006cdfb06b203b46cc80ef1bde03ac5e8806501f637f46ff8419120203542fb800d1bee45441f6844b10161e0414487711bea3e548368d7a801b00f444a83ef0f061e0440582530eba1dc4142837f074a30f2000c0ed1b3207040778def00ca03ec6fe841912020354000844b08a203a41f686311c0216cc6f488b1015e3cb400640af81de37bc1aa8df700a609b2006c90101f637f40778def01d2380420c80d508960fb48b284510c6203b46cc81c101d62f4405f80bb075a128c2538d430b662e7c6f486b318821ea429d84ef1c120f94335802f0d220582000c0ed1b3203ac5e8806501f637f420c890101aa1e0c3bf8f2d12ee003c0008841001a058c4068d7b075a128c74540079bfe001c3d68dfb015e31fc4bbc0eb01de37bc14582851c0237a45dc8d04815f37fc00387ad1bf60d9c05b80af17a203d40798def1b320a2c1428e011bd2175476d8277035a3714677811704223f3a057c2af1bde03e46cc895f0f5a37ec05780fb1bfa106448080d5017e25dc37086e90f4a1e2422583ed07ea3aac4e78df692ef01bc48080bb13fa30e23d6c0fb1bfa106448080bb0f5a1e0c3c086e50ee225dc6f780ef01f203d463f8d9917a206b461c8cef13fb058c40684bf1c0d25de07d8dfd05120a2c6fa8e0112ee0bac27784f91cc235ea3d6c90101f637f406a844b07e20fbc63f8df701de37bc14589fc800f03ec6fe8dff083224040038c7f01d603bc0768bd11bde27fc07487ad1c0237ec7e588951bed27fe5e8805f1b3203ec6fe8419120203543bf80011082058c4068d7b097e3a2a3d6c90101f637f406a844b07da1eb2000c05f0f061dfc372800f000201e23d6ceab120203ec6fe80d508a203a43188e0122ca0ed45a88b9e800f03ec6fe8dff0832240406a80bf0112001c6a1806103961dbc37a877f0f5a112c1f683f507e237dc6fd8eab139f13bc29c84a320b9001e04480fb1bfa37fc20c80d5017e02f405b80071b3203cc9108bd11bde017c4e7884100e235ec83a8df493fb3f2c70049cf9202)) (q (ReplayFast.packedGroup 6 0x2f420adc49f1bee000409ec3f5014231fa020c00b0002010424f813d1fc2117422f8d411bf210bc6ff90790992453c0ad89a705da129c5c88d4302ea13aa0adc4d5123214b209ec041000210a422f404187da123424f813303ea0102095cc391e9231fa020cdf709922f446cc8041229e10ac6b7805d85ae0032020c0df007a002c03c86e10dc61bec3ad8ddd06fa37e41a9801108560ef425184bf0ff2350a005c00b1b32058c0208f9f1bf901060058d9902c600040f8804102c63ecc0058d9903a2350c0208bd102ce3d246774041808237dc0b280cf0abe01046fb813d00ba2f446a1816719de127c0058d9902ca073c6bd810b03a637d40ea8dff025603040ad81b9019e31fc06e8089087a2cb46fc892d094e05cc6fd8361134e42b488385c7186a37a42ea8e010d920a5c35a8a6d1e7e296452085af0b560ba427884f70cb901760208df702c6000402e417387e229420b2c00b1b32058c00081f0827b002c6cc816300023b1a095c00102c601046fb805d17a2002c6cc8d050b4e301c67781671d8e350a020c163000201041e2808517a101060208163001640ac6cc404198fe37bc09e875d025637bc63f8041027b0fd43b9878304ee30fc1378dc51c0237a41088bb9054a09946fd85c7243d01066f78bd107ea0104044800b1b323cb46828253036233bc02a81c903d637e409e84bf02e504f602f8d43027a0594700917f21ea0dac16c84c6827b072c09e8dff096e269a0f5ccef02c637742468136839333bc02f802f020204440898d431af6070c0b28e0122fe37e41aa8417075e377461d837f0d06161c2db88b90f8d06c60058d9902ce350c0d88df9097e019c01783b883630d5461d837f09461654261806682d7019c6a1415b8836106470087691bfd002e0058bd10257058c07a40fb9f6631fa07ac0010109002e0f1816300de05ac4068cef0222002c25f815b019e0eea005c16b19de002c066806f01d7000417082b51a09002e0b58cef02c6078c037880d0016262463f804f0222056c09b849f09a2453c3a3400b80de078c0b58cef101a075c088819c800f127c4b940018176000400580f518fe03ac09580f518fe03ac5e880ef1bde001c6ff800b1b3203ec6fe80d5039206c46f441c9838215a420c8c410e3e07aa0d8c001017a0722095c163058a23f207ac0f519de002c4c68d9881eb002c01bc1ad1b31002e00080bf017602f439d80f918fe04ac6f74007801637dc48080fb01ea084c0d88bd1107a1b9c38f8001006e36640b080d5000e1ca408ac56703d5001e0038c7f01ea366408a8d7b034e33bc0278001001637dc10981b104d6240407d8bd1107a1b843ab8dfd016e13bc1758dfb06ce1ef208ac00b1bee240407d80f5042606c45e8883d0dc21d5c0008dfd0176047c74688330229001e0058df7120203ec07a821303622f4441e86e10eae36640008dfd017606a40038d7b1bf6047c74684ef05d5084e07a89cc82f306147f4400b81ea36640058bd101d6263a0b0c1bf037a37d41858d42800f06b400340af834e35ea005c0f51b3205846a181bd00de06c402f800101f637f406a876d1bf2105c05780ef1bde05e437288b11bd20874109808f011637ec6bd811f0015084e000806f01ea36643b68df9015e03bc6f7805f02c2350c0de80fb1bfa105c06a81b102f21b944588de9006e19a41098df5006a38046518d270e9d05e603780011202035403c8d05007205e2109c06f01ea36643b68df9015e03bc6f780fb1bfa105c0b08d43037a06c402f80371202379438d8d0510f2169c2b380251965058600080370176046c1628160836303d401b80010cce198c05d81631ac22032095c27704de37146f4821304c503d605d80bd017e1cec63f80b70f3e03d46f7411589de085207ac0010cc619a405e8114806f03ec6fe84a301ea37dc095803717a232ec370875f187606c210ac2eb1bf504ae0958037806e06c625b8df8806f03d46fb80eb18fe03ec6fe83f5094630ec3b08771006d04ae25d81631f36203207ac0fb1bfa03d420d8417132e380208ac26f22de37a207ac4a3000203ec6fe812b096e12ec6fc8d43022a03d45e888851daa06c207ac1151bf2000448080d5017a03d40798def1b3206f431282851bd2072610e8262822b058c8c2816300022f440b38cef022a26020d8cc2d1a4e35ea0bcc2d919dd04ae6fa80b7017e02f40bc8d990f3e37bc144812b18fe03cc5e8805f0112128c000890101aa12dc25d8df91a86072431286f502ce1d9c6828cef04ce084c08a897f1bf505e66fa84a3120203540df817917a203d46f78289096e12ec6fc8d43063618920bcc0fb00d637f2095c0fb1bfa03ac0768bd11b3201ae25b826d1bf100de0758c7f01e636640d68cef01760a3c0d484ef00d635ea000c24118fe00040798d9901ea266c6f7400f93220dfa003c99519dd00061208c7f000e37e40008901017e02ec05e80b717a202bc6cc85770f3e003c68280371bee04ac2d38dfb004a14542b084a309de3daa01bcd9901f637f420b8529120203545968355006e30e40b18f9a806f00dc37186e90eb61e241bf844d0fde112a095c3610aee01642d38bab103e009444b83970a2a04ac25d821506b9003e05b80bf000202f40038df9048202bc6cc879f18fe03ec6fe83ed07e20fd40078dfa815f31fc5e880fb1bfa) (ReplayFast.packedGroup 6 0x22470080e91bea0a5c03840e9801600f4677803f01ba01e437487890dca40cc7f98def0b4203a442880250a66243a0f5c00b110a3b5420b8097007a33bc00087d5185a46ac4108d991af637d46ff8303129a1b4c14e83ed1c023e1c6f74037a14a31fc01e8cef00fe00da0e9c43d007a33bc4968c2f00fe00dc63f41c9811200f4677800b0002040c0e58763050622ec01b41b9999e37e20d8c0011fc2350485941739c26350a0b2c03d19de06b43088c7e82b700f40578cee829306b463f4145807a257a09ec4a3094e04ac7458d428257129c4d04113807a33bc075c1ad00bb3ccc63f404199763d9c44a403d807a01046fb849f02890106000804120162f440758c7f01ae022402f803d00ba37f42bd8575085636646ff81c1025637ec20f835707e606a46bd809302261de409e86f48227044c6fd83d109de068a09ec283055e034c9178dee80d701ac31f90f509ae170a035c42b1ade002c0068f7500d504ae02e8dfd007a10ac834406b858a004c498405d807a00048058bd100d6106420a8dff234637ea01ec0010082402c5e88567001637e401e8dfd125a105c071806b1bee127c09583ed08961e0c372805c825701ac6fb80e30082159c005800120b640f463f8361187237ec37483f11e7500f60008041201615ec2ba8d99007a37dc02b8d4f093e31fc0dc903d1dc6312401583310346262201ec0410af636642ba8dff038200048058bd101be37e42b3800b078200f403c80a10dcd01ae0208567001601aa088ce01051637ba087cd4f18fd03ae0008f1a818f0704005878501431c7c43c406b99761ba43c4806b102900d60008035051238043698df480d700041f6813c80bb30e478d8c7e80830104005800101d637dc8058bd100d636640c184e7094601746fe8cbb0dc21d7c37d8c3b1bf212fc6a18c2d04c235ea02ec05d008201ac6cc818309ce128c0758df70002402c5e880a11bf2031c370875f1ff607e432f40c7801604aa050c4e7201610ac2328645001a0b64682405d808201ac6cc818309ce000480580eb1bee05948a78dfd08560172035c001201601ac0758df7008202840878165229e37f48118d6f09b6250a050c0eb1bee00041f680a118fe0fd40638dfc821f002c47781751a8601ac26d89a70002402c5e880df01d637dc088810f134504460058689004a16548ce86c106aa37e2087c0eb1bee128c087835502e5043e251800b0002402c5e880eb1bee00f406f80790dc21d5c0878df9076a37ec08882ed083e20d2088cdf9218637fa087c04109ce002c000900b17a203ac6fb803d01be01e4370875700d6108c6ff8c8f09de20a465e8dfb05de0f6c6bd84530116042c0fe83c8818f00041f683f319621d645138dfa80d703ac6fb804109ca13b475f818502ea36645e88d43021e18c4063806b0a3226d2063c10f00823afc6cc84ed02ea350c0c28bd101be139425180eb1bee002c0008165229e37f421584b70c7e19147f0800d1bfe38046f78427051608e46bd8131018d01ae01e80df0946002c00080790dc21b8c374875f0df61d6c3c487f900220dfc1f6806b1bfa3f846a08df90cbe3fea035c06b102237fa087c0eb1bee0104276818517a200f475f8d9901be05d46a184e509462744092800b022201e437086e30df61d6c0a487f90022043c2e28595233a0e041f6849308ba1e4c6fe87fd1d0e1642088c0eb1bee00040b2914f1d4e37f2075c0eb00820004272815b039204442de8eb8822306c40e4838702b6100402080eb0002139408880570b7a1a842d0846505fa3b4c16382bb211a14420e4c04101d6139444786a105ae3dea0adc1b107da010407584e7030636640ba8d43037a05e45e880df09ca056c6fc8dfd125a105c3ea84a71bfe0724447802506c60d941b08c8f1bf613bc28985891052076c3ab85630efe10ec22684491c0107266fc8dfd082e037c272800b0b7a26cc2d386a11b8a45e437086e50ebe1d5c0e48dfb214a0bbc4c48c7e83930d64415915b10520f4c14185ff09de171c70085ad231106c60bc8bd1008203ac27381831b32037c0ba8d4309ca056c6fc806500ae0dcc4e8812500162cb481e839306a60d846fd808f083a06c46fe892d0faa129c25484a50b7a289424b878b0f3625643508dc5204a00ec8bc82c10dc21b8c32e875f0eae08143f886cd0b0a042c27f83d4836316f422e40eb82b637e4251817917a206c40e4818302ea36646a187d51bfa1d6407541c982f229740d8c11100822f440d88dfd039206e475f8d988373101c0dc8c7e8393015c26d81368373015c0d4895d1af6221c68241b18946056c6fc800b078606c46cc806b0faa37fc6a1856902ea242a0d8c00b02b637e425188851daa015c020800b0002224c6bd8c2d1d7a350a088c1111a86044c6bd81b909460104771877502b637e40d884ed1d7e06146cc8bd10faa37f420381a918fd06c634581b0837301043ba84e50d4206c62d08d2082b701040a2c05706be0e540008f1b238101060208dfd028a0fb40ad4145808237f424f8df702ca1234005814509aa06145e8803d19761b8c3ad8ddd06fa05ce6fc8357133105160208dfd093e37dc0b2848d001600044858f6917a200f465d86e10dc61bec3ad8ddd06fa0e0c6fc801106ae16546fd8025076a468c48784a3097e37fc29981451a85059600083c52016)))) (q (q (q (ReplayFast.packedGroup 6 0x1d943b38ed50dd202a471e40379a8601746fe83ed1bf200dc0308c7e80d715e46a04061806a3664030807f17a1018606b803d19de040c0028dfb083a00d46cc808f001600042bd845d1a8206c46ff81cb01461d8a01bc03700bb0fb40028dfb006a36641f883ef18fe30cc6fb4035828a31fc01a8df700a6000404f403580ba051463f80351bfa15a40028dfb00160104113405d807a33bc0a4815b00d6017401a81c1000a37ec01e8cef00c237e4053882b00de1bfc055914e80c3056c03580051bf600d420f81c1011e02bc25f80711a863b5403080970de101be035803d19de01746fb8045006a07040028dfb0016029c4158f2d0dca01e4133806f17a102be750802f06d21d4a055c3cb027a05ca04bc0df044d01ae00080af094601ac5e881b900df025c01a406b80de02bc251805d00d635bc8a7406b80ba01bc05784a3050600f46fb803503c600040558df908563a8401580d303ae0644035845f070a139a055c00b007a33bc02280ab00f21b8414180051bf6107c0008dc90846350c0588def03ae031c21786430e1208f401240c79c0217fc05189b2815f02ac01e8cef00ba37dc02280051bf6002c0578d43018e2f4406c8df9229e059206cc42b1e55031e0578d43016247c46f740b180020a24142828b1bea37a470080951e8d02be01e8cef1c2602bc0898bd0815f3b5437386ff0e3a02ac01e8cef00ba37dc02280350382002c000806f00f2453c21580a3022a1192051c6450c7e044202ec03d19de06b408740379a9e37f201acdff218600d401b814500ba24b201bc0351bfe430c01e8cef006e03ac8a740379bfe10b42ba800108be00f401b8cee806b37fc01e8cef0002028c01a842d0aea117c01bc407029100d6005803d19de37fc0588bd10072037c03c86e90f121b8437280a3218637e46fe814518fe014c01b8d43037a02bc01a40379bfe028c0a28c7f00a602446fe8037134e430c6fc80051bf610741ac800b007a33bc0588bd10072037c03c86e10ebe0ebc34186e90f121b94032808f00022cac59681df006a06ec0b081bf1af637d408c90c50da60c3c7008f7b0b5600cc0fe86cb020e04247c78476806b02440028dfb083a0d643af83af00ca023c000876f050600d40698def087638042ff80fb089902c607480a38146029e06c80df044e31fa051c0a7085a00146fd90c31bf210741ac80371bee02c405186e3007a33bc0228065011e002c000807917a2036c3768283018e024406980af83b602ba063c001014e10b400280b1081e117a053c0051bf6430c6fc841d06b200dc6fb80b101461e0437180a7075e01940f1808f001637f441e80e707de44345e880c70dda036e0dd81bd137d031e318803d19de01140028dfb050617fc700843b0c5218b42e380250b2a460a058cdf7000a37ec01e8cef0016159c2ba8dfd008203ac5e840a7806e00146fd90c31bf20d6420e87611e5a1e0c05185670aea37f407383ef0895028e3ad8771007a33bc02280051bf600040538dfd085a117c1f680a307a1029e3ad877107de0bac051c37f09de1654012855a806f430c6fc80051bf600f467784a30976099c0538d42800b00dc6cc8005028a31fa002c0a3080637f40028df70016031c05886e11976089a063c205006e366401e8cef015e07ac05184031bfa00146fb83bf082e00dc6cc80e707da00f46778dff0ad2112c0d38783018e35ec7968bd1027a30ea053ced71c25025e09580f4806f00dc63f80970852100c41d40979bfa029c102800b000a37dc04c8bd119761ba43c486e10ebe1b94071805f014e00dc63f80010432036c6a1806702f607e40e8815f003635ec0458097038e07146ff8df508660c0c1a18514812f105c0028df7012e0004797828301a610d470085ff05161f946f780fb87da0afa06dc417014e036c00580051bee02645e88cbb0dc21bec37280e300be00044108dff0aee0bbc1818d7b0506022c0e18f2e81b700f46778101020605aa053c0051bee002c05886e119762f440c580a68163128c0028df70ebe1bec61d8df9096e01c46ff40a781f600de01b80998002486a01bc03709460264044803d19de002c0008bd101ae06ac6bd80a708620d9c25b84bf117637fc6a182830206072c3b1842722fe3802053cbd1094600146fb803d19de002c6fc914f119a1b843af86fb1ff602c432f8e3d12cd00de01e8cef007e022401e8cef001607e46a18103014e37fc0e5803710860a0c1da8df90cbe129c3b180d701b62f446f7818b206d00de0fc8d43014e37fc01e8cef020600146fb800b1bfa00dc102c3b51bf100de1df84170023208425387050ece3fea002c03d19de002c0028c7f00220ed46fc80371bfa03740d681ab1b3235ec03f8bd1125a233437081f91a86108c0538dfe83f3046403340a38002028a0f5c5091e29075e01e8cef03a2075c0578d9883a7224c6bd41659f0601e2074c001208901c601e8cef0016128c25f91b11a8500160008004802342fc0088dfd006f10a4200816510763662008c01117a200dc26a9184802300f467781451b32004401fc1ab1af5004625183611bf2074c06e800b007a33bc01f80790dd21e2420b86e10ebe0eb400881eb1a86075c25d8dff096a01940448097000205ec72980e9086a034c036828300e237d2074cdf9082e002c01e8cef007e037403c86e100ca) (ReplayFast.packedGroup 6 0x449405191b709d22974193838909320b2c2c585a90b7a0c9c0118a1501460044030402f8b7a02c4051858b16ee0eec8db802f0c3618fc2be81ef09d2016c01185a9142a30cc52e83890932035c287850d03f217540638915064e0b2c1108060818f1cac23a8751018d035e2c585a9060a3a64682858b0b520e240118617236e0c9c16580110335016e2d382db0c5500be05880a30b162ddc1dd90870c8e429c2bd805b03fe0f942d4802f05c2068c51a405b8b1602c45bb90db210e2dfc06b8f971d3216f405183bb236e369c02d85a70422215c52382db1196143c34a81190625016e051858b1b4e2e0c26f83511d16436c2d4847b0b7a02c40118a1516ee421c5bf80d71f2e3a6406c839b023e016c030831281b3137c2c585a9093e008c50a90db1d32087402d80110625035e51c88230b52390c1b083510729034e60f841f1835031e04e8910816302c400e82ce8163190486d85bd025246d405880a30b1646dc87980230b5228541b087bd072a1c9c74a8e7509be127c02d802d0022366a058c641210d02be29f857c815715f41508a648147028c2c5867b236e120c115822d092a087c2d382cf01530d2426c80831f5a000405385550026250431580770c7e00f2053d01117f1028e26b84950b16008c2d480a7069225bc4e284d9230a028a053c58b0b520b1475b915d060a3d640a940a3864e0cf204cc4570b4e10440288950812f025c5d58408812f2eac7ee840e80ff10347b0807981de3d5203ac58b0cd2198c1648ae080e30b242cf8ba880df14bc431406b8cfe14bc23586a50ce22dac19a85d7100e2b9c77d81bf01ce1e6420d8297239e12b2033cd591299010e52384cc808308ec000403f8082220401f8041142a010c09482c505ba41cc1c880110b060182001c003120501860228d07230a45444da806104160adc74a8645059e286c4e48979013a097c4784061860e168433540119a0e4614016858f0b861264275866b060e0044322805d841601164f483a9136900468c2915100221ffc8dd857d22d627ea008c1a313f629548158f9d002201145558a67013a183c63b404593ee14dc4f44011808a00440d58c7916ca093c64340119b0600441298ba6808b33a467b824f1701010e8488e4909f900fe01f80418642194c2d2403f85c2169c115822d1102005201ed093180900e62c08504806f13148a340358a863e8c15586c480232e746ba82511aed002e1a080a5110100160ed894d071a421a000c01117a2003c01a8d99000a37ec047803d19de002c00080371bee00e425180431bfe107c01f83c51bfa12fc215857b1a86119408181cb014619143b180e11bdd00fe0218dff007200dc6fb803d19de00445e8800f006a3664005800100e23b543738cbb1b1e37f4070842b0af640046f74039801e0eec01b8df700222f4400780051bf6002c21584371bfa37fc1e28cbb0082269c370852b10a900de00780370946341a01bc03d19de00445e8800f000a37ec00580011f96380401b8dfd00721db425f8dff1a86040c0e58c2305060a2c15a8dee8073341c0074037801e00dc80c8d42806f000400791ad18fe10ac0028dfb1f963804210801117a200d46cc80371bfe15e4022403780222f4406b803d19de072401f4011806a02646cc400f8022003c6fc80351b3200146fd803d19de002c02e8dfd006e3b045e8892d0072038c0b24037806a36640078567006e05dc07a403780ba37f40028dfb1bf210745e8892d006d017601a8d990af600d46cc800f03a200040bd81f2806f00d46cc80051bf600f4677800b0072038c02080791bee1ba43c4844b07da0fc46198c7e8023128c01a8d99001e00f4000806702f6009c08e811b0245003e6fc80351b3200046a1800f0022129c7d08dfe802300dc0028dfb1bf2004437e8771105213bc0218dff09f235ec01a8d99039e0682021c0351b320754000857703ed00460028dfb1bf2350c01b8359083a003c01e8cef02060194047800b0002051c4108c2d23560b946ff8d7b1bea3c9c6e2804300220f4c3b986cf040242e46f440118002024c369800521724532007cd431bf200146fd803d19de002c5e880390022003c0308266801f0044007803d19de2f4401c80371a86040c0028dfb1bf20d6420e8065006a3664047800b125a15ec03a8e01008a37fc0e588211fc61bf438281fd0ee21d9c1e983b30b8e4534304876301c230546f74045806a3664005800100d63aec20380a318fe035c11c81d28023003c5e880371a8600146fd8df9083a00d46cc84a3094e37fc0ea8577002224b41d48ebb0dd63c0c31884ef0d6601d405188291c020bec3bb4011806a36642bb81d5007a33bc01c80051bf637e41ac841d001600446fe80e300f21b84374875f0eae1e248ad882907a601bc22640119bf200d46cc80051bf6002c375805d09de101c4148c7f0ee61b9461c400f807a33bc5e88039006e350c08180051bf637e41ac841d006a36640058df7229e00440228dff094607542bb807f1bfa1bac78184ef10521dcc3ae800e80ff00d46cc81d5000a37ec20e800b1976038c37086e91b921d5c3c48c3d05d64434037c5f909de32b4700405d806a3664000806a806f00f46778d43020600146fd8df9083a00d46cc800b00020fb402e8dfd006e37dc1f98c7f008e453c008806b1bfd01160228ffb00c3)) (q (ReplayFast.packedGroup 6 0x9c31d82dd1601009e2de800500160314007857d09a2030426f86450022000c03f80270046169c35c80f50941009e7898d6f09be285406180d7004e41cc05185a1072212644698099062203aa03fc5bd000a002c2be84d11ade030426f8011018641cc2d0849900fd030e2d3911523161284066819f10e1030606080c301e603e616d907281e70b74061c0c30182137c26880f300461ae47e080f58cc219a423f862281e716f4002800b01860314001857d0182137c268800f0022285406b80a301e6234c8398e8b23163302079c49b01d6392417085a881d71a5487440c58afa18fc5aa86c70d222d2a061c0c10016001426f857d0c8a18fc0018ba309a216f400780c3064e34140628a1501d6126c07986c7104600040cb823b12c103ce2de85a30d2a3b0a075c005001613442de814309be0c9c007801100061284330815d16aa234c05140c58186000c09d40c38182002c002857d0c8a003c06185a90cca231c68240c3845a030426f84d101860b8425082db0bb1030e060800b000a15f432284d10b7a009c50885a9124204bc00a40c189a216f42d38023008b011450a40a3921a1fa42e98916813319ac16590e880ff0c9c3688a7e80f30f3c4944061973218da007c00b000a003c7d8857c801f003c02e863f1d4a2324024866706b60504171405d801600142be400f800616f481b812902b1002e2de81290006002c35585750c8e14d4604400b8022000c007854909ae002c002857509a201740778e6700fe285428d8061054212e428b80791c460b6c13440798006004426b8bf309a215242948d55131619f43388ae680c3136481b405d80061524606805d09b2021202ec5750a920044001800509ae0cb402e8f15005e430c051405d8a92151c001800f0aea191c26b854b0b46169c6e98079027625bc4da84b713e5003e001800f0a923b3402e88b4801f031406088c30ac9002e2de800f018a03040058098804f030c0148245005603141de80b700323acc01188d9117e0b4c44c400b801e030c06080270052000c26b8549048a0184011800b05aa0b6c8e18d9b0149018646c88df0c0a236a007c01100c203ac07980f5001e1bdc14d81350b95003e030801101ea01fc2de80f3142a000c64b84b7001e16c41518e5881eb16f409486ab00c103ce030807f0b7a03ac0088005000604a445980f321823ac416e8a4d1e2a1d12079c4d10a9604a400880ef09b20c9c162869309760d3418e40ef8536172a075c64500c10266094856480ff008c00186971cbe04ec39385a300f304a4241856480c317dc45a4011918616f40088005172a430c22b800300c201e404f8f3300fe3c6c00f838f086604341f580af1d3e13a4011835b069a25bc4f989b480c3004471f838b000a115c5ca800307ae02bc274840d0b42086c1c7836117ca479c8619131004628ac34a831f00ce26d2008c0030131001600885a700c20012074cf0922160caa002c57b0b7a04a42de80eb0c8e001400184df133a03a4323800500222d742d382db01de18aa074c0e9136903be26c90f481d700442d385bd000631b407c86412246066439390071cbe15dc363902b109a06340bd84d906260eec09d8bf3053e187c31b40e988da255a073c0630dad00462de80e7004604a400881ed031615ec0c684d9136a0d345fc81570fb103668118ea901b1039e0118129002225bc18f81832121038e2c285e7050216d206dcbe31c2a094c6e540d986d616a206bc67d0d062b42063cb73181616342d44011a0560042058ca1b13ee27a41a789c8815738d46f082531809017606180c50c5d0046008857b0c8d004609480058006303429a81f08007001422b805d0c8e00440558a29081a17542d3858b070e0e3c1c591b703de16f474b8b7710d613a42c591b70f7a008c6a380b10d2625cc00140b1938a06ca055c011000a162c2d480619f4e38fa02ec011000a162c22b8e971de1004602e858b000a004479b80ef0b520e3c04f401180ba001422b858b1d2e0ad40028457081a0f7c5ca8e3f0022230c6794011800a0e1c2c58457236e004202ec005172a115c2c58e97236e2ddc02e806109b2152c6b18bb680c3001422b864700c2017420683df0b1616a484785bd224a17dc5ca90c316ee33cc2b2904503b6028c4d3870d004629e44dc898281471d1416e8067967a1cac0d4872e80bb00142c580610b520e1c2de84570c8e2e548618e97236e3ccc20285df1d32019c4ba802d0e66017450a4071875227a2033c2a1097245ba030c00508ae44945ca858b236e169c7748e3f231e014404f83dd19e6004603880aa800b004411680110b7a02c4051858b236e16a41c880610c8e00140f784e8800b02c42c58011003a0a642d4804d00c2014c02b801f236e03fc4fd80050af90186008858b0b52014c02b804d003a0a6400d863f21b615ec023c9fb07c20672008c0b10022020c7598ea509be1a3c2d380610b16011c0518b77077636ec07980c7025a1b54033857c818f03cc05d819d030a1b52030c5bd136a02c40088ea5224a0182008c5bd002204a44da80618cee1fdc3368f8d1346016e29385f50fcd00be01189b4802300bc2ba80110162028c2c58b770776016a008c0b1005e15d432385770b1646dc2d480111f6a03fc1c6854504ba0c12008c01109be1a3a008c5bd0162162c2d4802f0aea) (ReplayFast.packedGroup 6 0x3e2a1800f0a2214340e786610e45003e2a1800f00232e44094400f8a8610d4007801101761f6c0944011a25a150c45d806d1b66444a007c543208204a2005c5fb12a5001633986af02f9000e2de8129008a16f4013804701d6003c0088021000600fc0774003801600142be85411d3e01140018c0d00fa191a010c0110006002c19680450b7a009c023800f0b9a001402980c70041014e2d38f1d05b60b844da8ad90e8606b43874047808a002c0138fa90022001400180af207e031c2d184830d71011600580271f5200440028003008a02bc81f864516d2302c06385a3045a120c0544045808e014c00785bd0089014e2de8011001e0a7c0018a1501ae31f40298bf31392288c02e8ac10d7a2b3a02ec58501ae31f4302805f0b6a262c3e386710f6d014e2de8011001e0a7c0018c7d142a29c45198a3f116616142f386710f8a16d2023c00f0b7a26d400785bd142a01c4001800f0b7a011c0088aab001628542e6832d013a320c11d803f12c5011e00180110016003c2de8a150b9a011c552832d013a320c11d8961001e004401fc4df007d011e00785bd142a035c2c286050b6a1f2c40d87c70f9e002c013801100062fcc5c440278016120400785bd0cd20014330864d004e1994243847b002201745c185a900a6000c10d84891eb2015c0238bf306e60a7c2348c7d00c1017600882e11716002c00785bd00c6169c243805d0cd2001424086610c9a01e4049861280f314442ba86d480c7226430940278016004423d85bd090213a43328487004e3d645c18247118a015c2d440278022002c23d80ef0132191c2ba8be10c2500862ba850c801f004401380210d4e000c005813b05ee003c0318b1b1541018e3538b7d225d01760088005000631cc5b9857c804f008c00582e117e90086005802108f6008c2d38fc08043002c008800300420bdc09d40218022000c540899d1b7a003e00180111e11002e0088003004e002c1cf80210046169c0078a9311860cb407480110006230c01080230b46003c09d88ad152636f44538482801f230c35380110042008c2d3800b073e009c007800500060cb403c895700ba018c26c8093199a28d203cc6af182d018e00180210046168c09d82c5045608b446e805d80421a9c46184f5120d008602e85bd0042009c0088003143628542c28605054627dc4ed80b1123613643e889030f1e22ba02ec5bd00222722010c5bd1186288a005c00b000a008402e86450af9017e33e860501c5017602e864708aa35bc06c82d50019017600580050c7e15f2010c00b0022000c010841307d2028c31f8e77198e105473e40218b7a008450a807902c6009c007800b00220014001805f0c8218fc02e8063011e295c03f88d50132032c31588f9018606040c38251050e08ec5c991cf16f502661548f591a7d01fe2d38c491a7e082a031c005001e017c32080110006365c03c81630016159c7208c1b1b7e39e4061809880bf002c002857d0b7a008450a807902c6009c007800b00220014001843d1746191402e807f00be02847208e451c8e023c52b80c300c63a646f8823b052a38b479781810dfe061c6a888eb1a05018e7238e190b92018a050c07f00be0014007864500ba000c5d1800b0c6202846df8dc11b86023c061828b04a609443798d931b3a1eac3f18e991b6e368c35a8c468143000c5d180210b7a002c00880a1054639e2050c07f00062e8c00885bd004201e40b1856701860a8c04cc09904a2382a04cce991c4e0284620407f800a003c3228003174610f401080270b7a00445da8c211836295c03185c917ce3a6403f820a80c72a9456d8ac106ea0f1a02ec0c1176a03945f8402180160014010806300ba18fc32280a30132030607080df1b51028e051841f084e39ea051ce79084239fa04cc0110046018c02e80c50c8a008402f807902c6002c00285670182028c6e08e0f1c8a1f8c73881bf1bca0262060c0110046018c02e80c50042001400580790c7e191400180c1018637040df81bd1cba39c46b2830102750316044808f231632aa060c25101820a5472340c3800a07040e381cd039635c46db8d3502323942060c16304a238b40c381810276340c6a882e5239d028e2b38005002201e40b180230042018c02e863f0c8a028c74c86b923160c7c58040a380be382c6ce8df11c220704145906101331c6c43c40638022000c5c240218022000c5c28005001e2ed40058c1f0382004401185a71822000c31885671836034c04780210c8a19046368199223a30746108be716be226c5eb80dd0522039a010c00b001e034c60d80230b4e304460f8005176a18c42b38bf101ca026460e864707de0aa42278bd70efe018c143802081330044011800f000a2ed403fd18b16be06b41708b7a80f3002c002857d000a16f401384e901321a4c1938dad001e2ff403f8d5702d200440018ba30c8a3964716807904a2008c35c80008133002c01385bd09d201fc6658011000a133c332848500ba184404c812110e1026624e82ff026d01fe03f82d700fe009c2de84e9001e002c0028d470b4615f432282dd17fa376c1298e2c80ff009c2de84e90982002c008800500062d5419681a510e1009e007800b000a13442be8d6f0c8a0304013807f05ba03e42d3820a80ff22240004027801600142be84d11ade030432280111d32))) (q (q (ReplayFast.packedGroup 6 0x19ac52d84b1238a227a03fc01702520c840328071056e424403f809b9e863fa484840998e9604a2040c6a3000101fe68281290d1218cc785849b0e9101c60948321058a1a2411585a30c6617c2032c0170b7d01761598802802f04a43518016808b1a245b3401782521a2402285bd002e10f403288371e6601bc013805d1e86012c79384e109b6061405d807110ea1c8c7eb85070da9017609480650d1201bc0138f33106e005c21e85bd008a1f0c892807f09c2136c1fe818510ea0b8c33482c90c8e1874040809900ba0e4c287833e81333ccc21e86d4810344dc693889e80ff005c21e812900ca3ccc41b8045230a3fa4041808505c6007c05d80bf20920edc36a4027858a0c640bf802680df04a4319874b1e3a007484881850105019609485bd0d12019403f806f0e960202037c06300dd020609486890b7a01943e1808109323394682408180ca01c4682407f82521a242de806509a601fa032c017087a04a4022862b00ca04a434486c10aae12fc1db84d709a6136c4a181f511a623ca032c017087a04a42de80450d1201943608f0f18c6430c25984d709b636e45c8904105ce1f0c30b8d05044607d424689d10c0e228c2f2859a80cb123409485bd0d12019403fc06f0f8601c43a58d0480e304a42de894a80df0b1439888a50a3901960948017087a18ac0224017825216f40228689002e191431f8b9121860194270806f058a01c4264873102ea04c4328890506323d0474c807b855a1d0a038c129002e18fc5c880650d1201bc41384e1218616f4022851d0c9e252c040904b00e2014451a40718a3a252c3f6406f8252019426d80170c7e1e8c2de807100de05d4912830b0c4101c609480170c7e1e8c0328b9103c2209c0c28fb11e661674171406f80ca04a400b863f1722209c0c8874b0c8a01ae1708d0480cb005c094863f172219142de8689224e01b43a580651a0a01ac4a5406d858a018425884bb101d01960948017224e18fc5c887a303c23cf48618645008a1d2c3d0806500da2234609919500ee2ebc5f58b8f17fa23f401e81bd0516039409f842523ae21cc798406d8252449c31f8b91218619142de80451a0a01ac036806f06f223ca037c041124501b6482800104a22fea032c1290e96005c893863f172215d429486450b7a011403288e911ce341403584e713a2238c2a8856d06f23344472406b825218fc5c887a303c216f434484d3118213ca032c1290c7e2e443d0874b224e1a243d181e11e7a430c32285bd008a24fc609837900ca134c27988c11a0901964aa80770079005e094804500ca01ac861806f002d01ae0328129008a235c03582c5002e01b4037c1790c5501b60948689001a1b02035c129172219043a5889f113a01ac0428e3100020944600406b82521a240228065113e1c8c41c81d909b621d431581851e661a6a032c1290b7a1a2400b849f05ae1cc202ec393208a01ec3948c450731002e0fa8bae800b14bc352800507ce00141f685ed088a017430186010ace128c33f852f0a42002c31886b300d6156c42484ef00da079c0f481e500ca06242b18b3b03b6077c19c8b2306f62c7a032c433086e2d0c5a0808f00ca0d644ef406d89461acc2b3806b0ab613bc00283ed0c62212432585ed088a017430186010cfe14bc290800b0ae22ca43d887b30f5e347c16887130ef61e5c7448433086e058c28f8ef718ca2d0c5a0833b00ca0d641ea87730ef21bfc37a806d1e3212b2035c00507da11142b3852f0c6211745a2405d8a5e19fc3ee400b8c621acc2e385fb15ce002c4248755168d002e5a484631689001600280990a4214bc33f86a5001619bc2f5807115ce1ec42fd8bd900ba286c27088fe80bb1484002800b0bd619bc1d3852f0cfe2b9c2fd86a500e21ec45ec887700d6275a005c00500de14844d6844700162822002c07f000a01bc503866f0bd601744f8407f80fe18c435984a30ace0f7c0c78665210a32cc75c8f60800b01bc2908593000a26b2037c07f0c621484297806f088e001400589530ada1ec43ce8f570bee2bdc2b589f080df01bc40b8c85135d01be3ce8f5700fe026c04c85210a5e19fc05088ef17b2079c03787af1d121adc2fb89a90ad626c2050c3390b2a26d427089af134a17f41d5409b8a421a9435d8817103a1ed45ec836f088e23bc0ca89a50bde31aa04cc5210a5e119a03fc9a3000a270a03ec9250996135c6b7890480f317cc2cb40718cde3ee2036c09b03d206d2002c4470cfe14bc002406389c20186190828c80b3149c02c403783be00da02fc03106e1017635488e080b317d41ff405380b22572023c25905c501162de8024807f15ec3b540358d462faa013cf431fd21472010c3210d1a0b1439888a505c5004677287910f7e4512007d12d0a86003c7f28027002204a4344889f208200d4321845b12fa076401040358252137400785431fca227c01386dd006a135c2df84e30d121c8c35182c5029900d60ec865908c1009e2a18429085e1c82010c5430b3210e2007c00f1f8a150c01081170a9e1a44013908d0af6346c1a882dd0c31009e79a82370a86153c896884718f50086094800f0d2200d427184d7004217447e2866b09121a8c6f9911505c50086007892f225a135c27184dd046e1a4400187eb1f8a0bdc0768e3f0d463fd43ba8df3003a18ca008c5430021) (ReplayFast.packedGroup 6 0x182c0fd40398a420794299856e806f0014248847108de3c5a002c0050112023401b887b0bde005c44182b31ea21fd439a827d044608a4011886e806f005c4418037000a021c045808f007221bc0118003045608b4111886d0a4201342f488770b161a7c3fa879d0a02010c434404d800a1a943368089011a1cda01cc5f3000a005c4418f510fea1cd41ce4037800a11cc111885f0cda022c0478089011a08d45c586a50d521a9c5838b17110621a443b83e3129a1f02002c08b011e02240028831006e218400b88830d4a013443d803900ea07d4436852103ce06d438b87110e321f4c3cd86b100e214045938b21161221dc43483df0a163eda026c03710c20014418887f04fe1ce43da885b009a1374436407590fe00dc26e8860807321fc2f985bd10dd00de42d808b0112001441881270a4a06dc38a878f10fe452443284d710da1c1c01b400590fe138c436852109b6219400b8883109e1a94002887b0b7a21cc01c886e80e3023c04685e90b9e19243584063869a156418a4047858a005c3468071051a018c27180af008e014c69d864f0ca20ee40bf904b02a226bc3158f030c7e01d43ac81af222a0c8a03ac3b9012e18ac2018cc0808f1a3414682c5002e23141ad8175030a3fd430a83191cb63a646af8e75013e26bc03d804680e31a3426d84d709a6026c01080750cca15fc15e809902aa12fc825807d0ae64244027812500e218ac736807e80eb0b146dc891f00d6177403a8627063248742b9409989b61a34269802109ae274404d80170cca15fc15e8155097e345c825899300fa15cc848804f0822191403f850514bd01fe3a1834504ee241203ec1f505c23f5c0288cc080eb0b1403585dd0a9901c652f8a3b16f228b2037ccff1a9a059c5f5406b9a8e425a02fccf908b22b42026c44705e1012e19c80b8808b169c452403783ce2efa013c6a50d0900961dc83bb0062092a00bc129004a0ff400b83211f59005e01283fd02521a2426e84d7004e0b1400b86190a39005e01283fd004e005c03885be804f009c01b8055004a0ff4094868909ba005c79285a30b7d00de01283fd004e3fa404c801704f1009e012809907fa005c01382e30b7e199c0518278804f04a4012868919520ff426b883f09ba005c7a188d311de0adc404805300f90096094868900fe0c9401b8185004e005c01282e300de16fc1639045009a02f405d807516c10096094807f064a1a2401b8185004e3ccc02281e309b613847938fb10096014c05b80bd017602fc36187230aba43d402f80250986067436a402797ee009a01bc017006e16fa032cfdd1981011e48291fb099500de01b812900fe0c943448047005a18cc618404780fe00dc6ca8129064a005c15b84db0d121b04162804509c2011c3278053045605d431983152096019435f806b014218ac22e842f227e041436e406b99fe069c6c04065806e04a403f83250d12193c0ba82c5045618cc18a88232096168c33584e100a6365400b82b7008a078c0548b9106da03dc204870b17163162023c12900fe0c9400b8037056e136c34486c1058a298417280a909c2058c28e819d02ea396c18c82bd054e18cc74c85a90916312429e83d90c52458406a8a4f01b602ac14882b31c5a3604212837a806f01140f1812900fe0c94344804700ca01ac164812d03220b8c01b8fec80d704a403580d1019e0d1c2a9406b80fe04a419284db0d1201943608047013201140b1801700d6169c13c406b8b2a0adc682806b0c5602847158e2d006a38c41aa80df233a0fb41fa8b8b192501ae22e82fd1d7203c4205855d1096167a023c07f008e04a4192889f0132005c15c806a808f04a444f804503c601fc192868914620642022c12900fe0c9400b8047004a01142d380b1000209e441b90471b2209346d240b1825201fc1928047004a01142d384db134e3e3400b868909c227443a58e99015e14740588da11b220494235827511d90116094807f064a011c012801709b61a2415b80a11b4a20e40c18d3d0dde298c057806f008a08b402fc12909b61b0c87a80170d12168c465805f16c101be0948325002e0b8c33385a90b7d011e094807f0d12005c02380c100de062c41c817b030620143778a63018603140578722818b04a403f83250d12138400b86bf1cb60264062805305c605bc2df40c592b23412061c12900fe1a2405786c281833f2c3b68b9080df011c054812900fe005c2df83250b4e36440378b3d208e0acc6d2406f81fa3c346d28253175d011e094807f064a136c00b86890b7e1b040618dab15b236b40c2806f077e009c6d780c108ba3ec489f80468187062c5e1862a818302a4094807f064a005c3d18b91113a0ae475c8aed15d502c64098af2815301fc0548129064a005c4d984db0d1216fc36082b7015e279c43e8a13075238b46d680b1030a05d45fe864f04a6376a058c2c5064a1474686822b045a168c32781a7149206946c340af864a05ec0c1864f0a3902a600b812900fe02644a283250082284a050c2b3136501fe03f8fad0141002e0f3800a8143019403f81290e96005c050866701460b5413c40a3a30a3d0c2d440a1825201fc3a58017056e028427380a3002e04a434485a7045608b42d1866b08fa11fc2c18ed3105e2f0436e40a1802e0adc03f81290e960284051c2f505c5028609486890b46)) (q (ReplayFast.packedGroup 6 0x272c0068a0506ea110402c40318a3200c2021c675047d00c6018893e807f17f450a403d8886008201dc379004100d62fa910a806700cc4fb803b001a14940108035002e27e43528078806b00d44f7403b924a1384269803709ba008400b81f50ab6021c6d8919b122500de7a18fe9230a081a01ac035066e00dc4fa8035006e0adc010801713f21a9415986ad137a027422186550d3a00e63088b0e806b00dc15b8033007227d40b889f7056600d201cc037056e00cc00b89f913ea27dc1598035001a19c401389f0806b00842708d451e8623dc03b8034806f00cc2de89f68067001428c80330062256a019c0330c6200ac4e28036806700ac4fa8005127600c415980230446162c010801713f219d433686a50d321fec3fb872d04b601dc47b8033095606540b84037800a00844fa80031276005c4fc8023044600ec7a887fd0f6a1fec39687f50f1a1fdc34b8867237227b44f88033055e0ac48858043007208ec138800104ae0c9c0398195001a00f424880370cae196c106403d9ea21fcc39e87fb0f9619d41e283c11dce16ec2dc86b5157100ee7478254806719b4352805b137900c628c8a070a32005c2818a0e805f06140c58f33198100864d78021002e26da010c021000a24ca010c2e5004208ec01789ad0b7a26cc2fe86390fc21f2465c89b1138a0202017c6f90f721cf449389648057001409d40298c7208cc13d4021936a00144998017136e26bc36f8964803f3c1c03d8f451925006650a823b128d0036002801713aa24dc00689d913ba012c4b4400d802e001e00389db13ba27544b486df000a24da003c5bd000d002616182f2800f274c4ea801713ba1be43dc873d000a24dc4938968800b001c16d800706420014006400780320024003822d0b81001e003820f0552001400480170b8244741228e990b4602f42ed809f116e3d944db4019800a0024006c02f0b81001e00482c5002e001c34982cd062a470c00682e31a961702006c2c5000e1a4c18a83411fd2005c1708e751a09001e0048021000a269c0048017136a26dc00286790d321fcc3ca89ab0cf200045ef88bd0a5e0ccc1898139000e16c425740098d1a0b1400b80090e4e00348488e75062e0c544c280b500d5003615b86450e4e0b1400b806280130014004800d135a1a34162801700320be46af804d045200a40508047136e259437c87b90f9a2ac44d8821f003e1f8c74c82a722c242441568f1118e9007e18c801f000100a60028009135a08a400c868d058a37442a68009000a26b41148dd11a76005c00c8d5f05f20034186901500020aac71a85bf076e011c2d88e2c803f0774128838d00790066004868d000a0b1418b83151d32006451082a900a201548258965003e0284323882d1981007e6c08e15065238a200cc68d058a0c5474c8317000a00244d6904b045235e46e58dd706522592006c017012600a404a80190122470c4298ecd045e1c0a004c00510ba00142de80a1056e002426b84db11de07d43a38da4801316f415b800501422cbc4d9868d1f1a0b1400b85a5001a424430c818502ea138c68282bd13a2002421f8686801b16943468005058a005c116822b0b462924335800d09c6156c1768e32801b001416288ef0c323d0c311811d00dd001e4d78005800e0c84010800706420c7c00284eb09da11e44634007800e0b840158005001a007c31580070e1e3f743a18f9f035a2b62015c005001a007c3158007006200ac3878fdd0e8606ac0d6803311562b62019cd871b0a0f045d04031800a003400f862b000e15ec015819120960192015c2e1000d00862e080030b85007e00b804d000e3d0c78e8d5f02fe0c4a003d09102f2001c00f85c0800f007c0038005001a18ac848868d00421914030806d11a2134c2b9804f00fd008600f8007000a00341a2862b056e00fc4828ad9123a017426e8253232e204a00fc007000a00343159091015a16a4724858d057a20b468b8ad910b2007c2de84d708b9007e01180710b85001e002909102ea001c2e082bd0b51001e002800d058a18ac1ad8f410e8642440ba80170d1a396c18c8d5f1fee3a6403d4005800a001c00f80070042252c27085c08043001400385a7003f05d44624007803e16fc00f85c30b4e168434680070a39007e002801f004216f40018f6c803f007c010c5c106420084269828c803f001416285a70b7a168400182e3061200c43354005858a001400f8321005617042e180230b42000c48182431ee500c624c84ec80570b6c00fc005058a00ac18b90970d1a242400f82e280570014162802b0b82170c4848003104a0b8a015c2bd058a1a3418c8dd50fc60074171849f1e49007e24f84e8800b001434686930b82170c4848003159a1392002ce5b063e0b1418c82a7002e470c0068d5f05f22d3468e8ac9009a148c0c8813300ae1cc40968f7b0b3e00cc73a8e9900d207f400284e30b7a11940334005800a0c7c011800d0e4a058c50a85c3000613942518f07160201ec5298b5322720e8c63a803b02163f8a006c00d06d6007c162802b0062237481481570115003600b808d05f20b1400683bc811b0ee424782c5097e12cc18e83b701a20b9a045c68d0b85022600b8348810f23dc0f389ec80fb00f485f908680f73c1c15682731ba101d6215800d1add01c60018ade809b3c9c4a440438a62) (q (ReplayFast.packedGroup 6 0x22007c007001608c4053833d056e000c005800717f203442de86451a76393c1db80631c99003602c8e4e80170014001800b0b7a0adc00b800f0016001c0068011042e1ae41248247017a007404f801e8023000c0008d0504a2136c2d382091c5638b402c8d6f1c61003e00380170026015c006c003001616f400b82b7002a2faa005c003002e003c270801300ae001c006800b1279003e00b8c4d16b200ec0078ae9001a2744008400f8006005c007805709b6004a007c003002e31340168b59007600340038bfb09b6004c49e8c0703ea079c0938b6c801b000c00c8005001e005c003800d0026015c26e8b590036313401d805317f5006e0018019000a005c006801300ae001c00785bd056e1ae44a08beb00820acc4a240198006138c00280170692000c002800f00323b7426e82d500061a845fc80451c96008402c8e4d00ea393a00cc00f0d7200047a180a6802b0acc27d400f80061374001800d000e001426b8017001e2d64104801300ae2ff4683802507762fec682803b183216f4626400f800e001400b8349001e0b8c334866321d20cf2007c00d000e001400b83490e92091c19e400d89c6000a004cbf91bae094c7144007800e249400140079e66001c7f48083010a080c00d80bb0191001e79980071e4e3acc00e804905c600bc82480cd0e4e098c00f4007800602ec3508185000e0b8c017804d033a00a47f684c2800f41240174003802e00c40038009001a170400a80030045001e00b80190b8200540018017001200b4002805f1dee20743da80070b820054001800f0ade0142011c07900a100362e080150006003200ac017001217040028061056e00540ca8327003201c200ac047013a013c00a8065056e0184007803d0d3a00e48544015856e018400b85c10d4a00ac019400d801200b427540098012013c006800f004619c400b8031000a017401a8681007e30a2004c023001a002400a800313a2005c01886a50ce21edc39f8027000a00d2013c2e500b60154582806a804717d402380230be60052011c0370006005c01380050086008c028805500621f5c01a40238b16008a021c5e9008500de2f7804e804f17bc027800309c9008e011802680671a9c5888fb5008500b600b84d3000a01741a484d500de0c9c01b805717f100ae04e802a804f012c57e8033004e00b489b402187820082031c3c3004101661e2802080af01dc010404d89de0682019c5130065012e1ef8032805312240194023890200ca00cc00500b9003e02b80290a4e012c03180670032003c26f800500de013436c802280af006403184df002e001402e8349004201bc6b18fad00ee2fe2014c01909a2018a007c06300ce003c293802a8047149c01440198a4a0032004c5950b81001e0368017006200840288063000e010c00c8015001214bc01184d50bc20032003c0170062001c2fa804700ae0022003c051002e00c43528021000e005433780090ad2015c02383770ef900662f480068013005c00280350062017402a80190011015e028852900ae14bc4008022800f01cc027801700621a94002802100a200d4031868100b2001c3388c6b0d62201c40b874d11f6008c034852900ae42b40c9805d22760152034c01700d1016600b803100da014402c80798a5e13540114059802e0014028803100da06540998021008e110402c8817006a1a04034c05d1ded0166023809d00c600c4352806d0ef646cc02c83fb06e6427c26a805700d2156c7da8b1880e717bc0288631056e01840108447002e18f43ef863100621a94036806318d61a74006819508b901c61a48e28802b0054506403f802a00fa00cc015003101be00a890280bf005402f406d802a2b7a035c015142901a600a82a280cf005428d4065802a2aa2031c0151779018600a8afe80bb00544b7405b802a34ca02bc0151a49015600a897880a30054501404f802a287a026c015129d012e00a8a8a808f00544e44043802a286a01ac015128d00c600a8a22805700545554029802a261a013c50d0065008e01189e1002e0014574893913c625ac582802b0e7d008e01389e5006216f44f3801713d600a427088f5004224940028077006a008c4dd403580421a9c22185270bc62ce48938afa8053009c0148030804f00c42de89e7006a005c492800513d6008c006816d0ce2009c4f140239272008c6a24035806a1f7c4dd80310b7a279c00b89eb13c60d2c0104035937600c42de89e7002e27ac35285ed0b16149c63587b7001a138447a80a30042249403b8afa806300544f4402b8f761be44f140238046278a014c01713d616f44f389e50bf6005c4f586a5001a19c40b68686802b001400a40238d72010200ac031004608ac116802b014a1a5c0108029138a169c1128003043e005431f86451d4a436c01a832703ea00044828ad91032094403e4035832a1d641314015845a08ac00a802105be04cc7f4862a8053005c34b8043001a1a643fa878d0f3a00a42e18031014a00ac011822d14ee08ac34b80031212052c0198ca1024a42ac08283cd20c613b42728193029e12147bb832e8053005c02180210062003434c87fb0db61fd43bd8735009600ac014800316fa271402380350002013464a40298046088c01580210d5a02cc01489c6809b3d443fb86a50cda016a01ac0351269012e4958030808f) (ReplayFast.packedGroup 2 0x6249400280890016001c5fc8009049200040068e4b00b2003a006c00b0112001c5fc80131c9a0034016800904920042009c00904920004044800b000e2fe4031800f801e393a006cd071ade003472540119d8a0cf2007d01d014d0026044800b000e003c000829b0d72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32236 : (runProg 6 (evenMask 217) (s32236,get4 s32236 0) p32236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h32 h52 h64 h84 h90 h94 h100 h108 h115 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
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
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have good : Claims4 f s32236 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R Z5635 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1951,(R Z6843 u28 28),Z1951,Z1951⟩,⟨Z2833,(R Z7596 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4464 u32 32) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5713,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u121 Z2121 121),Z6963,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z7834,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z4835 u32 32) u96 96),Z387,Z387⟩,⟨Z1373,Z6003,Z1373,Z1373⟩,⟨Z2319,Z7120,Z2319,Z2319⟩,Z3427⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5527 u93 93) u100 100) u115 115),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1736,Z6745,Z1736,Z1736⟩,⟨(R u57 Z2509 57),(R Z7343 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R Z5651 u32 32) u96 96),Z859,Z859⟩,⟨(R u7 Z1993 7),Z6868,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,(R Z7649 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R Z295 u78 78),Z4524,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5746 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6998 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨(R u65 Z431 65),Z4888,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),Z6233,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7153,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3479⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5586 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1767,(R Z6769 u28 28),Z1767,Z1767⟩,⟨(R u116 Z2589 116),(R Z7424 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z5671 u100 100),Z943,Z943⟩,⟨Z2041,Z6896,Z2041,Z2041⟩,⟨(R u116 Z2911 116),Z7712,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4618,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z5784,Z1235,Z1235⟩,⟨(R u108 Z2225 108),(R Z7058 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z512,(R (R (R Z5438 u32 32) u96 96) u115 115),Z512,Z512⟩,⟨Z1579,Z6633,Z1579,Z1579⟩,⟨Z2429,Z7216,Z2429,Z2429⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R (R Z5602 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,Z6794,Z1822,Z1822⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u115 115) 116),Z7471,(R u116 (R (R (R Z2716 u84 84) u100 100) u115 115) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u115 115) 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4431 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5694 u100 100),Z1049,Z1049⟩,⟨(R Z2079 u100 100),Z6927,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4800 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5840,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2284 108),Z7084,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3351⟩,⟨⟨Z545,Z5504,Z545,Z545⟩,⟨(R u65 Z1692 65),Z6725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,Z7267,Z2451,Z2451⟩,Z3644⟩,⟨⟨(R u71 Z751 71),(R (R Z5619 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1909,Z6818,Z1909,Z1909⟩,⟨(R Z2771 u125 125),(R Z7530 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R Z5639 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6849,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2838,Z7609,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4474 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5719,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6970,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z396 1),(R Z4841 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1377,Z6041,Z1377,Z1377⟩,⟨Z2336,Z7127,Z2336,Z2336⟩,Z3437⟩,⟨⟨Z589,(R Z5541 u93 93),Z589,Z589⟩,⟨Z1746,Z6750,Z1746,Z1746⟩,⟨(R u57 Z2522 57),(R Z7357 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3943,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z5655 u100 100),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u71 Z2007 71),Z6884,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u115 115),(R Z7688 u28 28),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z304 7),Z4540,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5750,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,Z7011,Z2209,Z2209⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u14 Z458 14),Z4899,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1461,Z6329,Z1461,Z1461⟩,⟨Z2401,Z7164,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1773,Z6779,Z1773,Z1773⟩,⟨(R (R Z2611 u118 118) u122 122),Z7437,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4322 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5676 u100 100),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z2048,Z6904,Z2048,Z2048⟩,⟨(R u57 Z2935 57),Z7718,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4644,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5800,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2233,Z7063,Z2233,Z2233⟩,(R Z3263 u125 125)⟩,⟨⟨Z518,(R (R Z5442 u32 32) u96 96),Z518,Z518⟩,⟨(R (R Z1601 u93 93) u96 96),Z6705,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2433,Z7227,Z2433,Z2433⟩,Z3594⟩,⟨⟨(R u7 Z722 7),(R (R Z5606 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6801,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2735,Z7496,Z2735,Z2735⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4439 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5699 u100 100) u115 115),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z7769,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4807,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1353,(R Z5864 u115 115),Z1353,Z1353⟩,⟨(R u108 (R Z2292 u100 100) 108),Z7092,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3359⟩,⟨⟨Z551,(R (R (R Z5511 u32 32) u93 93) u96 96),Z551,Z551⟩,⟨(R u65 Z1700 65),Z6731,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z7294,Z2463,Z2463⟩,Z3653⟩,⟨⟨(R u14 Z773 14),(R (R Z5623 u32 32) u96 96),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1921,Z6828,Z1921,Z1921⟩,⟨(R u62 (R u22 Z2781 22) 62),(R Z7568 u28 28),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6856,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2849,Z7617,Z2849,Z2849⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4486 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5730,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u44 44),Z6977,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z415 65),Z4857,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,Z6059,Z1387,Z1387⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7132 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3451⟩,⟨⟨Z593,(R Z5564 u93 93),Z593,Z593⟩,⟨Z1758,Z6756,Z1758,Z1758⟩,⟨(R u121 Z2550 121),(R Z7401 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3999 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5660 u100 100),Z917,Z917⟩,⟨(R u71 Z2016 71),Z6888,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,(R Z7692 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),Z4566,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u22 (R u20 Z1194 20) 22),Z5761,(R u22 (R u20 Z1194 20) 22),(R u22 (R u20 Z1194 20) 22)⟩,⟨(R u108 Z2216 108),Z7042,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u90 Z480 90),(R Z5429 u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1472 u30 30),Z6513,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2409,Z7191,Z2409,Z2409⟩,Z3522⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1790,Z6784,Z1790,Z1790⟩,⟨Z2632,(R Z7450 u28 28),Z2632,Z2632⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4374 u93 93) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z976 20),(R (R Z5682 u100 100) u115 115),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2055,Z6909,Z2055,Z2055⟩,⟨(R u57 Z2940 57),(R Z7741 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),Z5816,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2269 108),(R Z7072 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3323⟩,⟨⟨Z525,Z5465,Z525,Z525⟩,⟨(R Z1605 u93 93),Z6716,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2439,Z7241,Z2439,Z2439⟩,Z3610⟩,⟨⟨(R u71 Z736 71),(R (R Z5610 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1893,(R Z6808 u28 28),Z1893,Z1893⟩,⟨Z2757,(R Z7512 u28 28),Z2757,Z2757⟩,Z3805⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u22 Z1080 22),(R Z5703 u100 100),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u57 Z2093 57),Z6946,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7779,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4827 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1361,Z5871,Z1361,Z1361⟩,⟨Z2299,Z7099,Z2299,Z2299⟩,Z3386⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5515 u32 32) u93 93) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1706,Z6735,Z1706,Z1706⟩,⟨(R Z2478 u64 64),Z7300,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3663⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5627 u32 32) u96 96) u115 115),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1928,Z6832,Z1928,Z1928⟩,⟨(R u62 Z2789 62),Z7581,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z5647 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),Z6862,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,Z7636,Z2854,Z2854⟩⟩,⟨⟨Z247,(R Z4508 u100 100),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5738 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2164 108),(R Z6992 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z6089,Z1391,Z1391⟩,⟨(R u62 Z2356 62),Z7145,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3458⟩,⟨⟨(R u14 Z609 14),(R (R Z5579 u93 93) u115 115),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1762 u100 100),Z6763,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2582 u52 52),(R Z7413 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4014,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z924 20),(R Z5666 u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2022 71),Z6892,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7704,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4602 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5772,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u108 Z2221 108),Z7048,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z493,(R (R Z5434 u32 32) u96 96),Z493,Z493⟩,⟨Z1566,(R Z6549 u28 28),Z1566,Z1566⟩,⟨Z2423,Z7203,Z2423,Z2423⟩,Z3533⟩,⟨⟨Z705,(R (R Z5598 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1815 u100 100) u115 115),Z6788,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R Z2637 u52 52),Z7461,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5686 u100 100),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2072,(R Z6922 u28 28),Z2072,Z2072⟩,⟨(R u57 Z2946 57),(R Z7748 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4704 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1322 90),(R Z5830 u115 115),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2275 108),Z7077,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3333⟩,⟨⟨Z540,Z5480,Z540,Z540⟩,⟨(R u1 Z1672 1),Z6720,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2446,(R Z7252 u28 28),Z2446,Z2446⟩,Z3632⟩,⟨⟨(R u71 Z745 71),(R (R Z5614 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1899,Z6812,Z1899,Z1899⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7523 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨Z163,(R (R Z4456 u32 32) u96 96),Z163,Z163⟩,⟨(R u22 Z1089 22),(R Z5707 u100 100),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u121 Z2112 121),Z6956,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z7820,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4831 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1368,Z5975,Z1368,Z1368⟩,⟨Z2310,Z7106,Z2310,Z2310⟩,Z3413⟩,⟨⟨Z578,(R (R (R Z5519 u32 32) u93 93) u96 96),Z578,Z578⟩,⟨Z1726,Z6740,Z1726,Z1726⟩,⟨Z2489,(R Z7310 u28 28),Z2489,Z2489⟩,Z3670⟩,⟨⟨(R Z809 u96 96),(R (R Z5631 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1940,(R Z6839 u28 28),Z1940,Z1940⟩,⟨Z2826,(R Z7590 u28 28),Z2826,Z2826⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),(R (R Z5636 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1954,(R Z6845 u28 28),Z1954,Z1954⟩,⟨Z2834,Z7597,Z2834,Z2834⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4467 u32 32) u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1129,Z5714,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6964,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4836 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,Z6029,Z1374,Z1374⟩,⟨Z2320,Z7121,Z2320,Z2320⟩,Z3428⟩,⟨⟨(R u108 Z585 108),(R (R Z5530 u93 93) u100 100),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1738,Z6747,Z1738,Z1738⟩,⟨(R u57 Z2512 57),Z7350,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3931,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5652 u32 32) u96 96),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6869,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2866,(R Z7651 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4526,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1169 71),Z5747,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R Z7000 u28 28),Z2189,Z2189⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨Z436,(R Z4889 u115 115),Z436,Z436⟩,⟨Z1430,Z6273,Z1430,Z1430⟩,⟨(R u62 Z2365 62),Z7155,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3500⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1768,Z6771,Z1768,Z1768⟩,⟨(R u116 Z2590 116),Z7427,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,(R Z5672 u100 100),Z954,Z954⟩,⟨Z2042,Z6898,Z2042,Z2042⟩,⟨Z2914,Z7713,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z325 71),Z4619,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5786,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z7059,Z2226,Z2226⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z514,(R (R Z5439 u32 32) u96 96),Z514,Z514⟩,⟨Z1597,Z6653,Z1597,Z1597⟩,⟨Z2430,(R Z7217 u28 28),Z2430,Z2430⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z6795,Z1825,Z1825⟩,⟨(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116),Z7473,(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116),(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4434 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5695 u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2080,Z6932,Z2080,Z2080⟩,⟨(R u121 Z2957 121),(R Z7760 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4803,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5850,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2287 108),(R Z7085 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3352⟩,⟨⟨Z546,Z5508,Z546,Z546⟩,⟨(R u65 Z1694 65),Z6726,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2452,Z7269,Z2452,Z2452⟩,Z3645⟩,⟨⟨Z758,(R (R (R Z5620 u32 32) u96 96) u115 115),Z758,Z758⟩,⟨Z1914,(R Z6819 u28 28),Z1914,Z1914⟩,⟨(R u62 Z2774 62),Z7531,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R Z5640 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1973 u118 118),Z6850,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2842,Z7612,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4477 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5723,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,(R Z6972 u28 28),Z2131,Z2131⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z398 1),(R Z4842 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z6049,Z1379,Z1379⟩,⟨Z2339,(R Z7129 u28 28),Z2339,Z2339⟩,Z3439⟩,⟨⟨(R u108 Z590 108),(R Z5549 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1755,Z6751,Z1755,Z1755⟩,⟨(R u121 Z2538 121),(R Z7359 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3947,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R Z5657 u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2010 71),Z6885,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2875,(R Z7689 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z305 7),Z4548,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z5752,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),Z7016,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z464 u26 26),Z4901,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1464,(R Z6409 u28 28),Z1464,Z1464⟩,⟨Z2402,Z7166,Z2402,Z2402⟩,Z3508⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1779,Z6780,Z1779,Z1779⟩,⟨Z2625,(R Z7445 u28 28),Z2625,Z2625⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4334,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u115 115),(R Z5679 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2052,Z6905,Z2052,Z2052⟩,⟨(R u57 Z2936 57),(R Z7733 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4650,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5809 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,Z7065,Z2234,Z2234⟩,Z3317⟩,⟨⟨Z519,Z5457,Z519,Z519⟩,⟨(R (R Z1602 u93 93) u96 96),Z6713,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2434,(R Z7228 u28 28),Z2434,Z2434⟩,Z3595⟩,⟨⟨(R u7 Z723 7),(R (R Z5607 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6803,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2740,(R Z7502 u28 28),Z2740,Z2740⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4442 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u93 93),(R (R Z5700 u100 100) u115 115),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2086 57),Z6938,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7771,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4813 u32 32) u93 93) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,(R Z5866 u115 115),Z1355,Z1355⟩,⟨(R u108 (R Z2293 u100 100) 108),Z7095,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3382⟩,⟨⟨Z557,(R (R (R Z5512 u32 32) u93 93) u96 96),Z557,Z557⟩,⟨(R u65 Z1701 65),Z6732,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2469,(R Z7297 u28 28),Z2469,Z2469⟩,Z3656⟩,⟨⟨(R Z783 u32 32),(R (R Z5624 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1923,(R Z6829 u28 28),Z1923,Z1923⟩,⟨(R u62 Z2783 62),Z7569,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z6857,Z1977,Z1977⟩,⟨Z2850,Z7622,Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4490 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5734,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u44 44),(R Z6982 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z418 65),Z4868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,Z6065,Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7136 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3452⟩,⟨⟨Z599,(R Z5565 u93 93),Z599,Z599⟩,⟨(R Z1759 u100 100),Z6757,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2551 121),Z7404,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4002 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z919 20),(R Z5661 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2018 71),Z6889,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2881,(R Z7694 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u7 Z316 7),(R Z4570 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u22 (R u20 Z1195 20) 22),Z5766,(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R u108 Z2217 108),(R Z7043 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3211⟩,⟨⟨(R u90 Z482 90),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1553,Z6515,Z1553,Z1553⟩,⟨Z2411,(R Z7192 u28 28),Z2411,Z2411⟩,Z3524⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R (R Z5595 u32 32) u96 96) u100 100),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1791,Z6785,Z1791,Z1791⟩,⟨Z2633,(R Z7452 u28 28),Z2633,Z2633⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4376 u93 93) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R Z5683 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2059,Z6918,Z2059,Z2059⟩,⟨(R u57 Z2942 57),(R Z7743 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4674 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1317 90),Z5821,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2271 108),Z7073,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3326⟩,⟨⟨Z529,Z5466,Z529,Z529⟩,⟨Z1659,Z6717,Z1659,Z1659⟩,⟨Z2441,Z7243,Z2441,Z2441⟩,Z3611⟩,⟨⟨(R u71 Z739 71),(R (R Z5611 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1894,Z6809,Z1894,Z1894⟩,⟨Z2758,Z7515,Z2758,Z2758⟩,Z3806⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u22 Z1082 22),(R Z5704 u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u57 Z2095 57),Z6948,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7800,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4828 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),Z5872,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2304,Z7100,Z2304,Z2304⟩,Z3388⟩,⟨⟨Z573,(R (R (R (R Z5516 u32 32) u93 93) u96 96) u115 115),Z573,Z573⟩,⟨Z1712,Z6737,Z1712,Z1712⟩,⟨(R (R Z2480 u44 44) u64 64),Z7302,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3665⟩,⟨⟨(R Z806 u78 78),(R (R Z5628 u32 32) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1931,Z6833,Z1931,Z1931⟩,⟨(R u62 (R u22 Z2790 22) 62),Z7583,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z5648 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),Z6863,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2855,(R Z7645 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u14 Z262 14),Z4514,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u71 Z1161 71),Z5739,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2166 108),(R Z6993 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z6149,Z1392,Z1392⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7147,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3469⟩,⟨⟨Z625,(R Z5582 u93 93),Z625,Z625⟩,⟨Z1763,Z6764,Z1763,Z1763⟩,⟨(R Z2584 u52 52),Z7415,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z926 20),(R (R Z5667 u100 100) u115 115),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2023 71),Z6893,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7705,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4610,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5776,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u108 Z2222 108),Z7050,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R Z3234 u64 64)⟩,⟨⟨Z499,(R (R Z5435 u32 32) u96 96),Z499,Z499⟩,⟨Z1569,Z6581,Z1569,Z1569⟩,⟨Z2425,Z7204,Z2425,Z2425⟩,Z3534⟩,⟨⟨(R u7 Z707 7),(R (R Z5599 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6790,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R Z2638 u52 52),Z7463,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨Z87,(R (R (R Z4423 u32 32) u96 96) u100 100),Z87,Z87⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5691 u100 100),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2076,Z6923,Z2076,Z2076⟩,⟨(R u57 Z2947 57),(R Z7749 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5833,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2278 108),Z7079,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3335⟩,⟨⟨Z541,Z5482,Z541,Z541⟩,⟨(R u1 Z1674 1),(R Z6721 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2448,(R Z7254 u28 28),Z2448,Z2448⟩,Z3633⟩,⟨⟨(R u71 Z746 71),(R (R Z5615 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1902,Z6813,Z1902,Z1902⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7524 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨Z178,(R (R Z4459 u32 32) u96 96),Z178,Z178⟩,⟨(R (R u22 Z1098 22) u30 30),Z5709,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u121 Z2115 121),Z6959,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z7822,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4832 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,(R Z5989 u28 28),Z1369,Z1369⟩,⟨Z2313,Z7107,Z2313,Z2313⟩,Z3422⟩,⟨⟨(R u108 Z579 108),(R (R (R Z5520 u32 32) u93 93) u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1729,Z6741,Z1729,Z1729⟩,⟨(R u108 Z2498 108),(R Z7322 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3672⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5632 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1948,(R Z6840 u28 28),Z1948,Z1948⟩,⟨Z2827,(R Z7591 u28 28),Z2827,Z2827⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z821 1),(R (R Z5637 u32 32) u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1957,(R Z6847 u28 28),Z1957,Z1957⟩,⟨Z2836,Z7605,Z2836,Z2836⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4470 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),Z5715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6965,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4837 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z6031,Z1375,Z1375⟩,⟨Z2332,Z7122,Z2332,Z2332⟩,Z3430⟩,⟨⟨(R u108 Z587 108),(R Z5536 u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1743,Z6748,Z1743,Z1743⟩,⟨(R u57 Z2518 57),(R Z7354 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 (R u20 Z865 20) 22),(R Z5653 u100 100),(R u22 (R u20 Z865 20) 22),(R u22 (R u20 Z865 20) 22)⟩,⟨(R u7 Z1996 7),Z6873,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2872 u115 115),Z7652,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4530,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1171 71),Z5748,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z7001,Z2204,Z2204⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z440,Z4891,Z440,Z440⟩,⟨(R u90 Z1436 90),(R Z6309 u28 28),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7157,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3501⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5588 u32 32) u96 96) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1770,Z6772,Z1770,Z1770⟩,⟨Z2596,(R Z7434 u28 28),Z2596,Z2596⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5673 u100 100),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2044,Z6900,Z2044,Z2044⟩,⟨(R u116 Z2923 116),Z7715,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4624,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5794,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2228,Z7060,Z2228,Z2228⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z515,(R (R Z5440 u32 32) u96 96),Z515,Z515⟩,⟨Z1598,Z6677,Z1598,Z1598⟩,⟨Z2431,Z7219,Z2431,Z2431⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R (R Z5604 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R Z6796 u28 28),Z1831,Z1831⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7491 u28 28),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4435 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u86 86),(R Z5696 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2081 u100 100),Z6933,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7762 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4805,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z5858,Z1341,Z1341⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7088,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3353⟩,⟨⟨Z547,(R (R (R (R Z5509 u32 32) u93 93) u96 96) u100 100),Z547,Z547⟩,⟨(R u65 Z1695 65),Z6728,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2453,Z7275,Z2453,Z2453⟩,Z3647⟩,⟨⟨(R u14 Z762 14),(R (R Z5621 u32 32) u96 96),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1919,Z6821,Z1919,Z1919⟩,⟨(R u62 Z2777 62),Z7539,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z833,(R (R Z5641 u32 32) u96 96),Z833,Z833⟩,⟨(R (R Z1974 u110 110) u118 118),Z6851,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2843,Z7613,Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4478 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5726,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6975,Z2136,Z2136⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z401 1),(R Z4847 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1384,Z6051,Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7130 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R u108 Z591 108),(R Z5560 u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1756,Z6753,Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z7398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3955 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z910 90),(R (R Z5658 u100 100) u115 115),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2012 71),Z6886,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u115 115),(R Z7690 u28 28),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 Z306 7),Z4554,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5759,Z1182,Z1182⟩,⟨(R Z2212 u44 44),Z7019,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u90 Z469 90),Z4903,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1469 u30 30),(R Z6411 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,(R Z7178 u28 28),Z2404,Z2404⟩,Z3512⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1787,Z6782,Z1787,Z1787⟩,⟨Z2629,(R Z7446 u28 28),Z2629,Z2629⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4342,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z971 20),(R Z5680 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2053,Z6906,Z2053,Z2053⟩,⟨(R u57 Z2938 57),(R Z7734 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4654 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z5810 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,Z7068,Z2235,Z2235⟩,Z3319⟩,⟨⟨Z522,Z5458,Z522,Z522⟩,⟨(R (R Z1603 u93 93) u96 96),Z6714,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2435,(R Z7238 u28 28),Z2435,Z2435⟩,Z3596⟩,⟨⟨(R u7 Z725 7),(R (R Z5608 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z6806,Z1871,Z1871⟩,⟨Z2741,Z7503,Z2741,Z2741⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4443 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1077 22),(R (R Z5701 u100 100) u115 115),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u57 Z2089 57),Z6939,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7773,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4821 u93 93) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5868 u115 115),Z1358,Z1358⟩,⟨(R u108 (R Z2294 u100 100) 108),Z7096,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3384⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z5513 u32 32) u93 93) u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z6733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7298,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3658⟩,⟨⟨Z791,(R (R Z5625 u32 32) u96 96),Z791,Z791⟩,⟨Z1924,Z6830,Z1924,Z1924⟩,⟨(R u62 Z2786 62),Z7577,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z6858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2851,(R Z7633 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4494 u100 100) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5736,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u44 44),Z6983,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R Z3069 u115 115)⟩,⟨⟨(R u65 Z421 65),Z4869,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,Z6067,Z1389,Z1389⟩,⟨(R u62 Z2351 62),Z7137,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3454⟩,⟨⟨(R u14 Z602 14),(R Z5574 u93 93),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1760 u100 100),Z6759,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2560,Z7406,Z2560,Z2560⟩,Z3716⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,⟨(R u20 Z921 20),(R Z5664 u100 100),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2019 71),Z6890,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,(R Z7696 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),Z4590,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5767,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2219 108),Z7045,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3231⟩,⟨⟨(R u90 Z486 90),(R (R Z5432 u32 32) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1564,(R Z6537 u28 28),Z1564,Z1564⟩,⟨Z2412,Z7195,Z2412,Z2412⟩,Z3528⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R (R Z5596 u32 32) u96 96) u100 100),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1813 u100 100),Z6786,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2634 u52 52),Z7453,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4408 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5684 u100 100),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2064,Z6919,Z2064,Z2064⟩,⟨(R u57 Z2943 57),(R Z7745 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z334,Z4686,Z334,Z334⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5825,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2272 108),Z7074,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3327⟩,⟨⟨Z535,(R Z5468 u115 115),Z535,Z535⟩,⟨(R u1 Z1663 1),Z6718,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,(R Z7249 u28 28),Z2443,Z2443⟩,Z3613⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1897,Z6810,Z1897,Z1897⟩,⟨Z2761,Z7517,Z2761,Z2761⟩,Z3822⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4453 u32 32) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u22 Z1083 22),(R Z5705 u100 100),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u57 Z2097 57),(R Z6949 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),Z7809,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4829 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),Z5957,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,Z7102,Z2306,Z2306⟩,Z3390⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5517 u32 32) u93 93) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1723,(R Z6738 u28 28),Z1723,Z1723⟩,⟨(R u108 Z2485 108),Z7307,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3666⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1937,Z6834,Z1937,Z1937⟩,⟨(R u62 (R u22 Z2792 22) 62),(R Z7588 u28 28),(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z5649 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2859,(R Z7646 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z4516,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u71 Z1163 71),Z5741,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z6994 u28 28),Z2171,Z2171⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4881,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z6151,Z1393,Z1393⟩,⟨(R u62 Z2360 62),Z7149,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3471⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5583 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1764 u100 100),Z6765,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2585,Z7416,Z2585,Z2585⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4022,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5669 u100 100),Z932,Z932⟩,⟨Z2030,Z6894,Z2030,Z2030⟩,⟨(R (R Z2904 u52 52) u64 64),Z7707,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4614,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5777,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2223 108),Z7054,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3254⟩,⟨⟨Z500,(R (R Z5436 u32 32) u96 96),Z500,Z500⟩,⟨(R Z1574 u32 32),Z6617,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2426,(R Z7205 u28 28),Z2426,Z2426⟩,Z3572⟩,⟨⟨(R u7 Z710 7),(R (R Z5600 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1817 u115 115),Z6792,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u116 Z2703 116),Z7465,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R (R (R Z4424 u32 32) u96 96) u100 100),Z88,Z88⟩,⟨Z1023,(R Z5692 u100 100),Z1023,Z1023⟩,⟨(R Z2077 u100 100),Z6924,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2948 57),(R Z7751 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4722,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5834,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2280 108),Z7082,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3337⟩,⟨⟨Z543,Z5488,Z543,Z543⟩,⟨(R u1 Z1675 1),Z6723,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2449,(R Z7256 u28 28),Z2449,Z2449⟩,Z3635⟩,⟨⟨(R u71 Z748 71),(R (R Z5616 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1903,Z6815,Z1903,Z1903⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7526 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4460 u32 32) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u22 Z1099 22),Z5711,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u121 Z2117 121),Z6960,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z7824,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4833 u32 32) u96 96) u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,(R Z5991 u28 28),Z1370,Z1370⟩,⟨Z2316,(R Z7108 u28 28),Z2316,Z2316⟩,Z3424⟩,⟨⟨Z580,(R (R Z5524 u93 93) u100 100),Z580,Z580⟩,⟨Z1734,Z6742,Z1734,Z1734⟩,⟨(R (R Z2504 u110 110) u128 128),Z7325,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3675⟩,⟨⟨Z811,(R (R (R Z5633 u32 32) u96 96) u115 115),Z811,Z811⟩,⟨Z1949,(R Z6841 u28 28),Z1949,Z1949⟩,⟨Z2830,(R Z7592 u28 28),Z2830,Z2830⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,Z6848,Z1963,Z1963⟩,⟨Z2837,Z7607,Z2837,Z2837⟩⟩,⟨⟨Z194,(R Z4472 u100 100),Z194,Z194⟩,⟨(R u7 Z1135 7),Z5716,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6968,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z395 1),(R Z4838 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1376,Z6039,Z1376,Z1376⟩,⟨Z2334,Z7123,Z2334,Z2334⟩,Z3434⟩,⟨⟨(R u108 Z588 108),(R Z5540 u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1744,Z6749,Z1744,Z1744⟩,⟨(R u57 Z2521 57),(R Z7355 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 (R u20 Z876 20) 22),(R Z5654 u100 100),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨(R u7 Z1997 7),Z6875,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2873 u115 115),Z7667,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u7 Z302 7),Z4532,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5749,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z7009,Z2207,Z2207⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u14 Z453 14),(R Z4896 u115 115),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6325,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7158,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3503⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1771,Z6776,Z1771,Z1771⟩,⟨(R u116 Z2602 116),Z7436,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5674 u100 100),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2047,Z6903,Z2047,Z2047⟩,⟨(R (R Z2928 u118 118) u128 128),Z7717,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4630 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5795,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2232,Z7061,Z2232,Z2232⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z517,(R (R Z5441 u32 32) u96 96),Z517,Z517⟩,⟨(R (R Z1600 u93 93) u96 96),Z6685,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2432,Z7222,Z2432,Z2432⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R (R Z5605 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6799,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2719,Z7494,Z2719,Z2719⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4437 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5698 u100 100) u115 115),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2082 u100 100),(R Z6936 u28 28),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2962 121),(R Z7767 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4806,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1352,Z5860,Z1352,Z1352⟩,⟨(R u108 (R Z2290 u100 100) 108),Z7090,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3355⟩,⟨⟨Z548,(R (R (R Z5510 u32 32) u93 93) u96 96),Z548,Z548⟩,⟨(R u65 Z1698 65),Z6730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z7293,Z2454,Z2454⟩,Z3651⟩,⟨⟨(R u14 Z771 14),(R (R Z5622 u32 32) u96 96),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1920,Z6822,Z1920,Z1920⟩,⟨(R u62 Z2780 62),Z7547,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z5642 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6853,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2848,Z7615,Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4484 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5728,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z6976,Z2145,Z2145⟩,(R u121 Z3056 121)⟩,⟨⟨(R u1 Z402 1),(R Z4848 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1386,Z6057,Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7131 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u108 Z592 108),(R Z5562 u93 93),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1757,(R Z6754 u28 28),Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z7400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5659 u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2013 71),Z6887,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u115 115),(R Z7691 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 Z314 7),Z4564,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u22 (R u20 Z1183 20) 22),Z5760,(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨(R Z2214 u44 44),Z7040,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u90 Z476 90),(R Z5421 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1470 u30 30),(R Z6493 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,Z7189,Z2407,Z2407⟩,Z3519⟩,⟨⟨(R u14 Z665 14),(R (R (R (R Z5593 u32 32) u96 96) u100 100) u115 115),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1788,(R Z6783 u28 28),Z1788,Z1788⟩,⟨Z2630,(R Z7448 u28 28),Z2630,Z2630⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),(R Z5681 u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2054,(R Z6907 u28 28),Z2054,Z2054⟩,⟨(R u57 Z2939 57),(R Z7736 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4666,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5812,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2241,Z7069,Z2241,Z2241⟩,Z3321⟩,⟨⟨Z523,Z5462,Z523,Z523⟩,⟨(R Z1604 u96 96),Z6715,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2437,Z7240,Z2437,Z2437⟩,Z3606⟩,⟨⟨(R u71 Z733 71),(R (R Z5609 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z6807,Z1879,Z1879⟩,⟨Z2744,Z7511,Z2744,Z2744⟩,Z3803⟩⟩,⟨⟨⟨Z141,(R (R Z4447 u32 32) u96 96),Z141,Z141⟩,⟨(R u22 Z1079 22),(R Z5702 u100 100),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u57 Z2091 57),Z6941,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7777,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4826 u32 32) u96 96) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,Z5869,Z1359,Z1359⟩,⟨Z2295,(R Z7097 u28 28),Z2295,Z2295⟩,Z3385⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z5514 u32 32) u93 93) u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),Z6734,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7299,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3661⟩,⟨⟨Z802,(R (R Z5626 u32 32) u96 96),Z802,Z802⟩,⟨Z1925,Z6831,Z1925,Z1925⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z7578 u28 28),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z6860,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2853,Z7634,Z2853,Z2853⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4500 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5737,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u44 44),Z6984,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3071⟩,⟨⟨(R u65 Z422 65),Z4874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,Z6079,Z1390,Z1390⟩,⟨(R u62 Z2354 62),Z7140,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3455⟩,⟨⟨(R u14 Z605 14),(R Z5575 u93 93),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1761 u100 100),Z6761,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2581 u52 52),Z7412,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z922 20),(R Z5665 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2021 71),(R Z6891 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7697,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4594,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5770,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2220 108),Z7046,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z488 u78 78),(R (R Z5433 u32 32) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1565,(R Z6539 u28 28),Z1565,Z1565⟩,⟨Z2413,Z7202,Z2413,Z2413⟩,Z3531⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z5597 u32 32) u96 96) u100 100),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6787,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R Z2635 u52 52),Z7454,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5685 u100 100),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2070,Z6920,Z2070,Z2070⟩,⟨(R u57 Z2945 57),(R Z7747 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4702 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5826,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2274 108),Z7075,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3328⟩,⟨⟨Z538,Z5479,Z538,Z538⟩,⟨(R u1 Z1666 1),Z6719,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2444,(R Z7250 u28 28),Z2444,Z2444⟩,Z3620⟩,⟨⟨(R u71 Z742 71),(R (R Z5613 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1898,Z6811,Z1898,Z1898⟩,⟨Z2764,(R Z7522 u28 28),Z2764,Z2764⟩,Z3823⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4455 u32 32) u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u22 Z1088 22),(R Z5706 u100 100),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u57 Z2099 57),Z6952,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z7818,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4830 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),Z5959,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,Z7104,Z2308,Z2308⟩,Z3412⟩,⟨⟨Z577,(R (R (R Z5518 u32 32) u93 93) u96 96),Z577,Z577⟩,⟨Z1724,Z6739,Z1724,Z1724⟩,⟨(R u108 Z2487 108),Z7309,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3668⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5630 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1939,Z6836,Z1939,Z1939⟩,⟨Z2825,(R Z7589 u28 28),Z2825,Z2825⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z5650 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2860,(R Z7647 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4518,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1165 71),Z5742,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2177 108),(R Z6996 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4882,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1423 90),Z6213,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u62 Z2362 62),Z7152,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3472⟩,⟨⟨(R Z647 u78 78),(R Z5584 u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1765,Z6766,Z1765,Z1765⟩,⟨(R Z2586 u52 52),Z7418,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4026,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R Z5670 u100 100),Z935,Z935⟩,⟨Z2035,Z6895,Z2035,Z2035⟩,⟨(R u116 Z2910 116),Z7709,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4616,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5781 u115 115),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2224 108),Z7055,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3257⟩,⟨⟨Z503,(R (R Z5437 u32 32) u96 96),Z503,Z503⟩,⟨(R Z1578 u32 32),Z6619,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2428,Z7210,Z2428,Z2428⟩,Z3574⟩,⟨⟨(R u7 Z713 7),(R (R Z5601 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,Z6793,Z1819,Z1819⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u115 115) 116),Z7468,(R u116 (R (R (R Z2715 u84 84) u100 100) u115 115) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u115 115) 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4427 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1032 22),(R (R Z5693 u100 100) u115 115),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2078 u100 100),Z6925,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7753 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4732,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1328 90),Z5835,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2281 108),Z7083,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3339⟩,⟨⟨Z544,(R Z5501 u115 115),Z544,Z544⟩,⟨(R u65 Z1689 65),Z6724,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2450,Z7265,Z2450,Z2450⟩,Z3642⟩,⟨⟨(R u71 Z749 71),(R (R Z5617 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1905,Z6817,Z1905,Z1905⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7528 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4463 u32 32) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z5712 u115 115),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u121 Z2119 121),(R Z6961 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z7831,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z386,(R (R Z4834 u32 32) u96 96),Z386,Z386⟩,⟨Z1372,Z6001,Z1372,Z1372⟩,⟨Z2318,(R Z7118 u28 28),Z2318,Z2318⟩,Z3425⟩,⟨⟨(R u108 Z581 108),(R (R Z5526 u93 93) u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1735,Z6743,Z1735,Z1735⟩,⟨Z2507,(R Z7333 u28 28),Z2507,Z2507⟩,Z3689⟩,⟨⟨(R u1 Z814 1),(R (R Z5634 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1950,(R Z6842 u28 28),Z1950,Z1950⟩,⟨Z2832,(R Z7594 u28 28),Z2832,Z2832⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32236 ok32236)
