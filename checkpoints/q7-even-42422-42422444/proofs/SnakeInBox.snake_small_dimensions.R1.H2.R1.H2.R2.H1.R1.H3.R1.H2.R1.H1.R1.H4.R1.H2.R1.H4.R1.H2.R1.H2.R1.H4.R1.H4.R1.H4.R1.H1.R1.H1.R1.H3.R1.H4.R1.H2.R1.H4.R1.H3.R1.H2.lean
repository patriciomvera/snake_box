import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s20352 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564659515436) (lf 155653) (lf 155653)) (node (lf 12416589989) (lf 7969732107153134878732) (lf 12416589989) (lf 12416589989)) (lf 129207314768067) (lf 2105589)) (node (node (lf 9887652990688889487364) (lf 1117012566570106934) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 828759098526138390) (lf 11879702701) (lf 11879702701)) (lf 103367511432038939215151174) (lf 3195173)) (node (node (lf 810731505810817156) (lf 1053959967663112264) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639129) (lf 891817192172601406) (lf 12416639129) (lf 12416639129)) (lf 15772442787) (lf 3391851)) (node (node (lf 14966579351) (lf 5534689829625983565832) (lf 14966579351) (lf 14966579351)) (lf 12953575609) (lf 16175194319) (lf 16644104312))) (node (node (node (lf 1597579) (lf 131952938975276) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 7674737324360576057356) (lf 129205167038635) (lf 129205167038635)) (lf 5436465227) (lf 16040845503)) (node (node (lf 1695883) (lf 8633941019886220738618) (lf 1695883) (lf 1695883)) (node (lf 3691405331) (lf 7969930271034297679894) (lf 3691405331) (lf 3691405331)) (lf 5973401673) (lf 3375413)) (node (node (lf 48929945346057) (lf 8634103164865969160278) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814629418) (lf 7969930293024530235454) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16040911075) (lf 3408249)) (node (node (lf 12013838499) (lf 8191029983444245594120) (lf 12013838499) (lf 12013838499)) (lf 13624729795) (lf 16175177937) (lf 8633895965198249279512))) (node (node (node (lf 11074084997) (lf 8412679166894570913844) (lf 11074084997) (lf 11074084997)) (node (lf 1351104630041640972) (lf 7231889370199221420052) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 16040714439) (lf 3260675)) (node (node (lf 1187981) (lf 9150611983537613340730) (lf 1187981) (lf 1187981)) (node (lf 101716973740181) (lf 8781623046772594769956) (lf 101716973740181) (lf 101716973740181)) (lf 16644776088) (lf 3375425)) (node (node (lf 1270031589404983306) (lf 128658296356966) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 1581245) (lf 61030076604459) (lf 83571943997464)) (node (node (lf 15369281699) (lf 855785093397463048) (lf 15369281699) (lf 15369281699)) (lf 56630687948871) (lf 2023603) (lf 1053925882802536472))) (node (node (node (lf 40133852274697) (lf 8412580088802280210486) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449600047) (lf 7969930269934786052116) (lf 7449600047) (lf 7449600047)) (lf 14698569875) (lf 3211535)) (node (node (lf 14161207443) (lf 14631305280) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 882806693443436586) (lf 105015777091735) (lf 105015777091735)) (lf 1004422578034032798) (lf 3391829)) (node (node (lf 1548437) (lf 1103500666028621846) (lf 1548437) (lf 1548437)) (lf 12953575599) (lf 1974509) (lf 14362402902)) (node (node (lf 10846928735012479320070) (lf 8191246156226359771144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 48933166964745) (lf 16712130775) (lf 810742495758942252)))) (node (node (node (node (lf 548899) (lf 963864884029227052) (lf 548899) (lf 548899)) (node (lf 1515697) (lf 7969759128750899150860) (lf 1515697) (lf 1515697)) (lf 14027415693) (lf 2007229)) (node (node (lf 11610988677) (lf 131953610063926) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 891813891356016662) (lf 12953460909) (lf 12953460909)) (lf 122610110881943) (lf 3227943)) (node (node (lf 84022336846697872777953286) (lf 15704342600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288703129) (lf 936856486981271620) (lf 106115288703129) (lf 106115288703129)) (lf 195719848542244) (lf 3285391)) (node (node (lf 1253521) (lf 7305577260705321746440) (lf 1253521) (lf 1253521)) (lf 12953559217) (lf 16040943791) (lf 7895981166252251250712))) (node (node (node (lf 7158066364012550996100) (lf 8412535051706494795828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 8781623033578455236620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5302214727) (lf 140753462083774)) (node (node (lf 1433759) (lf 1080966172667084858) (lf 1433759) (lf 1433759)) (node (lf 12148170899) (lf 7969885237237047148570) (lf 12148170899) (lf 12148170899)) (lf 48934106505241) (lf 3522869)) (node (node (lf 10268893333) (lf 9150639020528540401750) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 8781623064364780814404) (lf 105015911276699) (lf 105015911276699)) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 828752500516749320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235375299) (lf 16174948529) (lf 8412553050711841521688))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 7969786154746709934100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 62127843434569) (lf 3514795)) (node (node (lf 1450129) (lf 9150666026733141884986) (lf 1450129) (lf 1450129)) (node (lf 9002857885867424759956) (lf 882806693175001126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122060489244826) (lf 3522881)) (node (node (lf 12550627475) (lf 136355548954736) (lf 12550627475) (lf 12550627475)) (lf 1564735) (lf 131407546245291) (lf 1116976279532273688)) (node (node (lf 12148121765) (lf 936849886690279432) (lf 12148121765) (lf 12148121765)) (lf 127007486173379) (lf 1108019663920054450) (lf 125354526933016))) (node (node (node (lf 684626317392527492) (lf 9150449851752004452406) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452199) (lf 6272631657866327261206) (lf 11745452199) (lf 11745452199)) (lf 679957) (lf 3162391)) (node (node (lf 29138736029715) (lf 128655746220096) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 882806693846089776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181492323) (lf 3408215)) (node (node (lf 4228112411) (lf 1103500667773452336) (lf 4228112411) (lf 4228112411)) (lf 12819325111) (lf 1941677) (lf 1785991)) (node (node (lf 11745419427) (lf 6124985642184786214924) (lf 11745419427) (lf 11745419427)) (lf 48933703852041) (lf 2023607) (lf 8855247897879028072492)))) (node (node (node (node (lf 1204357) (lf 8412679162496524402732) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7969786150348663422988) (lf 1400875) (lf 1400875)) (lf 14027366541) (lf 17249001695)) (node (node (lf 647199) (lf 9150611981338590085174) (lf 647199) (lf 647199)) (node (lf 132503030833297) (lf 999900282413105174) (lf 132503030833297) (lf 132503030833297)) (lf 122609976533143) (lf 3244331)) (node (node (lf 6715326495144419672198) (lf 14631485526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614280857) (lf 972886383511928902) (lf 136901614280857) (lf 136901614280857)) (lf 15906676933) (lf 3441009)) (node (node (lf 105563720712336) (lf 6051207670890045292552) (lf 105563720712336) (lf 105563720712336)) (lf 9445602264933595545776) (lf 1974385) (lf 8633850929201975492632))) (node (node (node (lf 4630585349) (lf 8412553066105004310580) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 6272640663966070390804) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14027448523) (lf 2105537)) (node (node (lf 1187857) (lf 8634040099078023069754) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 7969759141945038684196) (lf 12550824099) (lf 12550824099)) (lf 8120901657) (lf 3359035)) (node (node (lf 12416393365) (lf 15705260138) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844155546) (lf 8781623070961850581072) (lf 855787295844155546) (lf 855787295844155546)) (lf 1974503) (lf 3416479)) (node (node (lf 29140078338053) (lf 7305658325498614562824) (lf 29140078338053) (lf 29140078338053)) (lf 6778560579) (lf 811059) (lf 7896071238244798824472))) (node (node (node (lf 73735) (lf 8486529193584326639668) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1071957876316946452) (lf 3288719403) (lf 3288719403)) (lf 131955422773392) (lf 3211529)) (node (node (lf 1812111379) (lf 1053947873035092032) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 7305766428382346068006) (lf 30239992635415) (lf 30239992635415)) (lf 192420910841886) (lf 3260743)) (node (node (lf 120409073868947) (lf 1103464381204840456) (lf 120409073868947) (lf 120409073868947)) (lf 35738356211759) (lf 1071986469458690218) (lf 1080963973643681803)) (node (node (lf 15369412773) (lf 7305766411889671651336) (lf 15369412773) (lf 15369412773)) (lf 1035945575395639430) (lf 2023543) (lf 136349643374616))) (node (node (node (lf 614411) (lf 1080963973643829302) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 7969732112650693017622) (lf 16040452263) (lf 16040452263)) (lf 565269) (lf 3293463)) (node (node (lf 3556974613) (lf 8634103152771341254720) (lf 3556974613) (lf 3556974613)) (node (lf 9076653868811560468630) (lf 972878686393663536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15504023779) (lf 3391845)) (node (node (lf 1302683) (lf 1103500668712976446) (lf 1302683) (lf 1302683)) (lf 12819292319) (lf 61030076833871) (lf 15301640199)) (node (node (lf 15503646887) (lf 6051207673089068548108) (lf 15503646887) (lf 15503646887)) (lf 12175328513094792527882) (lf 2039929) (lf 8486322023603420708908)))) (node (node (node (node (lf 1335431) (lf 14631141420) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 1071957875780075532) (lf 102816082665643) (lf 102816082665643)) (lf 129756332376204) (lf 17248805055)) (node (node (lf 1433745) (lf 9150666024534118629430) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 7969876227838769135638) (lf 1466419) (lf 1466419)) (lf 9076770979996205891734) (lf 3522861)) (node (node (lf 7896026205551422750854) (lf 128657222615126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622809) (lf 972891881070067792) (lf 16711622809) (lf 16711622809)) (lf 61029808136231) (lf 3391859)) (node (node (lf 2886000675) (lf 7231799291609604079624) (lf 2886000675) (lf 2886000675)) (lf 13356277955) (lf 202317723467824) (lf 98966247473176))) (node (node (node (lf 4630683653) (lf 12080185396) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 7305658332095684329492) (lf 24741897609229) (lf 24741897609229)) (lf 13893198023) (lf 3162371)) (node (node (lf 3288473609) (lf 128655343566906) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856932) (lf 7305766427282834440228) (lf 169328347856932) (lf 169328347856932)) (lf 14564376728) (lf 3522875)) (node (node (lf 14564139161) (lf 126459138850916) (lf 14564139161) (lf 14564139161)) (lf 12685107373) (lf 2040037) (lf 117656804573195)) (node (node (lf 10773348927599370608674) (lf 7969759126551875895304) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 125357547602052) (lf 2007251) (lf 8633941001194523066392))) (node (node (node (lf 1122439) (lf 8633913996089433210934) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 8781532965983954173972) (lf 3154468903) (lf 3154468903)) (lf 14698602707) (lf 3195149)) (node (node (lf 12013707411) (lf 8486466149786613104704) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 7674737338654227218470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14967070927) (lf 3162443)) (node (node (lf 1548443) (lf 1103489670777962516) (lf 1548443) (lf 1548443)) (lf 12953575611) (lf 15906726117) (lf 14630838344)) (node (node (lf 125906229436549) (lf 7969876220142187741192) (lf 125906229436549) (lf 125906229436549)) (lf 48933166964805) (lf 7986798679) (lf 8634112137980363456536))) (node (node (node (lf 1663115) (lf 8634040096878999814198) (lf 1663115) (lf 1663115)) (node (lf 62126769446929) (lf 7969741119849947774998) (lf 62126769446929) (lf 62126769446929)) (lf 52232775720983) (lf 3244315)) (node (node (lf 10268876933) (lf 9150639008433912496192) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297269) (lf 7674737344151785357360) (lf 136901614297269) (lf 136901614297269)) (lf 15772475619) (lf 3359079)) (node (node (lf 10671579287) (lf 5534653800828964536328) (lf 10671579287) (lf 10671579287)) (lf 21475369022) (lf 16175194347) (lf 15436144742)) (node (node (lf 1368229) (lf 7305586270103599759372) (lf 1368229) (lf 1368229)) (lf 14698504387) (lf 25233924184) (lf 837764093523214380))))) (node (node (node (node (node (lf 286725) (lf 8486367059599694495788) (lf 286725) (lf 286725)) (node (lf 1450149) (lf 828753600296828940) (lf 1450149) (lf 1450149)) (lf 8634058124478159274122) (lf 2105581)) (node (node (lf 1206988890263601156) (lf 125356540198966) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 106114751783085) (lf 7305703369191469744150) (lf 106114751783085) (lf 106114751783085)) (lf 103367511432038939215151126) (lf 3227941)) (node (node (lf 47830433718291) (lf 1785928) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711622839) (lf 936853188446388286) (lf 16711622839) (lf 16711622839)) (lf 8634112179769926238370) (lf 3441003)) (node (node (lf 14966841503) (lf 6124985639985762959368) (lf 14966841503) (lf 14966841503)) (lf 12953575601) (lf 16175194287) (lf 16644137080))) (node (node (node (lf 1335443) (lf 136350985551916) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 7969885229540465754124) (lf 102816082649251) (lf 102816082649251)) (lf 5436465223) (lf 140753999085790)) (node (node (lf 1302663) (lf 12482838586) (lf 1302663) (lf 1302663)) (node (lf 12282405043) (lf 8781623039076013375510) (lf 12282405043) (lf 12282405043)) (lf 8120901719) (lf 3391797)) (node (node (lf 48929945329673) (lf 9150611998930776129622) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414164371814629402) (lf 7674737355146901635140) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16577847527) (lf 3424633)) (node (node (lf 11476983971) (lf 828747002958528520) (lf 11476983971) (lf 11476983971)) (lf 14161600707) (lf 16175177905) (lf 8855256894083166552088))) (node (node (node (lf 13221568645) (lf 8855401024664405458996) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 7969759133148945661972) (lf 97318390292645) (lf 97318390292645)) (lf 16040845519) (lf 3318163)) (node (node (lf 11879456909) (lf 8634112156672061128762) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 7969759143044550311974) (lf 99517816152213) (lf 99517816152213)) (lf 122610245066955) (lf 3408193)) (node (node (lf 10404224882845061103626) (lf 136354877866086) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 12685058221) (lf 1630363545429098570) (lf 963853892201398296)) (node (node (lf 99517413499043) (lf 882806691161735176) (lf 99517413499043) (lf 99517413499043)) (lf 98530627489893313900199942) (lf 1859795) (lf 117657945423896))) (node (node (node (lf 9739988966106397196292) (lf 8486367065097252634678) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 8781623037976501747732) (lf 11879702699) (lf 11879702699)) (lf 981902380672499858) (lf 3244303)) (node (node (lf 12013756563) (lf 1026940574693621824) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 891813892698193962) (lf 105015642841239) (lf 105015642841239)) (lf 1859683) (lf 3473749)) (node (node (lf 1548429) (lf 1103500666968145956) (lf 1548429) (lf 1548429)) (lf 12953575583) (lf 16175177901) (lf 14362435670)) (node (node (lf 10847144907794593103878) (lf 7969930263337716285448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 48933703852101) (lf 16712130743) (lf 7896017206044386557996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543314476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450121) (lf 828759097855049740) (lf 1450121) (lf 1450121)) (lf 15906463941) (lf 1941693)) (node (node (lf 1155205) (lf 136351656640566) (lf 1155205) (lf 1155205)) (node (lf 11879686289) (lf 909828289865531414) (lf 11879686289) (lf 11879686289)) (lf 122609976631495) (lf 3260711)) (node (node (lf 84023517438318590189256710) (lf 16107044936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136902151184565) (lf 972885284000301124) (lf 136902151184565) (lf 136902151184565)) (lf 1603336999258325028) (lf 3309935)) (node (node (lf 1581209) (lf 7674512142180183867400) (lf 1581209) (lf 1581209)) (lf 12953526449) (lf 16040911055) (lf 94568200896536))) (node (node (node (lf 872488965) (lf 8855256909476329340980) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 828744804740546580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6375989323) (lf 135255903944894)) (node (node (lf 1695903) (lf 117660227125306) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 6272640672762163413028) (lf 12550856883) (lf 12550856883)) (lf 66526426882073) (lf 3359031)) (node (node (lf 10268893321) (lf 9150666042126304673878) (lf 10268893321) (lf 10268893321)) (node (lf 105015911211163) (lf 7969930297422576746566) (lf 105015911211163) (lf 105015911211163)) (lf 16175128805) (lf 3539321)) (node (node (lf 1351717) (lf 7305649318299359805448) (lf 1351717) (lf 1351717)) (lf 8338874188302428700867) (lf 9445818464107209818288) (lf 8633913979596758794264))) (node (node (node (lf 13221666949) (lf 128654940913716) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 891813891221798932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12396716465226540187664) (lf 3547567)) (node (node (lf 1712273) (lf 963875879145504832) (lf 1712273) (lf 1712273)) (node (lf 9002857884217955877012) (lf 891813892429758502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 122060489179290) (lf 3547567)) (node (node (lf 14698111123) (lf 9150621013826612281444) (lf 14698111123) (lf 14698111123)) (lf 35738356244535) (lf 131407411962027) (lf 11543863340)) (node (node (lf 11611185285) (lf 972878683709308936) (lf 11611185285) (lf 11611185285)) (lf 127008023044291) (lf 2040053) (lf 126454038577176))) (node (node (node (lf 106507) (lf 12214403126) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 6493992586751244533782) (lf 12819226795) (lf 12819226795)) (lf 729157) (lf 3211543)) (node (node (lf 1677893651) (lf 131954281152576) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925142) (lf 891813893100847152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6913024067) (lf 3277151)) (node (node (lf 6375596059) (lf 134703463465030) (lf 6375596059) (lf 6375596059)) (lf 12819325103) (lf 1957999) (lf 1785867)) (node (node (lf 12282290339) (lf 7231790286609372577804) (lf 12282290339) (lf 12282290339)) (lf 12101460473106039095364) (lf 16577781975) (lf 819749695013699628)))) (node (node (node (node (lf 1335429) (lf 8486466138791496826924) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 891813890684928012) (lf 58827831877675) (lf 58827831877675)) (lf 15906414733) (lf 17249001663)) (node (node (lf 81605370723245044590002182) (lf 8855473083357955145782) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174817457) (lf 1071957876451164182) (lf 16174817457) (lf 16174817457)) (lf 9076798002144061571270) (lf 3375405)) (node (node (lf 7895918115861830975622) (lf 1053962173934288982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 1071965575314260038) (lf 12953526425) (lf 12953526425)) (lf 15369543845) (lf 3457393)) (node (node (lf 1335331) (lf 6124994647185017716744) (lf 1335331) (lf 1335331)) (lf 4765294659) (lf 62129856716849) (lf 9150359763266782461976))) (node (node (node (lf 1409392645) (lf 7896071253637961613364) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 6494001592850987663380) (lf 1417261) (lf 1417261)) (lf 14027448519) (lf 17249018097)) (node (node (lf 1140957193) (lf 14631256122) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 7969786163542802956324) (lf 12550824083) (lf 12550824083)) (lf 66526426767385) (lf 3391803)) (node (node (lf 14563877013) (lf 16107913328) (lf 14563877013) (lf 14563877013)) (lf 846779546229620890) (lf 2040039) (lf 3383707)) (node (node (lf 55528894341157) (lf 7969741112153366380552) (lf 55528894341157) (lf 55528894341157)) (lf 6778593349) (lf 1666396739890462770) (lf 105563317338136))) (node (node (node (lf 188423) (lf 8855473082258443518004) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 7674701299961603538964) (lf 3288719399) (lf 3288719399)) (lf 1728595) (lf 3227913)) (node (node (lf 1812127763) (lf 1080969471201968192) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 7305793449980110340134) (lf 34638307581975) (lf 34638307581975)) (lf 122610245099727) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 134702523547656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738356211743) (lf 1071986469458493610) (lf 12483387450)) (node (node (lf 99517413499013) (lf 7969849198544423469064) (lf 99517413499013) (lf 99517413499013)) (lf 1035945575865442438) (lf 8121147495) (lf 8486529178191163850776))) (node (node (node (lf 1155211) (lf 117659958689846) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 828753600967917590) (lf 16040583343) (lf 16040583343)) (lf 1531272257321074708) (lf 3490073)) (node (node (lf 10268876947) (lf 8855464081656258527296) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719541) (lf 7305766433879904206896) (lf 106115288719541) (lf 106115288719541)) (lf 15772459235) (lf 3424613)) (node (node (lf 1302679) (lf 1103490773510832196) (lf 1302679) (lf 1302679)) (lf 7084410014100092207262) (lf 61030076833839) (lf 15301927012)) (node (node (lf 8486322024707295297670) (lf 6272568601973985820684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893198019) (lf 206716307161176) (lf 8633895976193365557292)))) (node (node (node (node (lf 1597575) (lf 125355869110316) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 7305766414088694906892) (lf 129204361732267) (lf 129204361732267)) (lf 129755929673868) (lf 16577847519)) (node (node (lf 1695889) (lf 864793387868880954) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 7453376400973216923670) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061472918) (lf 3178801)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (node (lf 9150449853405433594008) (lf 1071971072872398928) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 13208400242012121219142) (lf 3539315)) (node (node (lf 3422871587) (lf 7305586267904576503816) (lf 3422871587) (lf 3422871587)) (lf 13624713411) (lf 16175194321) (lf 8855247886883911794712))) (node (node (node (lf 4630814725) (lf 1035926877187407924) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 7453232284685629177876) (lf 26941055082509) (lf 26941055082509)) (lf 14966972619) (lf 3187075)) (node (node (lf 5435957257) (lf 131953878499386) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856916) (lf 7674737337554715590692) (lf 169328347856916) (lf 169328347856916)) (lf 136354006220952) (lf 3277119)) (node (node (lf 7969822186296669536392) (lf 128658162139236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548475) (lf 2040049) (lf 810731504870522904)) (node (node (lf 10773348923200854310916) (lf 828759097586614280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 47833655337027) (lf 2007219) (lf 9150449835259330035736))) (node (node (node (lf 1237127) (lf 864791188845625398) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 7674737328758622568468) (lf 4228243499) (lf 4228243499)) (lf 14430134467) (lf 3244301)) (node (node (lf 14161191059) (lf 8634040102376557953088) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 7969885243834116915238) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14967070879) (lf 3195211)) (node (node (lf 10403094669) (lf 1103490770289606676) (lf 10403094669) (lf 10403094669)) (lf 106115691372719) (lf 1941739) (lf 1105992)) (node (node (lf 8412526040113556504708) (lf 7453376393276635529224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 40136939708425) (lf 7986798647) (lf 8855491081263790243864))) (node (node (node (lf 1155085) (lf 8855401025763917086774) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 6494019608349008805910) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 48934106488855) (lf 3277083)) (node (node (lf 12147957909) (lf 9150666030031676768320) (lf 12147957909) (lf 12147957909)) (node (lf 12953526455) (lf 7969885249331675054128) (lf 12953526455) (lf 12953526455)) (lf 15504007363) (lf 3408231)) (node (node (lf 12819095707) (lf 828739306377019400) (lf 12819095707) (lf 12819095707)) (lf 175926223028272) (lf 132507192090831) (lf 15435874315)) (node (node (lf 1450151) (lf 7674521151578461880332) (lf 1450151) (lf 1450151)) (lf 15772246211) (lf 17249018041) (lf 102266124582956))))) (node (node (node (node (node (lf 548869) (lf 8633941012189639344172) (lf 548869) (lf 548869)) (node (lf 1515685) (lf 7305658327697637818380) (lf 1515685) (lf 1515685)) (lf 14027415749) (lf 2105533)) (node (node (lf 1187981) (lf 126456051843126) (lf 1187981) (lf 1187981)) (node (lf 132503030849709) (lf 7674638250666331865110) (lf 132503030849709) (lf 132503030849709)) (lf 103367511405016791359471638) (lf 3162407)) (node (node (lf 47830836387863) (lf 15301640264) (lf 47830836387863) (lf 47830836387863)) (node (lf 136901614297241) (lf 972881985465417790) (lf 136901614297241) (lf 136901614297241)) (lf 1876069) (lf 3457387)) (node (node (lf 1302681) (lf 828743704423596040) (lf 1302681) (lf 1302681)) (lf 17248559295) (lf 16040943847) (lf 1117024658043895920))) (node (node (node (lf 1597587) (lf 9150611975841031946284) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 8191246158425383026700) (lf 129205167055019) (lf 129205167055019)) (lf 6376005711) (lf 140753999085758)) (node (node (lf 1433735) (lf 1035930175722291258) (lf 1433735) (lf 1433735)) (node (lf 12550840499) (lf 909828290133966874) (lf 12550840499) (lf 12550840499)) (lf 5973401625) (lf 3424565)) (node (node (lf 10330573011789929414664) (lf 8634112172065223917654) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1414162721943142426) (lf 7969885260326791331908) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16040911047) (lf 3449251)) (node (node (lf 12013887651) (lf 7305604282303086018568) (lf 12013887651) (lf 12013887651)) (lf 15235342531) (lf 17248952529) (lf 9150404799263056248856))) (node (node (node (lf 11074117765) (lf 14631206964) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 7231916391796985692180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8781650092566125297862) (lf 3449251)) (node (node (lf 1187977) (lf 8855491099955487916090) (lf 1187977) (lf 1187977)) (node (lf 101716973625493) (lf 7305703377987562766374) (lf 101716973625493) (lf 101716973625493)) (lf 122610245001371) (lf 3440961)) (node (node (lf 12550660251) (lf 131957099724906) (lf 12550660251) (lf 12550660251)) (lf 1548469) (lf 1630363545429098538) (lf 10201653272)) (node (node (lf 125905692565667) (lf 891813890416492552) (lf 125905692565667) (lf 125905692565667)) (lf 98531217785703672605851654) (lf 1859763) (lf 8412679151501408124952))) (node (node (node (lf 9740205138888510980100) (lf 8633941017687197483062) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 828747003898052630) (lf 12819243183) (lf 12819243183)) (lf 729171) (lf 3260687)) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 909828291207708714) (lf 135802505322647) (lf 135802505322647)) (lf 6913040483) (lf 3490133)) (node (node (lf 103364428988556) (lf 1103500667102363686) (lf 103364428988556) (lf 103364428988556)) (lf 105015911309487) (lf 1941733) (lf 1035945571099918422)) (node (node (lf 10847144912192639614982) (lf 8191327221019652587528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 44535120437257) (lf 2023655) (lf 98967589650476)))) (node (node (node (node (lf 1106053) (lf 1053936877918814252) (lf 1106053) (lf 1106053)) (node (lf 1515657) (lf 7305703363693911605260) (lf 1515657) (lf 1515657)) (lf 13624713357) (lf 140753864851644)) (node (node (lf 11610988677) (lf 8486529194683838267446) (lf 11610988677) (lf 11610988677)) (node (lf 16174686381) (lf 936849887629803542) (lf 16174686381) (lf 16174686381)) (lf 122609976631447) (lf 3309863)) (node (node (lf 84023517546408279781031942) (lf 16643981384) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622745) (lf 1071964475802632260) (lf 12416622745) (lf 12416622745)) (lf 195719848296484) (lf 3375473)) (node (node (lf 1581201) (lf 7969660047360073564168) (lf 1581201) (lf 1581201)) (lf 17248559289) (lf 16040911023) (lf 8412490000317058220056))) (node (node (node (lf 1409359877) (lf 7084387492795500675124) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 7674521155976508391444) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6375989319) (lf 2105593)) (node (node (lf 1695919) (lf 8412679170193105797178) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 7305658340891777351716) (lf 12282388643) (lf 12282388643)) (lf 8120901705) (lf 3424567)) (node (node (lf 119307280507017) (lf 15302606948) (lf 119307280507017) (lf 119307280507017)) (node (lf 855787295844221098) (lf 8191327255104513048646) (lf 855787295844221098) (lf 855787295844221098)) (lf 16711999717) (lf 3187075)) (node (node (lf 29140078338083) (lf 7969732104954111623176) (lf 29140078338083) (lf 29140078338083)) (lf 1613893) (lf 974947) (lf 9150422813661565763608))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 936849887495585812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16174948559) (lf 3383707)) (node (node (lf 14027202705) (lf 12885491776) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 936849888703545382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 120410617757850) (lf 3162439)) (node (node (lf 14698373275) (lf 9150639028225121796196) (lf 14698373275) (lf 14698373275)) (lf 35738356244527) (lf 131407411765419) (lf 1053936879865249836)) (node (node (lf 15369347237) (lf 999900281473581064) (lf 15369347237) (lf 15369347237)) (lf 963883583311200390) (lf 2007269) (lf 128653061865496))) (node (node (node (lf 221195) (lf 1035927976699035702) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 7305649325995941199894) (lf 16040452267) (lf 16040452267)) (lf 729109) (lf 3227927)) (node (node (lf 3556941843) (lf 136352327729216) (lf 3556941843) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 909828291610361904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7181459523) (lf 3318163)) (node (node (lf 4228112407) (lf 134704134553680) (lf 4228112407) (lf 4228112407)) (lf 12819325087) (lf 62129856929895) (lf 1785995)) (node (node (lf 15503515811) (lf 7305577262904345001996) (lf 15503515811) (lf 15503515811)) (lf 1663051) (lf 16577781943) (lf 7896026213243641315372)))) (node (node (node (node (lf 1597573) (lf 8634040091381441675308) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 936849886958714892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 129756332376260) (lf 17248936159)) (node (node (lf 1187979) (lf 8855491097756464660534) (lf 1187979) (lf 1187979)) (node (lf 16174686353) (lf 7305766419586253045782) (lf 16174686353) (lf 16174686353)) (lf 8191327264458147414166) (lf 3391789)) (node (node (lf 7896026202252887867526) (lf 125358687682646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 936859785516154954) (lf 16711688377) (lf 16711688377)) (lf 9003074083391570215076) (lf 3482023)) (node (node (lf 2617548835) (lf 6493929528659879837704) (lf 2617548835) (lf 2617548835)) (lf 5570601027) (lf 202317723713616) (lf 7084360455804573614104))) (node (node (node (lf 2483134469) (lf 105565196386356) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 828753600833699860) (lf 26941055131685) (lf 26941055131685)) (lf 14966989007) (lf 17249018049)) (node (node (lf 3288473613) (lf 125356808634426) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 936849888569327652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 136903762043033) (lf 3440955)) (node (node (lf 119309428007061) (lf 16644784248) (lf 119309428007061) (lf 119309428007061)) (lf 12953559227) (lf 16712081637) (lf 83571943604235)) (node (node (lf 55528357404677) (lf 828755799051681800) (lf 55528357404677) (lf 55528357404677)) (lf 15369543875) (lf 2023669) (lf 8412580072309605793816))) (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 7305793440084505690132) (lf 4228259887) (lf 4228259887)) (lf 712787) (lf 3293449)) (node (node (lf 5570256915) (lf 117660629778496) (lf 5570256915) (lf 5570256915)) (node (lf 65424633159703) (lf 7969876236634862157862) (lf 65424633159703) (lf 65424633159703)) (lf 14967070935) (lf 3342663)) (node (node (lf 1269909) (lf 1103490769484300296) (lf 1269909) (lf 1269909)) (lf 11732417495893667069982) (lf 1062978719843958954) (lf 12886007872)) (node (node (lf 125906229502117) (lf 7305793433487435923464) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489704943750) (lf 8121147479) (lf 8634103130781108699160))) (node (node (node (lf 1269899) (lf 8412679167994082541622) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 7305658333195195957270) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 3162395)) (node (node (lf 99516071190675) (lf 9150611986836148224064) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 7305793455477668479024) (lf 12416639157) (lf 12416639157)) (lf 15369789635) (lf 3457381)) (node (node (lf 1564831) (lf 1103500669115629636) (lf 1564831) (lf 1564831)) (lf 1581121) (lf 110620845065368920025317422) (lf 15301640203)) (node (node (lf 11879637157) (lf 6493929530858903093260) (lf 11879637157) (lf 11879637157)) (lf 14698537163) (lf 25233924214) (lf 8855256905078282829868)))) (node (node (node (node (lf 1204363) (lf 126455380754476) (lf 1204363) (lf 1204363)) (node (lf 102815948431523) (lf 7305793435686459179020) (lf 102815948431523) (lf 102815948431523)) (lf 129756332327052) (lf 16577847487)) (node (node (lf 1302667) (lf 105565599039546) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 7674737329858134196246) (lf 3959857203) (lf 3959857203)) (lf 9076798001593970114710) (lf 3211569)) (node (node (lf 13745439023113) (lf 136353804124246) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 999917876880851032) (lf 1531963) (lf 1531963)) (lf 13208400242012121219110) (lf 3252619)) (node (node (lf 6644097059) (lf 7674521149379438624776) (lf 6644097059) (lf 6644097059)) (lf 14161584323) (lf 16175194289) (lf 100065759117336))) (node (node (node (lf 9463472261) (lf 1080962874132201524) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458404) (lf 7674593213570546450452) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 16040714443) (lf 3195139)) (node (node (lf 5436219409) (lf 136351925076026) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 7969885242734605287460) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 136354006220952) (lf 3309887)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (lf 12953559221) (lf 136355549855972) (lf 819738704125280280)) (node (node (lf 11611185315) (lf 7305703361494888349704) (lf 11611185315) (lf 11611185315)) (lf 56630687899719) (lf 2023651) (lf 10201137176))) (node (node (node (lf 1368199) (lf 7896071254737473241142) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 7969885233938512265236) (lf 4228243495) (lf 4228243495)) (lf 14430134419) (lf 3293453)) (node (node (lf 10403111059) (lf 8855401031261475225664) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 7969930279830390702118) (lf 105015777091763) (lf 105015777091763)) (lf 14967038159) (lf 3293515)) (node (node (lf 12684845197) (lf 134702523662358) (lf 12684845197) (lf 12684845197)) (lf 106115691372703) (lf 15906726061) (lf 589835)) (node (node (lf 1368103) (lf 7674737322161552801800) (lf 1368103) (lf 1368103)) (lf 48933703852103) (lf 7986667575) (lf 9150638986443679940632))) (node (node (node (lf 9887652990688889487364) (lf 14631223350) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914795126800) (lf 828755799991205910) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 47834326425623) (lf 3293467)) (node (node (lf 99516071190661) (lf 14362001480) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 7969930285327948841008) (lf 106115288719513) (lf 106115288719513)) (lf 15504007331) (lf 3457383)) (node (node (lf 14966579355) (lf 7305541231908302716936) (lf 14966579355) (lf 14966579355)) (lf 21475369008) (lf 132507192090799) (lf 15704612970)) (node (node (lf 1515687) (lf 7969669056758351577100) (lf 1515687) (lf 1515687)) (lf 15772377291) (lf 16711884985) (lf 8633913990591875072044))))) (node (node (node (node (node (lf 286739) (lf 9150449846254446313516) (lf 286739) (lf 286739)) (node (lf 1351817) (lf 7969741114352389636108) (lf 1351817) (lf 1351817)) (lf 15906513099) (lf 2007277)) (node (node (lf 11611021453) (lf 128655075131446) (lf 11611021453) (lf 11611021453)) (node (lf 16174686383) (lf 7969786155846221561878) (lf 16174686383) (lf 16174686383)) (lf 122610110881991) (lf 3211559)) (node (node (lf 47832447000599) (lf 15435874376) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 891820490707484740) (lf 12953526453) (lf 12953526453)) (lf 195719848542276) (lf 3162479)) (node (node (lf 1581215) (lf 7231790284410349322248) (lf 1581215) (lf 1581215)) (lf 12953559225) (lf 16040943823) (lf 774702703623634968))) (node (node (node (lf 1597603) (lf 100067638165556) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 7969930265536739541004) (lf 129205167022243) (lf 129205167022243)) (lf 7449747535) (lf 140753998954686)) (node (node (lf 1695879) (lf 1053944574500208698) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 999900282681540634) (lf 12148170915) (lf 12148170915)) (lf 66526426882121) (lf 3473717)) (node (node (lf 1261056275853246472) (lf 8855491115348650704982) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911276715) (lf 7969930296323065118788) (lf 105015911276715) (lf 105015911276715)) (lf 15503777959) (lf 3473785)) (node (node (lf 15235113123) (lf 7969687068957837836296) (lf 15235113123) (lf 15235113123)) (lf 14161633475) (lf 17248952497) (lf 102264782405656))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 7305703368091958116372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1712209) (lf 3482023)) (node (node (lf 14026940553) (lf 9150639005135377612858) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424759972) (lf 7969786164642314584102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122060489244874) (lf 3473729)) (node (node (lf 14698143899) (lf 136355146301546) (lf 14698143899) (lf 14698143899)) (lf 1548461) (lf 1630361895557480490) (lf 10201686040)) (node (node (lf 125906229436579) (lf 909828288926007304) (lf 125906229436579) (lf 125906229436579)) (lf 98531217821735768159698950) (lf 1728691) (lf 14630977560))) (node (node (node (lf 10268778629) (lf 8855301946572114755638) (lf 10268778629) (lf 10268778629)) (node (lf 16040468655) (lf 7305604289999667413014) (lf 16040468655) (lf 16040468655)) (lf 680005) (lf 3293455)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 972878685991010346) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7181475939) (lf 3359063)) (node (node (lf 2080595991) (lf 1103500667370799146) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 15906676909) (lf 1785863)) (node (node (lf 88859811120685952352403462) (lf 8781623031379431981064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 48933166948361) (lf 2023639) (lf 8486313016404165951532)))) (node (node (node (node (lf 1138821) (lf 117659287601196) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 7674638245168773726220) (lf 828759099600830600) (lf 828759099600830600)) (lf 15906513093) (lf 17249001711)) (node (node (lf 1417357) (lf 8634103147273783115830) (lf 1417357) (lf 1417357)) (node (lf 106114751766673) (lf 972878684648833046) (lf 106114751766673) (lf 106114751766673)) (lf 135804653068487) (lf 3326247)) (node (node (lf 118209782161559) (lf 1080992560946430024) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 936857586492899398) (lf 16711622837) (lf 16711622837)) (lf 15369789637) (lf 3408241)) (node (node (lf 12953264273) (lf 8781316786604770230280) (lf 12953264273) (lf 12953264273)) (lf 17248559281) (lf 8855513644349823500462) (lf 8486276976612030644248))) (node (node (node (lf 2483101701) (lf 102266661453876) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 7305649324896429572116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7449731143) (lf 2105585)) (node (node (lf 7600842271574581133446) (lf 8486466146488078221370) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 7969741127546529169444) (lf 12282388627) (lf 12282388627)) (lf 5973286937) (lf 3522871)) (node (node (lf 10268876937) (lf 15436824678) (lf 10268876937) (lf 10268876937)) (node (lf 855787295844221082) (lf 8781623065464292442182) (lf 855787295844221082) (lf 855787295844221082)) (lf 1892581) (lf 3219847)) (node (node (lf 55528357404707) (lf 828753600028393480) (lf 55528357404707) (lf 55528357404707)) (lf 4899512387) (lf 974899) (lf 864774696171208728))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 972878684514615316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16174948497) (lf 3178761)) (node (node (lf 1543675923) (lf 1035933474257174592) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 972878685722574886) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3227975)) (node (node (lf 120409073901723) (lf 9150666049822886068324) (lf 120409073901723) (lf 120409073901723)) (lf 35738356244511) (lf 1071986469458690250) (lf 12214919222)) (node (node (lf 12148056197) (lf 1071957875511640072) (lf 12148056197) (lf 12148056197)) (lf 1035941177349128326) (lf 2007221) (lf 131951596797976))) (node (node (node (lf 352267) (lf 1053942375476953142) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 7674584207470803320854) (lf 12819226791) (lf 12819226791)) (lf 5973254165) (lf 3277079)) (node (node (lf 1677893637) (lf 8486529200181396406336) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 936849889374634032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7181459491) (lf 3375461)) (node (node (lf 6375596055) (lf 134704671424600) (lf 6375596055) (lf 6375596055)) (lf 12819292335) (lf 62129856929839) (lf 136354072715384)) (node (node (lf 12282355879) (lf 7969660049559096819724) (lf 12282355879) (lf 12282355879)) (lf 1486230763019452426) (lf 16577650871) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 9150548925446248644652) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 972878683977744396) (lf 96218878664867) (lf 96218878664867)) (lf 114362766885004) (lf 17248936127)) (node (node (lf 1187975) (lf 9150639002936354357302) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 7674728322658879438870) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 9076798002144061571222) (lf 3457325)) (node (node (lf 7896026205551489900678) (lf 126458199326806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 136902151184537) (lf 972888582535184458) (lf 136902151184537) (lf 136902151184537)) (lf 1892455) (lf 3359091)) (node (node (lf 2885984291) (lf 828744803935240200) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 202317723713584) (lf 7896017195049270280216))) (node (node (node (lf 2483200005) (lf 8412580087702768582708) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 7231871355800711905300) (lf 26941055131661) (lf 26941055131661)) (lf 16040730831) (lf 17248952513)) (node (node (lf 5435957261) (lf 126456320278586) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 972878685588357156) (lf 1482805) (lf 1482805)) (lf 16644776150) (lf 3473723)) (node (node (lf 14563877001) (lf 1053968771272491110) (lf 14563877001) (lf 14563877001)) (lf 12685107381) (lf 1974501) (lf 100064618266635)) (node (node (lf 10773132750418740527108) (lf 7305676339897124077576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 15369543813) (lf 2007267) (lf 8486367048604578218008))) (node (node (node (lf 581639) (lf 8412553067204515938358) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 7453367392674450538516) (lf 7449485359) (lf 7449485359)) (lf 5839151171) (lf 3178765)) (node (node (lf 10134659219) (lf 8412679173491640680512) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 7453376409769309945894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610245099679) (lf 3457353)) (node (node (lf 1269901) (lf 1103500665089097736) (lf 1269901) (lf 1269901)) (lf 106115691405495) (lf 16175177963) (lf 1116998269764829248)) (node (node (lf 125905692565637) (lf 7674728314962298044424) (lf 125905692565637) (lf 125905692565637)) (lf 44535120453701) (lf 8121147447) (lf 9150611964845915668504))) (node (node (node (lf 1400971) (lf 8486466144289054965814) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 7674593214670058078230) (lf 62126769446957) (lf 62126769446957)) (lf 52232775721031) (lf 3195163)) (node (node (lf 12147925139) (lf 8634112159970596012096) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 7969876242132420296752) (lf 101717107974297) (lf 101717107974297)) (lf 15369789603) (lf 3539301)) (node (node (lf 1826975) (lf 1103500669249847366) (lf 1826975) (lf 1826975)) (lf 175926223028272) (lf 13503521126143398363182) (lf 15301959780)) (node (node (lf 12416508069) (lf 828744804203675660) (lf 12416508069) (lf 12416508069)) (lf 15772278987) (lf 206716307161176) (lf 9150404810258172526636)))) (node (node (node (node (lf 1335435) (lf 128654404042796) (lf 1335435) (lf 1335435)) (node (lf 129204227498147) (lf 7453376395475658784780) (lf 129204227498147) (lf 129204227498147)) (lf 1695823) (lf 16577716415)) (node (node (lf 1433739) (lf 8486367067296275890234) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 7969885235038023893014) (lf 3959873587) (lf 3959873587)) (lf 1777753) (lf 3309873)) (node (node (lf 48929945346069) (lf 8486529212276024311894) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 1071975470918910040) (lf 34638576050203) (lf 34638576050203)) (lf 13208400238163494748198) (lf 3375481)) (node (node (lf 11476967587) (lf 7969669054559328321544) (lf 11476967587) (lf 11476967587)) (lf 15235326147) (lf 132507191877809) (lf 8412535036313332006936))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458380) (lf 8781397857995132813332) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14966972615) (lf 3227907)) (node (node (lf 9731940489) (lf 8486529196882861523002) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 7969930278730879074340) (lf 169328347742228) (lf 169328347742228)) (lf 136354006220952) (lf 3350935)) (node (node (lf 10404224882845061103626) (lf 136354743648356) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 12953559213) (lf 1925227) (lf 864774700399067160)) (node (node (lf 12148056227) (lf 7969786148149640167432) (lf 12148056227) (lf 12148056227)) (lf 56630687883331) (lf 2023635) (lf 1035911484024619032))) (node (node (node (lf 1630343) (lf 105565330604086) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 7969903248337021779988) (lf 7449468967) (lf 7449468967)) (lf 14698569923) (lf 3162383)) (node (node (lf 12013723795) (lf 9150548936441364922432) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 7969786166841337839658) (lf 105015777091751) (lf 105015777091751)) (lf 14967038111) (lf 3244369)) (node (node (lf 1220749) (lf 1103489670912180246) (lf 1220749) (lf 1220749)) (lf 12953575607) (lf 16175177957) (lf 1138760)) (node (node (lf 56628540203047) (lf 7969885227341442498568) (lf 56628540203047) (lf 56628540203047)) (lf 44535120453641) (lf 2040055) (lf 9150666008041444212760))) (node (node (node (lf 1206973497100812292) (lf 1053962171786805302) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124835161333678096) (lf 7305676347593705472022) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 52232641372183) (lf 3178789)) (node (node (lf 12147925125) (lf 1035945568885194824) (lf 12147925125) (lf 12147925125)) (node (lf 136902151184567) (lf 8781623053369664536624) (lf 136902151184567) (lf 136902151184567)) (lf 15772442819) (lf 3359083)) (node (node (lf 12819095703) (lf 7969624018563054534664) (lf 12819095703) (lf 12819095703)) (lf 12953575613) (lf 16175194343) (lf 16107233392)) (node (node (lf 1368201) (lf 7305649320498383061004) (lf 1368201) (lf 1368201)) (lf 129206509461699) (lf 9445854497302812229816) (lf 9150422824656682041388))))))
set_option maxRecDepth 524288 in
private def p20352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d665ac8372842b08dc01582148ca7194c0324bb588822d4a5d9c6410d412d6613986228e670e4c1e247318bce188a124c0d702210916124860b04891cbe2ad860c83b7008c06f82c903b51a4628983b88c97192c2d94215842a1a44031472d8aba092a392c39f073a172238ec62d16b11c6e1298717816a00d411d87148d77196403f42ef8d161aec1aa42e785ce1704177471580d62eca31dc06b0c75001602b8004892b125424b471384ba2ed21e3c42b078d1c2e02f8bce8e0f01ac389406580a20192031c05100c5078602a81e0810701ac041421580de08520a0c06d0281050e0368142878b015c1e2407d80d601f21e1c0570785079602a81e483cf01540f3410d80a60432085c05302150426029810887df01c41f7407f80d601fa1f8c07107e11ab639286ac8de71c9437946958e621a52341c71d0d05197e396865e8c731cb431c46d98e5a1c1a365c72d0db11b2636586c88d731b2c35c46a98d961aa234cc6cb0d311c1638a87048dfb1c5437e46d78e2a1b5a37ac7150de9190639986408dff1ccc37f46f98e661be2376c6ed0e1518f6397863c8d031cbc34045b38e3616ca320c7170b65002e320800a8c7b18f400546398c72002a5bbc07716ed2dce03b8b7296eb01dc5ba4bd981962d5a165c5cf059507ce02e81f2846301dc118422980ee08a2115c077045508b603b822c968f01dc5a3422f80ee08ba1e7c05f079d044602d8110822f016c08b411980b6046208ac05b0229044e02d81128a2b173428a42c98b9e0b22166c5cf05990b1e2e782c68bff172c2ff43d180be0f421e9c05f07a50f3602f83cc96cf173c5b34b6387422d8a59ac05d16692f5e2b2860c975305cc02d812917512f5627f80288d2f1c5434b4b9181722e421eac05f07a92f4e065845097a315e45a4c62f0c511af637686bc8ce305b433846758e5a19d2384c06b016a08ec01a807c8dd70e641dc466580ee2d22268c7090dd613420f1c05503c501a602c8068812719940494bcf819a10cc057463f801618fc32d4bcd850e02ba366c6cd0c9d2f2e18082e88df7146c34686fa979301cc03c84188db71cbc36d4bc780ee098c0574291852202ba5d7c093175e042a201c07908052f1603d8418976b05a403680d305a62e8a061c0c308391c6638c84028d23194c3484bab884201441cb83df078918ee31d807c8e33006c057463f8e3a18fa32fc65f01251a3639887190b65197632e868c974f014401780628e2700ac03e46d580a21c4a338c0510ce21bb434681e1000e000c5d3467180a219543388bb48d771c2435d46bf8016024c5d5863c8cef1afc36a463b8c76024a330c661012504fe18f80930cee04fa5c3c6e506f91ace39886b28cbb1bb432e46e58e461b12324c6490dc91ac65c386b08e471c9439146678cce024a370c7310dc12f0e14e82ba8c9b0ddc32686b083eb07d41744bc1971e0ae25dfc29d05712ef61918bbb8d621ccc38f85f4977310dc0574bb7830602ba344c71d0d11194e38e8652972301545c84ba380a6024c5d7810c825f1ccc358408180d608ec040403f807e04ba5c8c02d00c51b4e5c885f48cb31cbc32c46858b662e8c377465780aa2eda321c09300fe18ee32f872d0cad0016342868d0c76190c32786d30009198e3318092800b001403246cf81260f14331871d0d9d2ede0cc81e2878f0e5c23f83c6976b018c0008108976701f413d86590e5e1a725d8c431015d19be33780928cdb1c743364baf8cda1c74331466f8cca19bc084469f8c861a7a002c005078919a639686688e27018c04987130c9d19ee384867a974b2e943424bad8e5a1a12366c72d0d9919de33b8bab8e5e19825d4c0d702212e9e08480630cd22e96396864e96830a745a0871f17471ccc38b4b9f80ee2e7a5d0c6430d191c063988700973f09ac116415380ea03740a9469b84f6024c34d87138e5a197a323c6470e252e7603a81528d5f18bc2bf86248c97192c35746498c921ca25cdc10f05d92e66042841c972f174c2f94b7d96fa1ac25cac29d172717dc5c8c2bb171f1c84351c7310d452e262e78b888c8b1c8c32286c506ed2e361a2860c971717641de848097130a8c16446c18bc6172c31a82ff0bfd193632686c097070cec07d8b82970f19343608378970b1b04355c7330d552e0e2e582a506220b225c0c29b05750b6608382d896ff177c31246738c9219ca5bec7330e3d1b9e39986e696f70cbc19882b104551a9639286a496f3008c012850296ef069c136822a969716dc5a54b7584d608a213cc27906f92dce134822a96e3156c1fe8414834306840cf833296df0cbc1998077033e09ac1154b6d8b9e0c1c19e82c696d70ce41994b698c620cfc306412f80b2031409780688da31b44337c7090cdd2d9e19b82a5058d2d9605080a7005112562f5849500be10e41e74b6380be10e41e64b618bfa04e42604b5f81b6118a5aec17709c12d6e09984c096b3172c2ef85fe96af10d42284b558bca14f224dc49b0b7e12525a9c05f07320f3a5a8c45b08ba171c2dc82c7038f07640e38028969f0d1c3064b4d8b722d2e1a0860c969309b41164b47834608a25a2c5f50a122d0e39086f18e621bc25a0c4e70b652cfe2ea84ab0bed246e251891a967b175c2fb4b3b8bee16bc15c4b3984ee166259bc29f06960c8259ac1a304d207ca599c2770479) (ReplayFast.packedGroup 6 0x28c04b811b032133b602c806b00e225ec20689c699b3016402d899702ce05644d1459d84be094c4e7859d13750f164f08ced0bfa1d6c02f8059003600341e289c519b22c1a1e2c059003600341ef83d719e5002658389c48007002400183c499e733644e14a5580b2270a4c3c05f130e0f7c1f28a54930f017c02c898907ae261a583c3df07ca2c1a288c01b001a14441dc4ced99de1c7418a8cec99e3017c02c89e507be2cb2677c3190e392f8614d8be099b7017c02e805907ba0fa44d849e199b60c644f04b319876313a4f3c05f00b2279c28c89de9643017c02d8aa116560b4c28c8b210c422cc24f0c9e119db028c04b819089531d143b084a90eb5278618a8cda9343017c02d805913ca268423d89e099d704745464ce98b421832673c0a3012e0d040c845a1814e025c2d04ce58146025c0c88341014e338e5ed845099c31a8c15d4cdf80ba016c1b482ab05e133762b381d5187330e41634cdb8036003429d85390772029c04b845100be016458789c916120f6c3ad4cd98a720ee2653c0a7012e329a002c00503c52e165c2837896cb0ce419746df832a194e12f81e2817f194c36f403d807a02fc03443cf96ca0f3a5d3c62f174d335e06881408ddb17a431246dd87e215d437686dc99ab0cec306466780a605bc3334cd388b633461d485c8999f0fd42694ccd809214522a1c5af0b5a1324263813d07da0c8c64e854298a30cd46284ccb8e421bc4283457f8afe33262f28622998f17bc2e44cc58b620af2661c3b31983139c28342f785ee315a651c5e906be328a65fccbf0dea14242d685b10bea2e3c15e4cbf8d4e1c9c15e85af0be932f60ba8c6899770ff420d4cb989e6086c2a84cb78bde124a65ac56d09d2150a125c3470ad2023c1254711961a273c1ed8b128de71bcc3884c6d89ce142461dcc3b0ded1db63b6874a8f0701cc03b856703aa09323b6c07300ee0a240e482448ec70724166474b8ea61d2c3b187828d5f179435747638eda31b43b14cb380f201d42654c6d98da18d42ef85ff031611d425c4ca78b3611423bec0a1012a01e40398021001e1df41dc8417083616862d084508efb028404a807900e6159429a8c948e9731b43be874a97f3155c5fc477d83161d1c25883410be201cc00e800f00ea059408085cf19661df42ad8ca6996701dc1098ae709761db6649876c99631c843518bc2995f12c40788b92995b1bd43534cab8e4217d2654c07300ea0592653c6310c192aae53482d315553296109854485b3177416c4c6d868201cc00e800f00ea0c4c1838c6c994718c43134ca18a42172264bc343192d326e19f807300ee326a64fc5630495327638286b697f301e403b8bf899370a241254c9989ce142264bc1c9049930a62e78c28992b114420c4c9380f201d422c84cc971b173c5c64c918af216aa647c5e1096a18d42ff41a5834a069c2e446018c0a18041588c8d8b92069c1994c8b80aa065431c442b80e210ac32f41b7832a06da644c0fd0599321e29f822a95e70324331c177015d198658583e516310f4e22083d2877f067c11441e787160e0457940d381a6059c02986610cc62e8c31e8689077e079a59dc3790d861b143518723167501060208068990b1434641cb430be931ce02d8c729903116460e450b89ce142a63fcc69015e01d41994c7d8e06151263dc59718f3191c3934c15982a2cf2531ca430a82298a63bc11d02462a1a63ac06b175d31ce02f849a98e311043114c6f82ce034c0a14c6d82020592635c26506e531a603b826b015d319e2ad855098cb038c5ce4c6380c6194432c8706975f014c5d74c6189f617b42e44c5f810e092a62ec5650a2909fe2c9827e98b705e406e8118890f121c62cc43f07a530fe21c8c3e98af0a8c1a282c898ab05ec195826b06e5314e35286c498a30d5c155832c989f13942844c4d89ca1902625c311189303ec1644c4783920b1a622c6350c19310e22c84c88c67172c3198bee9883155c3064c3f87420f3a61ec6330c1930ee35482b89873171428a4c378766141a61ac2a5066530ce0ea82ca98630a94165430986120b32617c08f029a0592616c10f185717bc24e4c29867a1832613c33d059130960a68c2387fa1332610c4f30a9d307e1fe84c6983b05342644c1b8c6e1832148c4f709ea00a2142c2850521306619c860c982f160c0574c158dca0de2609c34906f130461108550981f0a741924c0d833e08aa381c7230e05302e30f832e941f139c2a346d180e6030405746cd817602cc05c8a0e878b0f141e3c6cd00c90436029847f078e1b440864c0989f2153a57acaf715f60f9c57a4af787b60f8457b44d389a6301e22c84c697d315a420d410982da0b4c0844215817209640cc821497ab15645f443a58a022f5212dc3a50746172209fc06f04b604fa1c7c345058d0e261c783890c1930160478296980710cc1e74ba78b02188a5d2c195174e2e940f04c0185460b1a5ffc18102212ff62ad855497f7155c5fcc5790aa52fde318862497eb15845f9c62f0c192fc62fe84c0863f0c7c0b4814297df15843064bed8af602ba5f5c113004a0f32172c72507710b8e17282e30b912fa6279855497cf0a741904be5859e0dca5f1c45517652f8615c86a30d860dda5efcbdb17bb03042284bdb8b4a168430646b98bfa12f22d9c6b90b652f3e07b81bf0051)) (q (ReplayFast.packedGroup 6 0x48c1f38ad31722194432c84510b4a183403f81631439112622483e907ce2c8a224cb2507ca2caa09ac1630c19020e02f80590002271409a8082840301bc0cc863c8107017c02c808313be016c4cd80cf12aa04e43838ce7071a080467489dc84031c1c02c805f00b6266c1c089d102da01744d8838b137a094c16980bd04022e8c389806b134a055c4be42018272016402f895508921dfc2b089588107017c02c846f13aa1444256805b1336047c06780e7014a006423b897d006611e44d2816502ce0cec1a3810b045219ac4db865900fe020c05a820088f3127c02c805f12aa0564306838d0146025c0c88cef0f0111de02e805f00b226c402d899b081a10444ed89dd00e2108410489bd04a602f45d7816702ae269209ac05900be04d425089de826b04d402c805f08ea1ae44e2413580b2017c09c89c4800304d40004201847226f410089aa885b016c02c899907ae2672212c7270bf108560ca81e082c3084c59b41318c9217e200bc5d50bed000600b84cf18e6017402d805913ce058434e89ed000208542168425137e278c4cf89b3017a094c23f8739040a199c4d68ba1032a078416989d30146025c0988cfc884b08542678c7308ed085602f8059099e31cc02d89df145a266a000c69d099e31cc02f805b000208541f48a9d024211e40988742842b017c4ad805b16562bec54f80bb084a094c0b782050dba00bc02f804f02be18ec51140018d3a133c639805d00b60f841ef8add15422bf4102800114622afa0b0c01713021d942678c73014e025c02f84510952058452e8977131105862678c730952029c04b845107b625d45ed816104290006216804f02de11fc39c80b904a6197c5d7864f0002018a254c4a90ec2129c18c87808ecb260400b84cf18e6029c04b805f00b61144653876507c22a24516c4790ec11d962678c7300be017402d8b11151e2b3c58f847f0a3214c43b24981802e133c639805f00b226044e289cb08ef11dc3b049819302005c2678c73145a04c42544a2d80b2255c053809708a226260b08bda9303005c2678c7300be016c02c8989130211fc3b04387814e025c228838717b528161c3860c93db017c4f68a0514ba0fa452d4a0587c20f7c53049ed80be016451d898893cf082434e80a7012e27962d484508d3b017c34e898d931a0f844c7c3df1631263658883e9161d25ce4bb83e712e5261e656850c92eb14ac4ba47858a2218323abc4ad0a721e1413b87568ee702e402f805d155a2814017823b18c51a7602f8059138a272c1ee89c88b271a0434e452b803600342e683b888fb0534155832e862717a466f4017802e04d61e28b5b0625005e00b83c50f02029c04b805d00b212b409a89b308fa27641eb83b313c614ac3b9447d878a1e042568059026a016c4cf89e5002e0eb42fc87210dc211cc23e876909aa1d82295c451194e14ac4f38778826b0f143c084ad002e0f7c09a801b001a0ee4053809700ba14dc228877f15ba17e4393852f0c8e1de428c8594826b0f6c1ef80a7012e01745938ad513de26342284017878a1e0418980a7012e017c02c8017095a342c4ef8b2507ca0ecc59589870ee5005e1898135078a1e0402f801b001a0ee4256856516b62c44596853704121dfc57d8593165e18540988016826b0c4c00d800d0772029c04b83c5026a261e29b845093071c843518b80826b1e0402f8b0f026a12b4595495b80be017456d8cdb15b11b7655e83e915750c4e189805f0dba296c525898712b6017451c80a3012e260c102820919ce06445178a4706ea0e3438d860d082627b24c1c31300be1b7452d8a4b00be01644c483e90272297236ec313088e029c04b83c50f02114429b85310ee61de425683c50f02174c2f987270dae0ecc1f5431393060f841ed83130dba029c04b805d08a2329c10a8a51146a263628c85310ef10c4e1f083df0146025c02e805b145a293451e8a61062606441c082fb14a6262e169874e86270c4c3834983878a016451b8a43130a260c4c583dd16c226324c1c05900ba260c02f805b194e263c28c81390ef217ac29485c30931290e521874509661e02521c0590982263251bc059146e0f1425484bf131906760ce819b0c8129062f98a3f8c821c7a51dc98d07ba262a51bc05900b626044c28139131a11ec3b04a338bca14a2287c3ad09c6143c28387728c7708ec31d4017802e00345c681009463017456e82530146025c08d819102be0dd438b8a2693df2c9c6538b2893d70cec1b949598e0e339c60d474d8d460afa383c0a3012e33ea36ec01b001a17341dc8958842b029c04b8451194e168410a86dd06762f6a36ec05d146e296428c825f085e164405280190e0e295c1cb86dd0a7e15041188a408e0f017451b85a9148a02e452c825f014a00642048bdb13d60d1c1148a41046e195c32e8706842b16a4202841117b60cec3a6821514be27a609c8ce6842b0cec0528019068e08a4673811b027229244f78a63042a290a3a6c05d146627a41a3805d147e28ec05280190452154c51882370a821d32685c133078a1302684cb0f1a0f0f6c5844691803600343484d0589ce332a681c60d02c601fc5114d0187fa153a67fc569011e107267ec381032104d609a84c099f704e40c843ef872e0fba67cc01b001a14dc1dc4cf789ca141a658ccb10bf133d60d9850c99e7) (q (ReplayFast.packedGroup 6 0x13c0318413081625ec4e380b700fe0e5c31f406380ba01640308001023a26bc4a9811b00b6339c031860c8073017402c8061000204744d789530236028c04b805b006600e44bd89c302c6104c306819100c70e14173898b13810186003800100b601640308997019e018c4e483d70846270c09a816f08fe050c4dd809103ce0164030800100b6265c06780631392001c21183d7138604d40b7847f028626ec084866b0cb201744d78953014a025c02785110d2226a40ca863d072e271c206838912f602dc03e8baf0466167414b41e780c20164003806313920f5c67689c28287016402d899700ba26bc12980bd19da2eba09ac06100b2001c03189c907ae270c34e849f00ba26bc02f805b139a04d43a782e70c42187c4e782ed0a3217142948778826b0f143c08059139a016c4cb805d135e017c16982d5138217cc39086210c3e1bc44e785190ef2143c294410980c20164003806313920f5c4e1869d093e000402d8997019e01744d7805f021227040a189cd078a1e04310861f139e14643bc85290b8a143c17686f50e9e1c9c16a85f2812300dc10189a880c7001c02c805f00c601846538711085e029c04b84510b5226ec02e89af0b3a00044e1803912a6013c041897b00d602d45ed8cd90c85020e053816317bd018e000805900b601844cb80cf12a6001c0538097082225ec0198405138e10a41cb8451010619ac0318167134605645ed408380d6017402c89af014a013c00c86db0cb218f410083f1032a26d429f89a9045608cc121807d016a26ea031c06100b2000402d8997000e111c067810b08ea11ec0f389ca80c3018405c80b3000e0f7c1ed806315de2ba42088a0a80c7029c04b89e500c202cc00383df12da285403185a30b4e04d2031c05f000e0f7c6848061016628544b680a5012e104c1c48c0480c3000401680630ca2020c03080910002001c1ef8659005a103403f8a148123000400383df00b62a34067805d159a193c0168b1500e20e5c64586911569018604186510cb2193c36c8001005a001c05380a5012e017402d80190822018453989f708a2329c20285910b522a4c03e8a8b150210bc28c82570aea1504119853f045629f2030c52b0c9e19a40008007014e025c067806108a210145ed827d021602440b3827f02b22a9213fc64f0d960fba13ec00707be11d40f3c9e1096d018602c800101ce016c030414382de11fc0854083800e0f6c02e8ac907be2c2432a869f0c9e1b645d680a7014a025c02f80590032114465385910b521c44574842f0a32095c13e86570aea08cc6438ae0800f0004053809700be017402d8083005a001c4b58acb151204740a18b07161e11442d48aeb01722e44328865917b601fc0b18a128287001c02f805b1512050c24f805d15960f143c081e704fe0d2416982e70e9d09fe02f8aeb16020e0c3aa837b0dca17e20f3c00700ba016413a8691041d050e041800100b6017c003896b00b2039c4c6806182763392003c0830002017c02d82090892001c0308c7715f60fa457c805f08222834059802d028619440314143816600b435d4061800e11242958001010600b402f801b001a018408e80cf028610444ad8b910c9e194433a8681040a1b740ca8413077214140dd815702c618341c685370eae2aa40b381408287018408e80b9005a017c0a1895b1722194432c807f14420fa45114143880a033c08e80b90a5600b402f80a50146018c32786510cd21964102877304a6042403f8a1b13fe050c1c08ba517b20b3c4f58bda8287017c0278a25143e05bc2154061817200b402f805b153e0fa40918a9d00c6194432c841113f201f411d820514d9001e22480010106082402f805b0bfa0814003811d00c22a0c536827f152a079c4fc814302ae034453341e780b6017c02e811d14ea04e4016823b032a094c38b808106ea196c3418689036e078415b82cf0635050e02d805f00ba29d4129852b09522a7402781570286299c33d806d02d2024c210840d1535050e02d805f00ba29d412980a5009e00640ab8a6700da05a418f814314fe0c742068229153608cc210869b06ea1c1a003c0830002082402f84490bfa04e424f802d00b60fac05d80630c9e19a421380071506033c08481e70e0d109e02f8205041200b402e8ac500b6017c02e8a75017604e439a804f00c6193c13f8ad104aa05b432f84210ee6103456b427f87021c1a003c0bb0e921cd401680e700be016c1298b910c9e194432a8669175a1a0434f8205000e0b3c2eb85f30e4e1cac37e86c90b4a18ec0ca81e3084e2a540678c8b09d6146c1bc827e884f2eb4129819503c61cd402f805b009e0b4c213851b09d6139464581bb01a208ec533815713f1109e13f842706a6197a31dc05f00b629b455c80cf0211169605280a307020dcc18d8477867630c2003c05f00b61cf45d281e105f60bd453680070e7e1cec0848b3a87d7020c02f84490a5612a42fe81390e92127c1d6820900ba2b6457c83eb04a602e436b8727040a17cc55d85d717491126041800100be11dc5b0844888f309dc1be447780be11e405380970b42114423b85a5140912a60538097027216844ac845088f32d844b94477841200b402f805d00b61c1c57a80b912e611dc54f8adb023a2e44328865900be029c04b84510b4a340a23bc0b9005a017c053809700ba) (ReplayFast.packedGroup 6 0x16fc313477f85362f8a3bcc5f70e4e1bf428d47738c5e1ce23b2c1b30ec313942e98b448bb70a6c2ed86408eb71c8435182b90b622d123abccad057d054619d815107ea053413f84c90b86171c5b7832f0a2a09ac1db822b0cba006465e47558bda0bb2386c70d16791d3e2fb87210de21a8c2858471057d1ce619d814d0e711976042865d02c91d3603f874c821f11642f7810f092d1d3617d8242852b0a545e647498bbe188a3a2c5d30be91d0e0d9873f85360ae213fc33b04fd1cf61d38cd08e77128c48a473989921cde2dc860c8e6b0cd41558357065d1c6e2f682428e2f016c24e450384ea091a1d4c3a90a051c56218843d0b550546230815109911c4e1b485e90c4d096612c86268e2300043ad470d85362f02142c28518be02ba383c5e70b911c0e21884508dbf026c201457597860aec14d8856825b0b9c096820e867f0cfc2ba46dd8bf21c843518bc305760a6c42c463f8c7e17da36dcb8f0bf11b66201843108391b5e19f85908d97114467f46bb8696305235cc62d089116a619c821900362e9c3138403064e0db41cd8c7f010e16a234fc6b3027a303a34ec025002a0402348ccff04ea196e22381348037006c32d468388b600a2337c27506f919b65c385f28cd70a3412746698dfe1c32333c5d70be919860b281010196197e0c280ae8cbb0624080465b814e100a32ac3690ca9195e3188622801b13a42e9800c8cab17a4315465396fa2f9a09fc5d3027e32d2324c4ad1215190e5e085f888f70d6423d463f8e9a1c8231dcba70c5e16722fecc5306f916a6227841c8b4f0db42d045a58cc2272a2d1c5cb1879168631786270b3b16d4306459980320294118447b8c6211ea2c8c5cb188915fe1de851a8aef067c28a45758512093a2a5c0a5005115062ec8c4c8a57013420e45118d520aea287c983167913ae1db81d70a2912a60b880ae890b0edc20e42698d662cda0d1c1a304d208c223dc6290c4e179400244498bbe189a216c28b049d10ae3828cb4884f073c5e741db81ae076a05ac0b50e2904360b7810c80fb175403e420180aa08020dbc02f036d102e19d8c2e87e30d1462443ef8aba32e21f5c3451895079e31881e682b30a940ac43bb8ab230821c6c3430f050bde07d82f6871318bc2bf4317862e323a1c3c54b16ed0dee3168b7e863f09a45a340038a32000a16ac14d099509fe0a684c90b8e0cca036c06d00de303a13ec44304da02ba12cc5c10659095e0d9824084870aac17441e786be1bb20acc3370659050e2f38bf6827f1c0c2fb41358b3231e42fc410b854a0cdc1974005887a09b42a6858e8007000c002410989aa310a03ec4a308aa1212015c02b00f9034e28686f30b2d028e0ca825d03c1024e2e48725010313f4014407f83462dca03ec0b318c501861a18cdc8073156c27f83fb0a9d00b62e984e5199617d2006ca3f0be9001e28c86528003017402d8001000e00e4006807d00c20f8401683db07be29e454c8aa1082208244fe8a870166329c5518519040a29c4040865d0dbd018602d805900c2267a03ec05b00b2003401c800700ba028c0498951132612a403f870700fa0dd41c58995040a2644306871b082625e2049c3db0126029c04b8ce307b6034c049807d082601fc30640d387b6024c053809719c60f7c02d805d14ee27ec1028707041229bc1ba871b1509028e4f480388127016c295895e8123196c34181ba80fb016c21683db07be2a5a006c07d001a2fc401c40838d0e078a03fc38d0e0d01f600681390071013e23185c8801b029c04b800d08a21644000804f023a001c1ef83db07c201742d4807d15ee2b544f78b9104a610bc28c864f0db215da03ec0a7012e003467c8450801b0004027811d000e0f7c1ed83e10072017c02d8b2700fa126c3a2805d15ba006c00683b9060214bc3a78b210ef101f6003804f07be0f841ed8b27003600343b083bd077214bc3bc404f809e01861e284ad0f01013e01c800700fe034c00080cf00fa01644f184230106029c05280a3009e024408589d3021204d41678373063a01840498baf0cf611d423f89a118de2d740a689a680c301640008039019e01f4003807f13c6108c1eb89d90216274c041806112ae05bc67886190f0904d601c800700fe01644f18001019e01f421180830146025c0c883010e9d034e02e80591366094c069410980b20422085c059012201744d9804f04ba0b4c0b6866f021302f4069c209137d0246035806d12fe055c4d3408380ba01644d9804f07160e044df89d304a602f4169816d0cde1cd417e873680ff01640038097000201f4053807f12fe01ac01984510b42255c02e89b3019e029402780190c5e18340ac83470676269c114816719ae26e433c867b033219b400583bb021501fe02c8957010501f602c89570072001c0518097023601f44ec83d713c60e1c0c8407d80b2046c4ab80390146025c0c88ce7071a1e12031c5bf0b8e0bc2030c42300ba01644d980cf014a028c027801902c605641a3833b12fe269c114806b006602dc0b389b904b2066409f80d317ca274a01cc00100c2046c02c800700b600e44cb895d07be339467540398002018408e803900b2254c030811b000e29541eb8ce5139100e60308cf300ba01640308001023a26bc08d895319ca272434889a9032a00e40308001023a33b4067800700b2)))) (q (q (ReplayFast.packedGroup 6 0x2dbc1634485894212bc3e14387829a0cec1c3447f808e0592222c2770b2d024e009802301250e1e2e384610c8a004c04943058c5a0cec155836912ee25cc389837b060a0e1c2468706879f14e40004313875a0282111c35912f5008627b84f51325006e26a8c808003008400d8109108a008400d8001021224d2000c021003614bc000415184ee0a12000c10901860cec4ba80950aca157c02e85cd02a214541da800082a306ac5b7829902a101661da85148037159419d855f00ba11ec010814d0186006c1da80590446211449a852f0b9a00061e7831308a61c1c4c580010eb10c4e498800d125d088e23d80210aca0cec2af805d029a030c00d83b500b2051431885e70b9a0c4c155836912ee269418089930b920cb424682230caa14bc2c7809b032102de05b87d0886312b425887bc882331f42fa40598bce0cec2e185c509ee13c402c86710c320cb21e7c29b10f9006e0a680c30aca0cec2af805d0042173400d8577132613d422d85150e0e0a6449a81ab02a2211216ac5d309d228fc5cb41518c8604c62568902821b159404584848187159400a808b076e1b6205bc4af121902860988472812b171427b8644812704044d1407f895a21aa02cc14900ea1d341e787171325008623d8565067600840a680590c320cbc19885c70b8a0acc03b84cd0a96022c1db8ccd02c901662b2815105a9008623d85650676173401083b5076e157c318805916be0174388898b1326008c03f80930c22184c197815b108a02dc061841880bb01cc03c80950142325202cc71100b20cec654847b0c62157c01083b7076a264c02e807f044617a42f286110c26183c5bd831b07a205140c480af108a02dc22280c3888e0ca449a893311c2206413b8134816f0fb40618329126a17e43908701126632d4497405d8676262c4c9832d0c2601fa02cc02108f618c425b805d00b2016c679813b00021d0202ec33b076a0edc65489a508f618c42af8329096e262c4c9802300fe179430886130c1e0f4402e89a1065a19840a28223082202dc0c886df021902de19d811b03120a5c057841f016e10c4086ca4f151e2c5c5828b1d16222c7c56780cf1332146408640b7949e2a3c58c8af1160a2c745888a17019e05bc05b825508fe31d2208c085081a104422280ae934b0da42f4805d048501fe01184630e99017602e807f12bf262c1964329814a0ca2338c9a51325029625184ad11f9007e03a801f0c89025e0658b98804311ec318833b0abe159425b801b014a0084012801509ea26340808515063607e41038096814f2a3c56789cb15e2293c582825d05a6047405c8670812f26340128115096e025c05383f3894e0ca648684a11239029e5478acf1396293c58282d3023a1e7204bc4f508f618c419d85650b9a0db430980c1065217241d381570835006e04b801a80430cec2af856512be0294010802509ea1454102820707e6198409d815f0312029c4d3841c8cc3316c08c80a916f50fce00a802500420cec1b5836d023204ec0aa815f083610741f98660814b11ec2b2833b0db226c4039808b0b82184c052832c9363159436c89b100e6022c3a68992814f0cec20d841502ae11440568b7a8037029c00d8451082915de27b81c10a2902962bb80a50446264a4d8c33b0b86171c231851502922dba4d5c43b087a1d224d4c4e90ada15124d3c3f308a12696052822a93470cec0608175065d2686197833100ee262a4cec07500ee0cc24ccc34905a60cb403f8ace932b025404e819093270cec4c5802913230524322498d867625d40a4898c894f129c25584b311f9129e3de84a70f85263619d897512ee0514089495f8676257a4c5c2b1056600a24afc2ab06d217a44af832c931317dc4c1c5d70baa21724bdc331065e01dc2e0897a8183059406081908db31b6420d498197ba106a4bec27706ed25ee318835916f60cc44bcc26d0c4918062ea85d710e5152e0a6833b08f60fe430886190c02152c5bd497785560da42f4875705e125b605684e092d718c41ac86268abf17342af8bf28e9b173415884f70b9111ee2e6856519a90c162f182ab06760cb4197807f028a0524182435786ae31442f7874c818725b4061847b12d5197632e80ae92eb0aac1b4832e92e70aac1b4832c92d7207c4b5893b12bb06cc4ae8471197d25b6498856502a1024e2f2809292d7251440f8947127623a43168449036609dc389834917c2221a3c2c6a30dd11d26316874888f70cd423d86310f091b6e13b81b317c10afe36d82be92bf01fc5e5495d8366321467a895b8b5e30ea4acc6950e410a1e143820e860b0bc412183050225255e2f6877389fa17223abc07f06591916199832f04d608aa31dc349066116a65a185f28b4f17ac2e445a186021c6a285c7570a1515de2bb822a850b19142fa425999063302061c773050a168400d8403004e0e6c061858304561584317833b19aa09642dd85a718fe113c5cc40c388060e6c2b0862f003601e45a4836b06da02bc22780c30b5516862b0862f174e16d466a42858ac218bc3b9801b00f20ce460c863b0b42169c2da836b0b520a124aac0f10c7d15de27b857692a701341dc49518536290238dc1f10e35215e2f085c88ee715843b9478586b209623c1c4550c811e061558c5106ae178c17f807f05d11de61de84a70ef1053e0a7836d0992) (ReplayFast.packedGroup 6 0x1dae0bb80c08ed305940c28b9c8ecf17bc5cd4759811e10623abc9cb0056285a3a7c0fb05991d362608c2d096d1c6647684ad11991c5e0a384cc81b3036406d85c88137026c05581908e270abc174465f8312197a372c29d05362152371c461099119c62ae8221068e023c0e6824c883b114420e401d88d60962007c01d001d198625184b10f1118ee10282ca8c3f261c15c449389322ffc24945eb90ca1ee408388da824b0f6c092458384220fb42a34331887a0cc22bfc2590a171c84233868c894f041c54744a58766175c12c4425803e0b1a1e2c5f307631c4c3954357970e2cf2007c00f020232a21a9c56d0afd0d463428c4e86270cec1b68145065d0a861b585830c49088e1b58979065906d62748544835f256c28441358bd61724040c4fb01010256159850881270da42f48094803f06fc0e780288033116c630400180020cec00c813500320004496801f0032000404988e510360cec0a6801b12ea1cec300866d04ee129449e409380020cec0498135844605344964093800224b4472833b029a006c4ba810b0e76220c1a48c14803f00640498001127d006600c801b078a04d400f8357103206bc49841358032006c40c8135078a006400d8931108a06cc28585af18d906be422887d0366175c28541358032006c40c83c50032006c31d84a71262056410885cf062624cc21281ab16ce0bd421281af036a09dc3b3876b09ce21f42eb861f0bea09641a883530e421cac23583b108ce1c0434686c9026a09e450782a108421afa31dc01b094e0da41a485cf0c3e0c4c499461f84ee21f42eb8284894f006c470401f86760d6411181450036007a212c66116650f1600c801b07890ace37a842484870acc2fc401986760064111814d12220064253833b044605341e284a308aa090c43e861109ce24c2121c0190676088c0a68243108918462eb8950894f0d6419d85e9131a0bf404a424380320cec1118145029a0d6400fc2a502b218440cf8b6c8033006419d8243003e129c30f881f1232221c0d984a30e19187e30084e70a1606cc40787ef094611544a8450b8e9e11ac236850a803f006419d801f12ea0534422401f803220fc22a82430946175442584e70fca209c59e87210e32007c346424381260cec4a38823123a213c0d982431116129e1b485e9131a0c0404a401f8532007a252c62f060a16ec00fc14d003d0e1e2f982b39686326200cc5cf06260a94257833b0126006425288e10976263415984a71032244443e87c71266041c13b8386894b00641e2c09312690e1e5478209150d0c4e31783058ac2335200cc2a50eb20cec2e78093029a042c5b7833312ea19141b682cb0232006407380fb0626114c25d8211069210ac6348085019603241c38bf506090e1e42f888b10e61e741bc86e5167d0c1618287d10f661f0c2518c14860b0f141c38305182a23a21e2c4b1094a2472182c387014217e41d68721082e1c041824387904624744768949020e1c5a189c14d02160a942e7833b0ce2187c60e430587da283a158c18d015d090e14d84e708aa1d32049c2430126000449642438676090c0a6822284870004049892d0b960c1404980011106006c48a8313078a0004423829b08aa17740a68777070e1b8c3e48c1d01ce129408384cf05761e14241409385621e0404982431096207c443829b03662cc42fdc53312810ac60498931012623a4049881f067618cc4a28277029a090c42581b30b960c1400f8887056218ec5f0424381260c4c498409585561d5c1214093812a024c2e58305103221142fd887c812b0cec04a86330126238440c893304ee152c66189028a971bdc37886c90e1e0ddc2a585968eb30cec01189908e9b17745d9873e8e8319043778c9889c318b4224848509c11c6642281b3122221f439f85dd0efd1c5e13b8a868dd3177c316831902ca04cc2ff433180f21c62049c01b029a0cec11186e909ce0f142e58305056e053419d8093132a0a6415886e30662039c1a482bb0d421a8c361837910be23542ee87828dd30f142e58305029a139c1898387107e024c4138799183a17740838455094a0a64267868d0dd2120a1e7c29b01e20aea04ac33b054a0c2c1e780948567316c08a802305661912389c6c908f11b8e19d80c1015205d45bd46df89ce1512330c661193119c664686448cc31a6437b465d81f2022c0b243c597060cec0a6842b003e171c15884cd183a0cc403c84db06d60f140c480ae8cab1cfc6568c988bf70a6c246c1b318d90f3e0aa82c885630ac419383ce86270a9419d814d06251216316837b0886112200fc42b0676007c3228333065e004c00c802304d60db432e442b89b20fd426540938676024c32243cf86f609b4115431396de0c3c5b34095854a0c2c2464001879e0cec000814d054a2dbc16580fb012a042409840958002053419d82a516de02542b28515075a2d9c23d85fb02160b2c073855f0c32132c264852f07da114c1898473128e25244a1842b0dc504c624288fd094a1ef2010c6470d8d000623d862d126a04c42e6847b0c5a0004152833b003e030c3b480210cc224d42b286550625198622984550e0e244232ac47b0c5a07440004313854a0b2c28a80e7062518461ac8159045602b4136863102861384314454b8ad60d241bd44f188b61c1a257c30d07e1128622d85c8891b)) (q (ReplayFast.packedGroup 6 0x1a1428343a783662cc21cac4dd174d0b7e25887ce85bb12c43e24269853a084c192413189d215b420840d589f216142a8403b8a661f4401d84a50a621f3c29787c90bca03543e684f90b0a30241ca878b04d21ecc09886050c120d0c312862306360b7416f899b0b9214a41d3848b079909a63e685850a5e1f2429887cf007614cc3e884a509f2154410883950f1627843d385e50c620bec18386250f320d243298666826303543e685850a5e1f2429887cf007614cc3e884a509f2154410883950f1627843d3837502620bd4248879d04d21b0a098c52f0f9214cc3e8879909861c842fa85ad0261130e06a87cd0b0a14bc3e485310f9e00ec29987d1094a13e42a88211072a1e2c4f087a7053a179435186b317862f9c19280e7069204f43b5862a89230bd40e4879d03d6175c5dd439592ba1e6417a83070f3a1ecc16bc5d7076217d20f5c34b166e0ddc108850281ab14bc3e484e70a5e1f2429981310fa1020e13b854a807700ec29987d0807712942f287470e2200ec3e684f90b0a154460480830f32173c06a879d054617241d382d70c0a07aa16bc5cf18022e24024819f01b200a20f5c4f90b9e179415185c9094a1614604862309861f1a06ac0830f32129401d87cd0b0a13e42a885310f9e28942eb82110bea1c8434a86b3166e1e9c1108b670f1606ac599408380761f342c284f9094a1544108852f0f921794041879d0cce0a6c4ae87210f161acc11087a706422cdc1a48bf70f65020e01d87cd0b0a13e42528551042214bc3e4895d0f1608843d380d506922f9c35a86a5010503560f8858509f2035417341318f7a04c439084ad0bf104c63788c36807700ec0f58798807704c43c589bd007507ae01d852f0f921c6c273879d0cce175c14d857e833309642338640807714bc3e4803b19861ef2041c723010503562f285290c56124421f818117d500ee01d87990f4e1bdc37a86a90e4e020e5e1846d0bf100ee098878b00761e7415189d2807704c43c583430b9e1e9c29787c909ce129428b87c30dea330428481ab00760b1c0418b690f65020e14f85d7069617d4390871f0e561acc34686ab0d922cdc191839505ae07ac128819901aa020a3e1c5d70e4e17d2098c1310a5e1f242738a210f4e084c2358a2d0b5e175c2ea879d0f86287c3778509035606cc3cc8a2f868a300250fc12f143d28b61d6852f0f92139c29887cf094a17cc1c387210e4e06cc38086470f32151c1f68415088e2ce4512c7b30c6230a2510c2330a7e000238dc3690e35287e1098325027a04243e341318a5e1f2466086f50e4e1bbc37f84e70a7e287c3d382130a8e0fb43e389f70f8604c400b4a1f84660002252c52f0f9214cc3e885690f16156c3e6860b0f7a12b450f81ab03661e6450d84a50f39287e29787c90ab6090c3e646678cce1e720f5c2a3054a1e740f587a689ef110c27b4a1d8bce137c313499b888610ec6044803900623dc109889e80a30144029805713351c2666184ad0b51196634386590e11286e17a8c00942b01dc13689c6800710bc0014a0f8b1e110c3134a0d84da08c2505cb37069619324f7c63106c6189a048c03504760244384469b834a08a2191c29f06450ad60138025056a1c92037c06f04a208d434d497782e6030206ec0dd12ed0f560628190874310e41d083d4840315644f7405580a6015416d40838402020a504c03d041d281606b81148eb705fc08b444b81e233820d7c44b0b5a06ba225c75b0be91086210844a94031dfc01480f5059127fe4a8849c93fb12c43c547158ab61642379c5950de6141a2bdc7150af6153a4fdc44f176d27e619e82f318010136026891493ef13546034225844a0864000448f82e201d40658bb08787123c24581a4870b10a41cb83c2834f08b411481a70a9d0dfe1c2837f0c1927be2798550938b271436149ed8af215424f5cacf05a62c124f0c4f913c127a62e085bf029a307419d8c0a83bf077c28e49e7829a0cec19749c58d660a7419149af935e14644e249e58c5e1bb216bc29f06960b5a4f0c55d18210a8631782a093b7023c5f4474f868a1d3a275c56909d5256e2ad8cba889318b422445fd866e256a147c5fd17850a0e1478283015d11262ef862304e611224e9c343188d16362f2858d0c4927461a1860c939b0aa416449c781962ee24dec1c916cd26e62b48b4e8b03160460b49b787ea131a27bc26715e50d8e1b18361015d047652789cb023a2a3a269c551063e14a2175c07500f213320fbc2eb03ee0bc20f5c34b06ed070627b81c103d606a20bec4c7099a134c0be80ae80ff01fc44549b382e22e724d0c04b020117be0a580f302c912860148149134107662f784a0838f07640e349b189d2329211ec2130479269e11a8376934b08d45f3499980ea01dc199499395ce2bc411b8a16922b01e448a4991868a052407b8164930f261c56f8a1104722aca4c6c34b0645261e4c38235047628224c3ca01046e2ac24bdc0fb03211b8e0a586e292f31164663474d8e9a32da4bbc179022525ce0cf822e92b70a94164495182f20374088417b82f62e7248ac39b0051244617682e902fe044a0e3c345038d219624f849b06511e2610987ee8993051c26441c7838e1dfc07b82c88f0b1bfc2a2478387321dfa070c2ed01c217223c0c0f700511dfe15382a900511dde15682af0051) (q (ReplayFast.packedGroup 6 0x29ae35387050dbd2986388835f14c1074e2f481d294d306ac4be46d3853a096423886d294cf15a4047824c88cb119c2328cf716862e5a11ec23d0ded150622a8540808f011c5b845a186d216821d2c711074909fe091827e884b1c442124a398e2206fc00f84ff0c151246248854e943f161466449f98ab62d3460f49ed8bbe18b44f5c4c907b509fe388827f183a087430445458bca28e431183490ad60c842d8854493c313e42c285510c0633223c0c71101fe1e024eec023043a26ca1a9c4e906a5275e2728b970e421bc43e2846719ed02ce12f80b293ab0eb462e49d181e22e524e2c4550f89269e2b0868492af15b4222447d867611f23bcc20508ed1d8e104856e8e8f0d2c4d38b368e5b18bc2b08b8c8db3174c2b684aa8adf0d1c0478569049d0e4e2cb856d0ade0e4a1bcc34b06f11b3e4f58a8e8d37158c4e846998b8e1824113833288ff012c23f468f86c61e0a252c1f9094919de2a7855504da1a6a32cc0ad085d049e33680b9024d0b8e1718c2a884310841b189f88c9f24ec10988b4895301d4254423d8d3208f2217c65706e50e4e1c98057085e1b3a305c5c90c13118422f8028852f03241c182968b5f17d43908701095608d42a241318ba604c22cfc5d3095514062ae8501043e15422bdc33904421cb227bc3430ec509f603b827c816702cc0014335866a0cb217ec2f105fa0602250c4ad1015108e31284f70c4d001e58f8ab716322c440038ace88130bd462b43e9811e15a436c43e7839a287a1f2c13d07b90f8e1be866d0d8616bc67043e18b0a30221eec9c506f10f660cb819515850c8e1a58322872f0a746364395966a07cc1388200864f137463842af8b0a319a124ca470e8d076e12e89e083b3155c2bd417f819a167a0bec62f0c1505e6186860882a7155c4f6414f8bce0e52095c17902a5038619d84a0819f11640be40bb855e0382038c5d50ef101ae00881da80b7136c0a7403d855a255a01ac05b00ee067c06b8049005209ac5ba817f181a0c9c12481d90225001e003803d142d001e0ca8007175a193c01a80bb139619641058af0807b0654003868f0cee14642118b0b007a103458b403d832a001c34786770a3201ac3438057072e2eac4e580cf007901ae0ca80070d1e19dc28c806b00e2285c58b84091632108c2068b0a819f00fc0958a4f151e00dc067863c84730f8c11c83e107ba0f644eb43e387ca0fa41f383e313b90fa659183e913a90f961f28b24801300245874a638696296a3a3c7470001298617d87838c621e0a52fc19f1419297626c8ba694b70a7c16c46bf83de07c42c744ab98f617d2081c10502061afa253c4ab094d29662728c3687cb0f945954a5784de2cd419640478772011c20c4a558aca0fe41da841a8b3f10dc2cf4a5387fa180c2aa85530b86185426344d789ae13224f9c5e9122108ee02583b8846f08ec11b89f294a303240c844998932035c2494a4d844e06a2525c20f04df09bc0f94a4985f230020e9c35f03a51e0e3c18626948f156c66a4a4586b21e0c4b54a43869218aa087c4d5021d27c62ac89f08f8b0a7c346466b89aa1f12284c1b30cd5122e0d986f10d46122c2844a4193ea170c611461f853a187a210c3630842160251fc58b0c451e0e318839109ee189202fc05f0f051a76025869d077108ee03d823714d208ec53d4a3d81fe03dc0404a3b80960b9251cc5e50c4d0f6e5ac8626870b0f6c1c243c7809201140b24385878e0e1251bc21313511a0e06d8682946b0c3c4e94a318522075450f4a2b8af227e62f3862f0c49277e2ad8d00932f009c114822f04da00e24c2c3fd17f525f6186874e8cd71bc43518cc50a11048e07f81228397158c0e5866a8cc703fc23b460b8af218922bec57d17d910ee1a1877f05950c2619e830885e715a44e841f58686072450d41d3867a0a8c4fc82f303ea0e42091c1d308ed00864be80210b2d048603c843b0cc5047e301860b0721047608e811f1456048c4cb411f8242047c4c243e584720f944ef4a2d89f213cc29e41d989fe0762379c4e50de528961a182a901ee30ca4e8c5cf13a128862b68594943f159c28a49f587fa2ff23acc55b0ad20002399c5690eb11a4e2b684e90d2502fe01883e5017d02ee1ef80ba8847108c1eb873293e313cc28a459b8196166c21b8450892310ec24849e398aa18c466449e185a6078230dc61b0b9108ae1188b65045527662ad8c088b3f167c22849bd834a08c20c0c181022502ee05d8064933702f412f83df0005186630c8cd48a47148c65047cf8c5e02bc2c08ba7086a16aa11cc23913b20f7c593423987ae0f6c4f140b7886202da11bc237047208d44fa423793e208dc53547c793fa208a3e2c459183d10863178a1c817f02ec05f84208f870e6c1dc47a7904e1fbc0d988828f1703ec6544785842609dc5054773967a2df459b476d80e601dc64b47478ad2306239ac6670ed91a4e11e82130f0a1a4a391c07300ee327a38dc56500b9027e03b807505562daa04ec09f013a1d2c1b946858c6e30a2333c07700ea0cdc61a4653987e300c20c460983921d3a2d4c5e50ee5144666082590dee16bc2884599849a093c2cc8bc68aff16a4660450380ee01e45ea44c58686072412340c589aa1cc2020c0c50081130e1fb854e894b14a429e4491898a2d72245c5b1057110460a68734879b) (ReplayFast.packedGroup 6 0x20265318b371012084c4804621941e1892270c6ef0dfe1b7a0c1c18309c20dea0c1c18312da0dca270c5df0c5a188450780a909c10a2e140828b00b5202e2f285850c5505ce0b981168f9f137402d4423853a12321c1c6310706108a04ec35f013a0d8a3dec78300b60d8c2c647838bce137451f477f9366059213cc34104f105ee0bd8a1d17391dde39f875f83561c423aec72b03561d3636487108cd3084c2b689a90cd2111217cc5df0c5a1d2422482f907b51d061a58b8514b51ce61fe8a6e8e2319bc2b7413b8cca2e7c31541198276061408c46e38486212a369c347011e1da2368c34714cd1b2e2c7862a86a309dc255433592a225da17cc0ab0b1d013622a8350802f005c02683590c6209242dd85b5066a0c4c4b58625031a09f2026c2f900991b163178c408d331c4434c427d8e2209f2254c71109511a3e388868e8c171c4430546098e221822211c71108451ab638887828d1b1c4452242958e220a5221dc71108751a163888a3082431c4409046838e221a0a040c711010104d638881348cdb1c4451e457d8e2215f232fc7110f9d0ac638882b085231c4414846238e2228522e8c71112bd0a0e388828286c71c441b145b38e22271a247c711091d16063888a008a871c442c040e18e220382292c7110cbd033e38880ce8a431c4448a41c78e22071a284c7110efd120e3888776803f1c4400f44818e22262a213c711178d100e3888c7e85431c4436841538e22109a057c71116a1016e38880ae80531c44014404d802e013402d87110ac2179c150814f0c5e0cec124801b0b7616dc4cc8313015e113c0428b9908320e6c20183b902fa054c195847e80b71c44026862f002e0ca425b85610902240c3af833b049227a40a6873909b2016c1508975015e062418d896e89031cb40264467840616aa210c5cb071318b4124404d809a0be631685cb0492005a069c4ff09e1013602680170036240a026c8fd120a0ca400b87590676240c486814d0baa10ac0268001121215fc1d680970d9501360698c2308fe117c1dc4017809a14ec3888017009a1584481862f06822d3430682eb0b6a297417c818d08410be6481804d0c5e005c2b083410c1a0c440ec868511460ca425b89051212202c41c82130366259c4b98962802f240c451804d0c5e15840ec8b8d04d6241417c801712190be631784590bce13544fb84c9071230fc17c4017865223f44848839002e11542ea8b40802f005c47e426b8ac215e41fe898513be069c2de826b02f90fae5b1852886231c441a0862f17f231042da8a5d02fa06341b142f98e9a0f6a069c55b07fa26045b840c5827a0422026c711009a034c38a834112061b5c2ef88a3120a1d7c4058909062a1e0c273821306920d841af886b018a0a7c47e832108aa17742d940c58bbe18b422c84d5199e0c5c06281090b1e14944ff42e383563262069c90b119a240c02680d311fa18b42e5845909aa19ac66780c513da112435c858f0a4a148417140d391460134482862d0b9626e423a845505f21c7425c880b04ee0c4441c80d30ad60dec1a483ea86a313942ec835087d70ddc24586c286232e3417b83eb0e9e156c4358299035624242ee84e70e810be6405827706220d241a5837b10d615ac17c84451072122c387431186ee1b0c362848b0d5a20e418882f90f7a296c43540d3836609dc22280d30e1e11c4284404d809a2432232c56916d10e4e388808f19fe276c2478164809b013448541bd86ee041610882750495013648288a31206013408284d506521d7c47e834108aa17540de886b04f317a453041bd8be61c844eb87c5120e138c27389090b0a277a082c711020a0ca405b85e71926333c0c489ee820b328c318886b0bae275c2f989070e42287c48484e70afe119c3e2404d920a240c45181bd009a135425b84d5119a23f422a85d50be61c8439586b30d9229dc43581050c2a09e441c829d0da61a3448484e313bd09e62a1866c820b135447e85d50be61c84359872b0d9229dc4358455099e1c7c37384810906041441c829d1962190c0d980f110161ef4180896f1371041626a88fd0baa17cc39586c90e4e191c3ae85cf068a150c17b872f0f7a242413c8105072615fa0dec71906522834084829f0bae0d2c09e8bbc809b240c4518905009a181430181bd119a11942ea88fd0cd624242e88839196217e42388d048ba317442fc4465920a228c48185f308ca174441c86d312120ff41f045d18e561b2439386470bd2150c2cb83770ad6290a2a1c27703ea202a232c5f30e421bc448384e508ca313c34681ab053a286c41c41bd919a21ac59e87210e561acc3648a76809b013424f8329016e11642f3810f13d5013602685d10ba6175431186270ad60d2448388fd143e11642a18908809b1c442f987210e4e1cac46686b30c8e1b243718a7710d617a4311856b0b2a165c222844704ea202c67f856f0e6606f40264a7786962cdc1bb821104ea09dc125880a941b127c19480b7021e01fa4fdc1ab067d18ce1a086328deb1a9c37a8c4e83b318bc4dc85b5051a15bc125819f03b21c8e1188a0d04d618920ecc711068e18bc4dc828d0e46092c2db85b50ac215e40be81d9043616ac4fd862294eb18bc34d44d389f2134a38ac3410e291b5e2b486d694e707e44f94a6f8ab60f82536c5cb0c5a26e211ec23d1931))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc43340578be2260c2f98721097a1bc402b803b063614bc00b812502e6330c46b412599861ed202bc5f1130617cc39084bd0e4e191c37e86f100ae232c46c8cc309d2235c0dc82b703a214dc46e8a210ada065c28d8ab707be08344d64057930617cc38f86e70e4e1bf402b87b70f5e03be22a80eb89d200341de851f05a201f202bc9830be61c7c39081df0b9e17c425e87290ce61b9c35586e1020e05cc10481fd040a09ec29e850508aa01f402b84a70ef6233c1a2856f024a039c07580ef08ee0b2c44f88030b8e0a642e082a914b609740d28115155504960928472894f0adc4c185f30e4e191c37e872109d20ef43e288d31136065c23b8a0514e109ee29b81070be61c7c37387210de201f413d88cf198623ba13dc3bd002d077e2f884bd063605cc3db879508aa14a20dcc7b103ee20ca0cbc4e903be04c42b686d91442065c2d780bd04f6164c0dc417382e6129a24bc4970be515c64088161115914a627485da878313a42b883c10a35077e274857303bd14760ee88708a1f10bc66045078e3e1aac39086b30b4e20243c344f18ff2255c45444ef8fc2255c41e427f8c8e1bf4421895704fd091639586c9048913b639086b31026058400088ae897f000419340558ef620ec3df805511fd041609881050db1015639086a30e3e1cfc02a8b80849f1f4c48f8a63117d091e123824f166a28221c2c77710950c9e49287d914c6230a14bc79b06a61e5a13fc7e306a61fa2122c85308f21f9a0eec4e9026215b436c82110a3a09d412281dd141102761ac809c84cb32cc13f41d38c62074a12fc265052d040e2f3832680a7014c081403180620e12001c25f00051286250882289670e3434244ad933a17421a9c5d906a5071e0e389848933112c3dc42bf8bf21c7c355895d057e201224bc7210e021bc4248c4e719823264217c3ad035610b2074c88f12ba1fca02ac0370d560a6c02a80e8885b1b442c189da857f1e4400087f3102a298c3fe42bb909617e439086a30de210b415f850f057606ac44788950b62000428383ad0d2215ba216c6dd10950f2650281150552309a1b8c4b1095a1eba01dc03b03920dc41e1c76316cd021e2b4808708590dc601d830983921d8c126c1c913a60a9c1844231849e08c412643098da215bc118c281046100ee297803a85c7246c485419989ce06620c7c4fb09e10206171897c8077020401d82f503e20bdc15180d78bca0ba41b882ed068a035a040c5cf00760a8c00c82f503e21d9c2f282e906be26544bb403b8bca00ec19e83070e6a0204184818f06c61a3c27d858b079214a40fc897c8103020401d85e5060e1cd419e85f1097e005c21783c312ee0fe422f84c709b206343474425839e012c16643c3860e179419e868d0d5a2e7c19ac40315cd00ee000803b01020c342f884b7095e03ec4be82a90233081c08c403b8102005c2178335110e175c2f9871f0d56109401d4335866a220c3008708866b175c2f987210de2330c47282419036169c45a413b8ee622d2040c13b0482199c040424182760c3400b84ad068a12bc07d897d055232a40d5897704820fe44fb424188061da443e881900f6175c12089590be504ee2f2813b067a0c1c39a868d0c621ab43c1818d013904ee000813a85830a942e782e51476073c23b413b8bca17c42608995027625dc01283cb133104ee4ca85e5040a07f409d80270796126209dc345132a17942e782c10b86171c16587810352199409d83c30a510b061a289950bca12441608335092e137c26a8c650ed512461a285cf0b52260222bc4d5092110be259803a884b23a448c8a631171100e40c8931042622ca1b6c277103d0dae1b6836b08050d8e186850908490b6e26e836281db07b421740b584a202d2074c0e904b9002e2eb88470ee21dd449d870d0a1e17dc01b846901da1c8430886b309de13b400586390cf619fc0dd8233000222d4327826917ce05a40a042d9908e07dc3e4425d8d56041c16c82db032a09740f186870c7a13b422b8640884b160401184248953059404d84a88613073c07e8308885f08740d44159894620fa0a2c435086e10ba085c10b02b20514112805a8e63137c39848418bae174c446483190a220a4420883109d227120e5c4a310e502261a38089039525b62e9896c938f12c43ce49a189621f224bbc985039e06fc4bb499988b6124a24cc34512fa262c16580ff0d0612624c5c5c70552124a4c2c345071e0b3407f850893031e041654977868a1e0428482c892e714dc00b496d8baa175c43b495f851a25460e6856e922b07444be490b800225144758889104222ec2d3c2130ee515d6414879f01e215d20fbc5d7053632ba040c30d0b9e0a945b385fd037e073c07a80810b4d037606e81f685fb0bf4174490983a2286a06dc0db1341241e3c08408920b128c46a4903889e113402d42dd89460b7226bc56b13c90fae1f5884686cf116426b41a7834e154a1b2c0d705d90b861b2836700b5035e15182e10226035c16448fd894612c43cb43eb916a0fac3e4447d86d211f2221c443056102ee05d89108b4f1a0c2d3413588b604d2435cb81109520e60e4856e8923310c22c8491180d1256200854e892313044a8849b092a0f2c61f43eb89622742197c1c90ec508be1f58c08834b0694117417d8af2155c515817d17a217042de8491065d) (ReplayFast.packedGroup 6 0x19642f80558142019402a807d0bae17cc39586c9000204fc35d88c4827f04fc1a5836d06ed04fe23c87fc81d3000445c407d81d202840e4807c824f07241e140e9814201942eb85f30e561b2439086a3070903165bc87068143019447440558e5a01542eb80650be61cac36487210d661a8c425829b05720284062874700020f3c3d540c5879e1e42050c84b079e1ee202ac28d10720d1c2eb80650be61c8435185f110961cfc0d5853100a90196029806501d2028409f803b024e175c2f987270c8e1c8435980011216066c2d38323018a20620cdc19b116d04fe032852f027e028400081f7033b20bc2d387e4827f028403285f106360d1c2b381cd0a5e091c13a83568143175c07485f30e42019402980a10076049c3808001121620044738a371139049e2f885670eda07441a285e70982049c1048c39038e0b1c1cc898a824f07442b740a18bae17cc39086a3014220d2074c53700c902861e787b280cb0194093805301d202840008240814323cc050803b11de04fc1f689f711c5066e4ab87fa82e70a7c41641278e5a175c03280e900020faa074c5d70be61c843788cc3002d01960748065024b00ec07740e994ea019603280e9167a1cac36487210d461ddc4234089967a1c7c2eb808881d30194050803b11de041453a88f28143175c2f987210d461ed41e7883680ab0c6c02a40898536066203ecb3d0e9a1caa032c5d7092d015e26f87ce80ab0a342b1824680a70154029888680ab015401d896d00a617cc39586c900ae019403e881511b614dc23c892680fb019402a8057007625b402985f30e3e1b9c04487cd03a225b42f9871f0dce1aac2f8810714c601f425e81730a6e082405083bd097d028640688a7121e11dc13b8a05150d022601d85eb11ee01f41de88d080cb015402b81d1007625b402985f30e561b2439086b30686159c03288db03d622c44898071854a173c132861913cd01960298055007625b402b81d10ace17c425e87cd08aa08cc2f9871f0dce0adc083807d02e6082410681fd098a08ac4cf8a71150e29e405c802f04a606740db867f0d022eb432881e3077a019202bc055007625b4029805700e202244b685f30e421cac36480a10e3e1b9c355810700fa000400b83bd064d02863598925102a248427280950e8e000445840718be61c8447b88db11e2139422a87c50002228202bc0550076014c02b8925120201c4490405780a6015401d805701131f043ec87d500e30ecc016405780aa17c425e810703921b442b7822b04122a3a02ac0531096015402b80710f4221e407885d508aa21fc5c98b950142159414c8859075a0cec0a685770c8901c6029884b00ae01542eb829b0be61c8439586a309321b2429b83cf0fb611e43c8405780a6015c443405580a6212c02a80e91096175c2f987210d460afc1e787d480ab014c425805500ae1e8407882ba80af014c2fc872b0d921c84425829b09321d7c321405580a6212c298896d0be61c84370805510de1e8443c888f01e211541d9847280ab17c418d85310ac60a34029884b0536190c0d5824c80a7015c02a8053007625b42f987270c8e0224092853703ba25b42f987270c8e077c44284550be61c7c37387270dfa13a41e08071077a00345c585730a3e01f40cd816f03c21344345412581120914029408980a600ec4b685f30e421bc402a80171986220a029c0550be2015c18d85f90e4e191c044852f0a6e25b409281df03ba049c41587a300a62552093c5f90e4e1bf41a983c50fe1014e22a85f90e5219cc38f86e70e4e1bf439086e110561e8c3a888930fea03c427483c100e20ef40d681b1024e11cc2b9807d075e014a0eec86d0fd6255c43841258a5e25b429b85050bf21c9c37e81cd0ace049443d81dd10ed04962fc87270dfa25b409285f1097a2adc1198215049b0d1c1234215841607ec4e58acf005e06540dd867f175a079410a84e90ae601c2092c51d10d9022602a80890bf21c8435186f1002e330c0008574811317e439087010de217c425e831b00aa005c66188290f3e21d4078844b0baa18fc52785b103561a74216405580ae2cf4393808900aa00ec09281d1049a093c12e82e309da191c4ab880e84bb2cf438f86e70e4e1bf439086e101d609ec12e88b684f72cf438f86ab0b4e298c3c7425d88aa199c331847701ce03dc239829113a903ae22a85d701d5093e59e87270c8e141c00084f11149093602a8125048b09140e88762848b07445b3824c824b015401d808901df17c429e40558be212f402b80ef0a5e0224092805503ee17c418d8b3d048a2cf439386fd052e05cc13f41f7967a1c84351829b17020f3c23482d50f95015659e87270c8e1c8435185d700aa13a4277861108d22e02092c05701de2cf439586c9039a1c42077c5d7002e1c2416c40898a6e0494044803b00ae2cf438f86e70d561c9c37e87210d66175c4b980010e12093c0778570824b29d4044c057167a1c842eb85f1097a0c6c4b785370a62022400080170e1220c40fb862f024902262f884bd063614dc4b78089068e2f6c67f87c30e6508ae08a811718b61d6c06f8023015208aa0efc87b10ee255c3f641b9870e139c217857e832f1de42fe4125967a1c84359878d02c20c143d44057930617cc39086f100ae216c66188610a5e216c42e89830be61c9c37e886306a6)) (q (ReplayFast.packedGroup 6 0xfc19e805f010201940ea8a250ace01841c680af0e9e0e3c4c283990b82164402a40818c6e1a6a032c73500be05e402f8307007e0cf44bb81c913a60a24013802508b61704040405f83960c1c02f81c7067a074407a405f934e072c183803f067a017c16482c701ee03fc0328001074a049401f8307067a0b2407b80ff01d5049607f833d0b9e17842e4815503421a0a032c33d060e017c16480ff01ee0b1c0ce81cb007e173c07586350bc20e441728187031a057c032815319a6105a075c5cf0a7a04d44bb405f83160aa42e085c7033a072c183803f067a25dc09286350722061c0c680eb035a017c09f41ad8c6a17142e085c70d1e26ac08183aa8103020410780550a4e14f20cec203060e0e3c2e081cb070504fe16d849c824b01541e5853c80bf109402f40eb975227340884041808204fa01fc0eb007e0c1c075833d059a062c02040eb81d604760c584b881d703ac185871c81d706e44d3830701d6144c1da871b130903ae0c58307067a06e421289a70a7a1cd44bb839d073e0e6c0f181c901d607941cf839d004a009c2e78039035a148c152899681d7269c0dc830703160ca429e80eb07920cf421287350dd625dc1ce839f0736078c0fc85cf023a055416184cd0a4600e4092801703d6103c0ce41eb86fe1b3c44041e5824a1f420f1c38f0b820cf41668b6702aa057c26681e50ab6078a0f2c5cf067e19dc0f1c125126907864df8afd07be2bea0dcc1b9060e159419e81d1187106e631881b883bf08e400b41b983160fcc5c682f3134e0c1c0e5801712ee169429e84fb060e0cf45e981b9086610dc2df85c7094a0b1a083c107046d07765b183d3077503ae0f880ea8397199c3a541b997a6101c21983aa810318d42998080836f27c42908bd4835b14845fe419d9622263c4e5419984da08a20cac5510aa601e41d2413f807e0b32093c9ad157e0f7c55e40fd86c2197a07ac565076a30e2075c33d054617b4174835d054617b41b2408194960e42004c0090102341c4e440a18b8a0eaa044cc5907a61d22040cb0707ae270a03fc4e90ada176414f8455077a1bea03ec2670b1d01965ab84510b361962017c8ab116e0d4c451401d8ade1b4413189bc801b27dc08483f9029600a2005c00b001a221a00dc2710c49003600d802f122a002c2f8807f0016006c017801d000217e439086a3104e21543728bc308d214bc0068884803b21f429b8347011e1c6c52a801d03ae07142f78028803b17e439586c90ade09d41be885e8037002c2f8807f005e002c00d888309ce29a404a401b8016006c44188270f4e06ba00dc00b003a220c413887d03960d1c0d7801b035601f200ec5f90e421c04378888309ce143c04a400b80ca002c00e80010bae17d439586c906f222e2032c00b0bae00bc1a3801d0bea1c8435186b300ca023c0b2813d064624c420588b880cb039c07d886a803b23a4005c00b0102007403280010bae17d439086b301420224084813d06460b5c3fd40a18002175c2fa87210d6622ec0b08820810302041a3802f01d6019400580a10036175c2fa872b0d921c8435187770d66042409e8323105d02862eb85f50e561b2439086a30eee2112044c81902c222ca00ec537003a0d1401780fb00ca020400085d70bea1c8435980890bae17d438f87210de232640d582cb0532066200ec065010200042eb85f50e421acc00e8089916a058440d401d8bae0074044408180ca00bc2eb85f50e561b2439086a30eee02840bc884680cb02040ca8064810300bc03285d70bea1c84378808111c903ae1c6805901fa03d425983b506c501660ea8569059603ac2e2805881d707541c682cb087617142754065824e03ac0008065027e175c2fa87210e022004475889d0a5e28dc473413f8bae04fc2fa40eb824e00bc00580eb11c21c6c1b38ccf0212067404c8524833b023c2b48347199e006c0a584510b3204340e28052824f14dc09385d7000217d4032813f8e3e066447241278a6e03ae2eb85f50e42239438085f10e3206e2005c0a5001600bc48a80ea820b171415482a70a2a0ed41db802881d700bc075800b02f200042eb85f50e421acc09f8571007612bc0db829908aa0032005c0a5024e002c07581ad020a00040ce4105909a04142978848835b002c2eb80eb0bea1cac36487210d461ddc00081ad0a5e06de40e85a7116d06b62eb85f50e421a8c5c0871f09d211a42ed41278a6e002e0058159024e1cea005c00b011302242eb85f50e421c0438f81b9000220bc14f819883370a542d541738b8a295a075c90502e623542eb85f3119a1c7c37387270dfa03ac29788e6832b245401741738bae24142f987210e021bc446a88e508aa139c6608c990f8a0eb40d5889d085a000209fc5d70be61c843788080824f175c2fa87210d46049c5c0402f886200ba093c46f04b102862fa87210e02139c12c842f1689019614d817280ab1304249405399fe1484399402f80aa221c017803b00aa0194029885f0bf21c9c32387ef1112255c442405380aa00bc1a280530392049c03ec87d011e15a4667808706ce1662032c72d005f015401780010f3a215441380f1196100be02a80650bf21c841a382330be20c6c03e8505039a159c2978247098209d455b820b03f6272c567802f032a06ec33f8bad03ca028c2e9828480fb1c0437884911105) (q (ReplayFast.packedGroup 6 0xec2ad8cd50cce01ac0e7801f01ee054c1d2803907f60244025861702160b04042841a803f000c2e7803f054a12bc01d806b039e156c66a8667134605241d2801f008200e4048832b0c1e042c160809680d70a9419b8667000a173c23b866301ee0e940f589348077000c0e88b6700761d8c000403b800607445b383370cce00ec152812509e60ed40fe8a4d0f01000e39683450006242429e4003800a000c1a2806b061a0fc404082a7001a24d2035c003006b001422b89348007000c18485cf006a0a8c1a28a1b05ee000c48482f503f2025202fc2770d2501365318455053e192a01ac04d01f600fc00280030e5a00d44a1891d117a222c4a3807f12190136002872d000600fc1a28ca90076017c16482cd053206ac0358943009a2472035c8f502be32740b7405f840a00fc002872d00060d1418680d3126a173c16585c70b820aa405781a50322032406e403b83a2159408282ca8007000c01f8345026a07240bc8087011e15bc03586d0800700fc1a285cf026a1cbc00280f5000600ec07f80f701260e94013893507fa277c30a84cb02b608ec4ad403b868a18ec2ad83450b9e171c2e085c50552017c33b808b07fa1dfa001c03f068a173c07a830d065212ec09a872f0ab614140e8812509e607741da83b7041207f41068509059603dc3c08193000600ec1fe89df0c2a055426540038ab6183c046840d000506e627f8000836f11242c741a183f224420cac8bb11d62634444416f929a253c4a589a9034225320afc891129a23040b08824827715542a78589077d031622e80c4824f1cc414a401b83e609bc00d41158cca2e7c312410786e6188206ec115065212ec06e80af0182055c4c381070ffe07543fb40dd813626cc5ae80c1015205d436540d38f5a1f7c3c987a50f761e143ee40b383a623d2046c5bd0c1e153a025c60f0c3a05ba01ac8c90fbe23ec44c87411255001601f800503ea07241a1800b0aba1db401a85850a6202cc16384f7010e00e4284808d009602ee1f083f7083900d605d803501dd02ee53a800480d70a0410f84a901fe1e0401c83fb00d6276a059c32f000902be26d84c881230ffc2c3854e806b001401f81f5001615743b681c9024a0ed41db85090ec6274a002c0350a5e00d40e8800505ea28ba002c035007e002c09283b50a0607441db8509068a0b2c0af803503a225f401f800b0a0604941da83b70a120d141658781032603dc0e381fd036e17c42ac80b70a6e1304106820909e606e428280030b0e00145e984188007153c20280af000602445608aaf135a049c0598abc80072bfc4df8afb03c22b1c3668002815f28a4508897f144e288c4cd8a06809f1c9402740958bd227cc5bc80ba81270e940574061832a01dc1d28495005100d603085f1016e00d2032c5e906de07bc174406185ee018201dc3a5007617240138b5e80770e94014873d00c900d603082a30276173c17b8409071e024c2f681f10eaa00ec17484f9006a0aba049c061054604ec1c781bf068a0bdc2e780950cce241c2f4809312ea0da406980dc812b080c03082a302760e3c0d580f5125a08542d68094842b17cc1c387210de2313c49b420380c217a4151813b071e06fc20480ff01ee0bdc2e7820314e625e41d489f6801b324c0064203871e00fc2e789951471018609d803f001617c403080f5868a00fc09a80f483970c8c0e58b3683ef084452041e5894622aa0a8c55b0bca16144ec8b6309a504ee396803f05ea002c2ad830d0be201845c68151134224b4472888314a6084409d4151807e17c417a800b00c20c340f2837105be271c4fe83290bae0544335834b1165079601f82f50016156c2f88061171a079444485d7167a1c8445d86bb03ed079600585f90e42079444e81f70bae260c335887c83ef156c42f88e10cd60ff446a83e108aa239c27287c483cb17e439386470e421a5400581f703ca175c10141e58ab621f41fe8a5304221fbc13b81e51671080e3b9834b04220544529881883ef156c45987fb07fa294c13b8b39042207962238bc5047d078e33380ff01ee0e9416282a50b9e17942c281ad04b607f45194061866e173c36282a5066e199c2e78313095e078c5b38977037e01840698329097607920f6c4ff0bca161412d81f9146507960cc887d148e00e42c2861714ae1b3a0f1c7790b9e199c19b82a501fe03dc1d281eb10fa175c49985cf0cce0cdc15280ff01ee0e940f58819058a079413b81e309561e042b5803883d727a40a686990b91079633380ff01ee0e9416282a5095e00fc2e783710bf21c9c32381e30f02156c52380390ad6161c30b860f0b2a042c39284471731078e0fe8a4c83ab1d0440b41d38fae224446087411245072e108813d148106de27981a9036d03b627e80ec835b199c3c084f9035906e661f8bb50a9d06b60f68a4c833715f40cd40af815e00a20d0c8c1042620920cec7030835041e43487bb100e041c46f4199829a117c20084cc82ff116c42b416f865a152430640a18b8e028209fc97b0efd04d63c58994824b07444f8406b804e00941cf806b0392014c0bf856e81eb25dc075c4ff015f265c0204081839e3222035c55b00cb2ff40cc854e80c301ac088405f854a14244cb85c50082142202ac16f154d01061fd8bfc807f0c1c01f8041040e1d3a020c03f067a010201fc1d3060e) (ReplayFast.packedGroup 6 0xc2ad8ca90afa01bc00980110116197402f841907ee0ff402d8b9d050e05cc00f406f805e002c00c857d007214141dc806e80e3156c317807f0af2018401c84670a6208240fd83d1000d01be017800b16e2015a030c62f00fe15e40a78bf9024d017e045852a80bb087c368404787fa156c0234027833203aa00cc00300ba00bc02f800b0be214144ca855b0a7a0f841fb83fb0032254c5e98cfe8033156c1f083fb07ee17942c2808f068e15bc04381fb0516009c26f80bb003211fc1dc405d805e002c2ad85f10a0a017402f83470a7a161406a83e10a0200e410d83f700ca03cc07c802880bf141401785f10016156c02b83fd07c214f2002c55b0676001439b8c24800b0534002405790322574422402f800600ba02ac55b015a0fdc0d3855b07ee10dc20a403389b226da017c3410a0a18c4017856908ca326c2ce85bb00a202cc01940518c620d041ac8313044625ac221862480670d0431885690b3a326c1c18031849602442b7402f8682062c007818d030e18c401785610526150c2ce80fd0c4900be1a0818b001e06340c38631005e2d2c2ce8031001a023404e862480630d040c5800f0c6200bc2ce83830c1a02840c681870be2000408a80310f7a1414077403186ea12ec08b896f12c225a44b38381040a07f4128897112c625940b683d900c100be0c580a10c62156c3ac8031005e179c0a186270ad613542fc87210e02032420186de805f061c0c683410316003c31880310a0a00cc1c585f1097601c42fc87210de200bc02d800901dd00be3ac855b015a00bc116805102ae017c05683f500ad0146028855b0eb202b4116802f0a0a10ac02a805700bf105c1d6850d198206ac4c3881e80af0484198862880ab104c06b4051887e110431440338be22d5435640318eb2156c303818d0316061c31883750a0a0e0412f809d173e00c40aa81570066017c21e80c4806717c425d8071149e264c50b8ae715e200cc05a4031831a027420f87590ab62e7c12f838106c2181c1a0818b001e061c31883750a0a10ac07085e700ae017c08181450ad610f4028849d0936127c2fc80b90e4e191c018816501b6105a018c08b082600c2028c11101be034a018c1ab08ea12742e185c708ba116c0148055035207fc02880bf00de00c205cc2431261015605c805514c902e60b3816b152101be05e80b9139100c603789b515c62b940188ae0817f26ec5778aed15d2165c05f40e18eb2156c5cf85f10a0a12ec038833481bb13642c58cc8818b27dc3c1817b18ca031206bc20d03bd034e3c180c48193212c245881e81670d040c5800f031a061c2b4808f05120cfc125821b00b60fdc4ed87330b6600e44a940a18be21f1c4ae809589621e6200fc55b18ce153c112801e81270ff40a384ca811302240704091833e1c8a046c55b001a130a044c227095902061b781ef0dda099c107407f8aae3242038c66105ba257447e406b868e0e4a034c603011901661a1805880cb32a4292406183b60b4c177405f8bce137432b404f8ad606d2026c71303020b9a025c35f0bd21ab2020c579040100fe1a48be6807b0ff44ef89f5043e00a430484cd183e038c30d403b96022c0c1ef89c0806b140c006402f886e10d4314402789f208ba00fc3f700b500762708c9880332784405858513c500362c4858700b5002631883610b1900161fe8c230996170c30a89de8007001415286670006173c004818f001a0724076878108ed00362e78003000a0a94004818f001a11dc0d68000801b0014333820512ed002600185e5000a0a9419b86670b9e002433680ff001a07ac30581bf01da0002006c5cf000a000c2f282a50012199c33685c901ee013c231873d13b600340008004801b001415280030b9e078c0f68b668013065c002c0030a66000c00485cf001a001422c803d1926000c15185cf0032241a002c003001a0a8c2e7800905ea0064002876f12ed0036004801f09aa324c22c800d061a131c1fc8976801b00d4004c0030a66002415184af001a0024151800303e2035a004c0030bca007c006803f0b9e0d1409a8977004e009400a845f00120724017801c8013003401f8345026a25dc004874f01f6009425b81188013001401f8008805f16142ae8060803f001449a400d865e00fc00282f5061a002639680030a5e02cc0a8800901a6139c445891d117a23b42ee804c8013231c3ee88f912521d0444b4003807e173c001830f003e0d1409a897700120a940bf8a3503710026001830f007e007c1a2813512ee00340fa80f514920a8c2f0853b0a72173c38e801700ca1c9412d81f9040e0bb424487490b1e10dc004400d80060c3c01f801f068a04d44bb8015004a009c2f0853b0a72173c38e862d002e003425a8b8d0e5e0be426f8487020e02645ab8069005e04fa00fc003003e173c1c4401f80060c3c1a2801f0546178c17b8409149203dc0d0401f80060c3c38e801f01f612e2017c4130011007e01f80030a76173c1a2862d0e5e0be4267853913720c3c38e849f002e022465482cd059225dc0d585c70532007c1fc80a1099a0eb409e803b0a1a1bbc09786e70df200bc46a84551716239a017c195005e0c8c1928789110d00be01788b88077239449d881b116a24e402f893c803f060c17c40038006001400f856900e224d200fc0030002000c15285cf066e)))) (q (q (ReplayFast.packedGroup 6 0x1c0478003106a00b4474803d08e211ac658403d8a22330423682b2805b256c39c83ad005a239a015c007055600ac00180450422088401e81ab0ade0aac23e8313126624c4098892f0b42294201ec1af08fa2112015c2ab013e15a401e8045043208740388313051a0524481802b0add01161a386d1066606ac0a681af108900f604f808f1322048c01e8053038603bc368403d889a113c170810a804b006400d8007004a00f2021c003105d00f63a988b3011e0d1c0ec8003117620bc0d781ab0ade09d401e828b028e0d9c0b281e501ce0f8a01ec8b3199e0fd40f2865b0e65009600c801b000e023c1a38003004a21140d781ab0079009600c801b0006001c01282eb015e00cc02a804303561d844248739008a127c04a810f02b1010e01980af05d6010a02ac1af0356010e145856e804b006400d800708b200941948042804b116404781590bf21c8439586f10d921d7c286806f0089001e00388e5127e009402e88b500aa000c423405d800e11f44964055800e24b4021849f1342043c39d4043853a17e43ae8642804b001c49f88e5125a002c4418005116a000c0128846807b1b4401d821101ce1c440b2869f0d8500ee2b78275051d00de45e8025004f000c4274025869603b200dc0191046200440c804d0ff612842fc87210d66006c00c8819009a208c40080251036000c3f287fb053a128432181ab0a5e20742fc87210d661c7c65880370aca17342f485370e36009c28a83b700f2182c0c981c10376084433f8321064a19d41a78cd6804f174c27184690c81009641180030fca2064012881d0e72207c25085f90e421bc466085050766005a012c819009a1fec14e87450ba61394285802c80371fbc0e5800a803314ec00c8a6d100214cc01387ef004a18b400d4025809a1fec1a586b10395006e536801b0a72206a00dca6d103e00640268533100214ec01385df00aa041c29d801914da20042998027009a1fec41080030fca1fbc2ef801b01320f6c02c829d103a2cc40d585050ada0d2c2e58017016a2d5c01e83190bfe009409b803a804b000c6358273041e009402182b50771015605584db0171009e40e804d0ff6000c3f2829d10420c0c31680590e3a14e425c877d10362cc40d5802700460d241b7852507ba04f42154027809a009c1fe8055075a0ee403380810ab6012422386f30ad6069a02cc66b199e135405c405782961184611404d800a0002012cb1b004a2c4a00dc1e9003500f606981908057017c029402587ae2c32011c3030bc618b431285330e3a1ae424286bf00fa1354096804c803329b440c40158ade297c1254007868e159c2e6801909e61cbc00a802301b2001c3078550800f006400a8023017a03cc04d8537019615340e680190a6e02f400a802301e6026c065856f13e214e4297820903f62d4c2028b5b016e001a011c02309e613ac281808b00ba00a2011c3b500ad005600c867100b2008c05d801480470d1c047816502e2016400c850309e613ac2e6872f0ce202f429c803d0efe3194095802301ca172438385e90bca184c3078069072a0fbc1fb8525018a294425d83290636029a00cc567004a06140c48019021a00ac0e68347011e059420c86d10ade109c1fa89dd04620524029402b804a04a40998189011e159c00c841919fe0ed45e480f301161b440868053042e04840c2856f084e10e421e853910ca01aa00cc539012e00640154097839a1d8a015c0250a6e1c6c05481890236023c2b38233019200ac2b781fb033a01e43b384b706521d5a015c0bd0016009429b871b0152061408d808f04660324368856f04c61c2c0fd852f1286188c04b89cf0056286204bc9af0056025a064c08f068e144c04585ef07d102a61da84f507cd025e5098519140501ae10481fb000d00964af80bd013629b40018015004a02dc2608cff011e159c289856f050208240fd852f0b1e194c0034025817a032200ac0bd0ace009400a83b5012e0644054810100d5032e39980cb08a21cca077c21d044e0002076c0ed01ce2f0c35086a3025e1b0c0de8be681db023c1a383e502c9038e001884a81c320d442682770fc9037e4d28284817f173431880be81870edc4f880c2813b0bfc04e40db83661bd45df408b83ae071401440498832105404583b8808b06bc3714011808a012400883c70efe089424740d7800a0ff44ed80b281ab0d2408f40d382ea05dc35c40c981362f4a026c5e9009a1ae2062c60502ca05c41ea40bf86822f5a05ec28912a102ee012808f14aa1b4a05cc1b70e9102d662c83a107a20e8c26340b38aca13cc4f883fd027502b61a484d68143116400fc5cd09e6007a04ec3410095024627989f4811b15ac043c4f313bd01fe4708277103101e61da83b7090501c619c897480df0eb44ad401d8ada0072030c4b90d81016e26d8ca280af0fec4ed404781d6011a02ac95b00aa2f745b8401f87fa19da00cc20b040e15ba009c013011e0064017800b051a15ec0ec40138032004c227844d005e002c317801f06760c140be85bb06d5007e00c802f001609ac00180568027004c00180a1005e17c4009801900161304038401380260064017800b0be201841944013803200bc0058071005e002c00c81850312007c2988012803f156c3028163083201e41fb819a802700bc0058019026e04e40998189030a) (ReplayFast.packedGroup 6 0x9dc01581ab03620c0c38e80b50efa12e408d802f0d6e1b1c1bb8349069a0d3c1bd86b90046136c2ad80eb07fa003402480b1018e03344dd8aeb15da10a403686d4805f22d4496800911ca001411987050c8e28dc59c893b088e011a015c005001223945df86a30d8611e200cc5cb0c5a092400480050366313c37b86a9177e227404188ba802f000c0138015108e003c0048005046614ec42680e1002e152c52c4015802a006429980268033000c4244015800a00540d98019125e250c2e5862d003e0a745df861f0d4e0eb434b802b091a2502015c72f12b601ec0ae81f704ad007e0028233125e013445b4019800a08cc00c801f000201341b4858506f624d200fc53311790066002829d091a14cc49a8739128d005649f85331271001e00380190a62001400a895d0a6e24e200cc007000a08cc00c804d04d600544ae80030012174c2fa87210d461acc00f88e5116a2efc01580ad01bd007e29b80068033001400a895d0a6e24b2003c005002a257400c85f50bf2174c0528007005e24b2003c5f1000d0066002801512ba002411987210d461acc00f853f000200c401b8019113a084c0194037800a08cc29f80010be2002445d829d177e2f0c10982690642039c09e816901a20d2421581090282192425b86790d12028c01b86650d7e2b0a01bc5e90dda18ac30284db02ca1dac150830103de2b3a018c009000a08cc496893300fe1b64017c52f125d007e39586c9000a002400f88e108f224ca00fc7210d66001400a895d0bd208cc026803100660ec445d893d128a00bc6078be70aca1c6c1fe80570cd602cc00f831f027a0d24265807900c6136c5e5811280671c9c32387210d661a8c004889d11d62f0c6078be702d203440a0867d0d7a0d5413082550b2d00c60028233009a1c9c32387210d4625740048211005e006444e88e5177e08d42cb856b010e23a2017c93d0122251200cc72b0d9211e40024015800600141198845001e013400a884b04d619ac4268159076217e200ac5f100060014422800f003221341d880150bf10066001802f0e421cac3808018805f000c2fa85d30a62212200cc6c9001e304c0028233108a013441782130d5e27940278848802b001c0ac400f906a00260198015000a08cc0268019017e000c318803100120374007874b005e22d4441893b0bae084c655863101ba002435987010a8a136c158400f8682016c0c5800f056100ce00a80050466013400c8341017e18c401880330b7216fc2e3845908c22fd401b802f06be079c65182fd04e2188201bc005116a24ec49e8213026224e2019c019002a00141758279005e22d4441884112760a7c2fa82130e421acc3808325027a13341f6854709d224e2018c6310ab60ff40c689f916962d342a785550e2e09f2015c0050ba617d439087011362001449d87651095006e0018826803300640138315003600ac18e800504661d2c31987150032000c425884d104e0a7c018802b000a084c19086b70e0a00644d48533109100c631a834106920e442ef83828057006400a8005046601340214025800a08cc02688bc803302fc15b8341003224fc0128315002a0014119804d116a1c5449d82130682177c015803f0d5900ae1a082b7004a0274441818b0d6a1a941e787c8804b01d403986e9001d00661a08015003216440028233009a22f40128423128d00960128019031a00541a08591005a00ac51689de805b28b44fa402b802a01dc00684db012500961a08015003216440028233009a22f42118311128d006600281b3002a08cc00c804d0ab622f41cb894680331c540028233000206cc00c801b0bf6139c64c86f70d521b9415e847101e211a41e685330f96221418b85dd122d0076002823301d1006600281b3189e1bbc27285610466000400a8341062a063400c85df0efa027434788870066114c2ed4019862a00140d98c4f0dde04bc00c88bb053a084c11e832104ea035200cc315031a00140d98c4f0de21c3c37b86a90dde1bfc15b8015068215b451b8cb50b2e0fb413a811f0316003c3a1885500c20d6c0674015800a08cc0018845002a156c2b085650eb224c42018933125a06cc00c89350a660074497401992ba001200ac003108a001400a8935003224bc297895d125900660018845002a24d40028765017e24b200ac3410b2100160018019002a24d4002802b017a24b40478569108a27ec0d74015805a00ac00284110062079c012838b002900c60028037005500b60158005006200b401bc56908ca326c0c681870b6e00344ef4031800a00ac05e8019126a00bc496402d805615a400284650c62326c2dc85bb0b6a00cc0578051050600c2015c019000a208c015802f017e206a015c00505f60014012c3410006062c007804a80371df413c40198b96001431a8019062a14cc1a0881917de016408e871c80331b5c0024007893e043c05b40058032006c0038025002623b44458037111623b449a800700060014205884f128e039c32a8b8103561a8c2b786c30cdd009600c801b000e0094476802b128e24d40478569068e11f400185e9117a213c076829d069231b40d586d1046200ec0d182ad01e22f2c3e8402b926a001c047800512b622f41d6802b0dde000c3358739109e24744a1829d0a8100ae49a8cf70e72250a012c019003600ac012889d11c2)) (q (ReplayFast.packedGroup 5 0x1c00282330022000400788bb0ac20b3c004800b117a168c1a2882f0536123400e400f800a08cc0088001001e010c002800904660044000800f000e0b3c00588bd0a72001c14d800504660044000800f003a123445a400f800e0b3c00480110016001414f800f002600344768213002a0c841a4837b0ad6005c4728a6b0e85005e0048007059e004400580130a7223b200ac0050022004c00682130012001c167800b11da003c35a86b70d4a1c143a189a911ca14b400a4013801e00140088007059e002400582770696282c36d8213127614e44a3400f8026000c0074013800e004400282771416084c0714011802614e400c80110cd60014119804d04d6001c194801b1292005c45e401b8032004c0088005046601341fe8bd50422021c2b5826b000e175c3b98351117500660098011000a08cc2ad804d07fa2f5410880870ad6002413580030cd6001c167889d11d6003c29c88ed0652262439087270d66191c6078595027a111c265841909b6021401a401380221ce42ad8007059e0024002801b00320a7c00b801511ca004c1d388ed001e18b45c6401980221ce40028233009a09ac2ad8007059e007c45a8013117a18b400c8b8d105d006e002823300220134135855b000e0b3c00488bb11d624f40e580130d6a2524352862d0e862e3442640118ab6001c1678009000a238400888b30696006c4968013126a18b45c688450db614ec499401b800e0024470801111660d2c00282330036010410089330ad601fc010401b802222cc00488e1000e0014108801a8023002400382cf084224d4009892d00460044100402380120014119833b000e0b3c2108935002624b42af893300fe175c2b584aa8023089c112847b09e6140c2e6833b0ab600e42a783f70022120404480290626315430980d900ca0302008c0c30022043200dca0b04ee14dc499401784ee0d2c32681ca800f001c00d8005004a001c00b888904ee21f4004802b1116002c00983fd11060eec297856b0b3e008a015c02b0a66008a015c00710fa0014119804d10aa0a741d3853911050096003800910bd008e0038884802f001c29b8883002614ec44540158012239a006c00911d1001e003800d002a14e40134015801a14e400680150a5e250a00ac935004a0014119804d001223b4006853712921c6c13b80150d6e1b1c1bb8349002e19a44a340178a6e15942f480d701420ff402b802d00f2084418f8c0f17960bc409e81810995005649a8025001223b400287050c8e28dc222808d128d00360028015002e003449a893f01b60092006c53b0b9618b4124851700120014119801911ca24b445a893d00b2) (q (ReplayFast.packedGroup 2 0x2c00080171289000600680130002003c0028011000e0b3c004800b02c21ad43528743002a24f2006c013000e000414f800900220014006848d11c9005e29d8946802b14ec49f40138a6e003c00382cf001200440058539129100060078005046600440008007059e002400588bb117a004c29a88b48027) (ReplayFast.packedGroup 1 0x800f000a14ec001884c800b001c16780090022002c0134001801e001c16780090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20352 : (runProg 6 (evenMask 217) (s20352,get4 s20352 0) p20352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h80 h84 h100 h102 h106 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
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
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20352 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5240 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1007 84),Z6955,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1914,(R u126 Z3200 126)⟩,⟨⟨(R Z270 u38 38),(R Z5486 u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1209 84),(R Z7238 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2210,Z3489⟩,⟨⟨(R Z490 u106 106),(R Z5676 u100 100),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1428 84),(R Z7734 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2551 121),Z3803⟩,⟨⟨(R u71 Z749 71),Z6731,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u80 Z1638 80),(R u127 Z2859 127),(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5295 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,Z7017,Z1058,Z1058⟩,(R u7 Z1981 7),(R u127 Z3257 127)⟩,⟨⟨(R u71 Z326 71),Z5517,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1251 57),Z7283,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u42 Z2244 42),Z3563⟩,⟨⟨Z555,Z5803,Z555,Z555⟩,⟨(R (R Z1469 u30 30) u61 61),Z7787,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u116 Z2640 116),Z3859⟩,⟨⟨(R u65 Z845 65),Z6761,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u65 Z1698 65),(R u116 Z2916 116),Z4809⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7110,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u71 Z2022 71),Z3323⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5575,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1317,Z7563,Z1317,Z1317⟩,(R (R (R Z2294 u100 100) u106 106) u112 112),Z3614⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5843 u48 48) u112 112),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,(R u126 (R u78 Z1542 78) 126),Z2735,(R Z4002 u100 100)⟩,⟨⟨(R u84 Z894 84),(R Z6839 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1782,(R u121 Z2957 121),(R Z4845 u100 100)⟩⟩,⟨⟨⟨Z159,Z5437,Z159,Z159⟩,⟨(R u7 Z1149 7),Z7163,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2128 121),Z3384⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5625 u45 45) u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z7644 u28 28),Z1373,Z1373⟩,(R Z2449 u112 112),Z3708⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z6218,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,(R u127 Z1588 127),(R u126 (R u102 Z2812 102) 126),(R (R Z4594 u48 48) u112 112)⟩,⟨⟨(R Z938 u20 20),Z6866,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1827,(R u121 Z3047 121),(R Z5196 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5249 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6978,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u102 Z1954 102),(R u126 Z3206 126)⟩,⟨⟨(R u78 Z290 78),(R (R Z5491 u48 48) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1219 84),(R Z7250 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2222,Z3501⟩,⟨⟨Z514,(R (R (R Z5689 u48 48) u100 100) u112 112),Z514,Z514⟩,⟨Z1432,(R Z7743 u28 28),Z1432,Z1432⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3823⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z6741,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,(R u80 Z1646 80),(R u127 Z2866 127),Z4775⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5321,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z7033,Z1070,Z1070⟩,(R u7 Z1990 7),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u71 Z330 71),(R Z5529 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),Z7379,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2251,Z3570⟩,⟨⟨(R u80 Z573 80),Z5812,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1485,Z7814,Z1485,Z1485⟩,Z2665,Z3863⟩,⟨⟨Z859,(R Z6796 u28 28),Z859,Z859⟩,(R u65 Z1704 65),(R u116 Z2923 116),Z4820⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5398 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,Z7124,Z1125,Z1125⟩,Z2036,Z3337⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5584,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1337,(R Z7589 u28 28),Z1337,Z1337⟩,(R (R Z2344 u110 110) u125 125),Z3619⟩,⟨⟨(R u78 Z631 78),(R (R Z5850 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1553,Z2749,Z4042⟩,⟨⟨(R u84 Z901 84),(R Z6843 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1803,(R (R u121 Z2964 121) u125 125),(R (R Z4883 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5441,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1167 71),Z7203,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u46 (R u42 Z2143 42) 46),Z3422⟩,⟨⟨Z443,(R (R Z5634 u48 48) u112 112),Z443,Z443⟩,⟨Z1389,(R Z7689 u28 28),Z1389,Z1389⟩,(R u57 Z2518 57),Z3718⟩,⟨⟨(R u7 Z719 7),Z6518,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u127 Z1592 127),(R u126 (R u102 Z2818 102) 126),(R (R (R Z4622 u45 45) u48 48) u112 112)⟩,⟨⟨(R u84 Z944 84),Z6888,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1836,(R u127 (R u121 Z3057 121) 127),Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5279,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z6988,Z1023,Z1023⟩,(R u102 Z1963 102),(R u127 Z3243 127)⟩,⟨⟨(R u7 Z315 7),Z5497,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1224,(R Z7254 u28 28),Z1224,Z1224⟩,Z2233,Z3521⟩,⟨⟨Z540,(R (R (R Z5789 u45 45) u48 48) u112 112),Z540,Z540⟩,⟨Z1436,(R Z7750 u28 28),Z1436,Z1436⟩,(R u116 Z2598 116),Z3828⟩,⟨⟨(R (R u80 Z809 80) u112 112),Z6750,(R (R u80 Z809 80) u112 112),(R (R u80 Z809 80) u112 112)⟩,Z1654,Z2878,Z4780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5334,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,Z7095,Z1075,Z1075⟩,(R u71 Z2007 71),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z334,Z5555,Z334,Z334⟩,⟨(R u121 Z1279 121),Z7508,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u42 Z2258 42),Z3589⟩,⟨⟨(R u80 Z584 80),(R (R (R Z5819 u45 45) u48 48) u112 112),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1497 u125 125),Z7845,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u116 (R u84 Z2699 84) 116),Z3875⟩,⟨⟨Z881,Z6811,Z881,Z881⟩,(R u42 Z1720 42),(R u57 Z2946 57),Z4829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5403,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z7136 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2081 u100 100) u112 112),Z3352⟩,⟨⟨(R u1 Z392 1),(R Z5594 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z7598,Z1355,Z1355⟩,(R (R (R Z2425 u45 45) u48 48) u63 63),Z3647⟩,⟨⟨Z644,Z5962,Z644,Z644⟩,Z1558,(R Z2767 u125 125),Z4359⟩,⟨⟨(R u84 Z905 84),Z6849,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1815 u100 100),Z3018,(R (R Z4887 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5451 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z7211,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u46 (R u42 Z2154 42) 46),Z3428⟩,⟨⟨(R u42 Z456 42),Z5639,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1393,(R Z7693 u28 28),Z1393,Z1393⟩,(R u121 Z2535 121),Z3776⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6586,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u127 Z1598 127),Z2837,(R (R Z4649 u48 48) u112 112)⟩,⟨⟨(R u84 Z952 84),Z6903,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z1897 u45 45),Z3071,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5285 u45 45) u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R Z7000 u28 28),Z1051,Z1051⟩,(R (R u102 Z1974 102) u110 110),(R u127 Z3247 127)⟩,⟨⟨(R u71 Z321 71),Z5506,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,Z7268,Z1235,Z1235⟩,Z2239,Z3534⟩,⟨⟨Z545,(R (R Z5798 u48 48) u112 112),Z545,Z545⟩,⟨(R u84 Z1440 84),(R Z7759 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2632,Z3835⟩,⟨⟨(R u1 Z823 1),Z6756,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1689 65),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4792 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5356 u48 48) u100 100) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z7100,Z1082,Z1082⟩,(R u71 Z2016 71),Z3317⟩,⟨⟨(R u7 Z340 7),(R (R Z5568 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7532,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R (R Z2290 u100 100) u106 106) u112 112),Z3596⟩,⟨⟨(R u80 Z591 80),(R (R Z5838 u48 48) u112 112),(R u80 Z591 80),(R u80 Z591 80)⟩,(R u126 Z1535 126),(R u116 (R u84 Z2707 84) 116),Z3939⟩,⟨⟨(R Z886 u20 20),Z6825,(R Z886 u20 20),(R Z886 u20 20)⟩,(R (R Z1762 u100 100) u106 106),(R u121 Z2952 121),Z4834⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z7151,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2121 121),Z3373⟩,⟨⟨(R u65 Z421 65),Z5620,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z7613,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u127 Z2441 127),Z3661⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z6138,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,(R u127 Z1583 127),(R u126 Z2803 126),(R (R Z4482 u45 45) u100 100)⟩,⟨⟨Z910,Z6859,Z910,Z910⟩,Z1820,(R u57 Z3032 57),Z4894⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5477,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1202,Z7223,Z1202,Z1202⟩,Z2196,Z3445⟩,⟨⟨(R u78 Z477 78),Z5648,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1424,Z7713,Z1424,Z1424⟩,(R u121 Z2544 121),Z3784⟩,⟨⟨(R u71 Z742 71),Z6714,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u127 Z2853 127),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6910,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u102 Z1902 102),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5223 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z6961 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z1923,(R u126 Z3201 126)⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z5488 u48 48) u112 112),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1210,Z7241,Z1210,Z1210⟩,Z2212,Z3491⟩,⟨⟨Z497,(R (R (R (R Z5680 u45 45) u48 48) u100 100) u112 112),Z497,Z497⟩,⟨(R u84 Z1429 84),(R Z7736 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2556,Z3805⟩,⟨⟨(R u71 Z751 71),Z6735,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u80 Z1640 80),(R u127 Z2860 127),(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5296 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,Z7018,Z1060,Z1060⟩,(R u7 Z1984 7),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5525 u48 48) u100 100) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1265 121),Z7289,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u42 Z2245 42),Z3564⟩,⟨⟨Z561,Z5805,Z561,Z561⟩,⟨(R (R Z1470 u30 30) u61 61),Z7798,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u116 Z2644 116),Z3860⟩,⟨⟨(R u65 Z849 65),(R Z6769 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u65 Z1700 65),(R u116 Z2917 116),Z4810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5387,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z7114,Z1103,Z1103⟩,(R u71 Z2023 71),Z3326⟩,⟨⟨(R u71 Z363 71),Z5577,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,Z7574,Z1322,Z1322⟩,Z2332,Z3615⟩,⟨⟨(R Z625 u45 45),(R (R Z5845 u48 48) u112 112),(R Z625 u45 45),(R Z625 u45 45)⟩,(R u126 Z1544 126),(R (R Z2740 u54 54) u61 61),Z4014⟩,⟨⟨Z895,(R Z6840 u28 28),Z895,Z895⟩,Z1787,(R u121 Z2961 121),(R (R Z4869 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5438,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1158 71),Z7169,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2131 u106 106),Z3385⟩,⟨⟨(R u65 Z430 65),(R Z5626 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R Z7645 u28 28),Z1379,Z1379⟩,Z2507,Z3712⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z6386,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,(R u127 Z1589 127),(R u126 Z2813 126),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨(R Z940 u20 20),Z6874,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1829,(R u121 Z3048 121),Z5199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5251 u48 48) u100 100) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z6982 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u102 Z1956 102),(R u126 Z3208 126)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z5492 u48 48) u112 112),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u84 Z1220 84),(R Z7251 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2226,Z3503⟩,⟨⟨Z515,(R (R (R Z5690 u48 48) u100 100) u112 112),Z515,Z515⟩,⟨Z1433,(R Z7744 u28 28),Z1433,Z1433⟩,(R (R Z2585 u54 54) u58 58),Z3824⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z6743,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,(R u80 Z1649 80),(R u127 Z2868 127),(R (R Z4777 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5324,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z7043 u28 28),Z1072,Z1072⟩,(R u7 Z1992 7),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z5552 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),Z7489,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2252,Z3572⟩,⟨⟨(R u80 Z577 80),Z5814,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1487,Z7823,Z1487,Z1487⟩,(R u116 Z2693 116),Z3864⟩,⟨⟨Z864,Z6799,Z864,Z864⟩,Z1706,Z2928,Z4822⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5399 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R Z7130 u28 28),Z1126,Z1126⟩,(R Z2053 u38 38),Z3339⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5589 u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1339,(R Z7590 u28 28),Z1339,Z1339⟩,(R (R Z2345 u110 110) u125 125),Z3620⟩,⟨⟨(R u78 Z632 78),Z5855,(R u78 Z632 78),(R u78 Z632 78)⟩,Z1554,Z2758,(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u84 Z902 84),(R Z6844 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1805,(R u126 (R u121 Z2992 121) 126),(R (R Z4884 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z7204,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u46 (R u42 Z2147 42) 46),Z3424⟩,⟨⟨(R u42 Z444 42),(R (R Z5635 u48 48) u112 112),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨Z1390,(R Z7690 u28 28),Z1390,Z1390⟩,(R u57 Z2521 57),Z3754⟩,⟨⟨(R u7 Z720 7),(R Z6542 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u127 Z1594 127),Z2825,(R (R (R Z4623 u45 45) u48 48) u112 112)⟩,⟨⟨(R u84 Z945 84),Z6893,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z1839 u52 52),(R u121 Z3058 121),(R Z5210 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5280,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z6994 u28 28),Z1032,Z1032⟩,(R u102 Z1969 102),(R u127 Z3244 127)⟩,⟨⟨(R u7 Z317 7),Z5500,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1226 84),(R Z7256 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2236,Z3527⟩,⟨⟨Z541,(R Z5792 u45 45),Z541,Z541⟩,⟨(R u84 Z1437 84),(R Z7753 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u116 Z2602 116),Z3829⟩,⟨⟨Z811,Z6751,Z811,Z811⟩,(R u1 Z1663 1),Z2888,Z4782⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5343,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z7096,Z1076,Z1076⟩,(R u71 Z2010 71),(R u126 Z3301 126)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5559 u45 45) u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),Z7518,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2262,Z3591⟩,⟨⟨(R u80 Z585 80),(R (R (R Z5820 u45 45) u48 48) u112 112),(R u80 Z585 80),(R u80 Z585 80)⟩,(R Z1498 u125 125),(R u116 (R u84 Z2701 84) 116),Z3881⟩,⟨⟨Z882,Z6814,Z882,Z882⟩,(R u42 Z1726 42),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4831 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5409,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z7140,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2083,Z3353⟩,⟨⟨(R u1 Z398 1),(R Z5595 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z7605,Z1358,Z1358⟩,Z2438,Z3649⟩,⟨⟨Z651,(R Z5990 u28 28),Z651,Z651⟩,Z1559,(R Z2769 u125 125),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨Z907,Z6852,Z907,Z907⟩,(R Z1816 u100 100),(R u57 Z3020 57),Z4889⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5474 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z7217 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R u42 Z2160 42) u58 58),Z3437⟩,⟨⟨(R u78 Z467 78),Z5640,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1421,Z7698,Z1421,Z1421⟩,(R u121 Z2538 121),Z3778⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6602,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1600,Z2838,(R (R Z4650 u48 48) u112 112)⟩,⟨⟨Z969,Z6905,Z969,Z969⟩,(R u102 Z1898 102),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5292 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,Z7002,Z1053,Z1053⟩,(R (R u102 Z1975 102) u110 110),(R u127 Z3254 127)⟩,⟨⟨(R u71 Z322 71),(R Z5509 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z7272,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2240,Z3545⟩,⟨⟨Z546,(R (R Z5799 u48 48) u112 112),Z546,Z546⟩,⟨Z1443,(R Z7762 u28 28),Z1443,Z1443⟩,(R Z2634 u52 52),Z3841⟩,⟨⟨(R u1 Z825 1),Z6757,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u65 Z1692 65),(R u116 Z2910 116),Z4796⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5358 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z7101,Z1088,Z1088⟩,(R u71 Z2018 71),Z3318⟩,⟨⟨(R u7 Z341 7),(R (R Z5569 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7547,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2291 u106 106) u112 112),Z3610⟩,⟨⟨Z596,(R (R Z5839 u48 48) u112 112),Z596,Z596⟩,(R u126 (R u78 Z1536 78) 126),(R u116 (R u84 Z2710 84) 116),Z3986⟩,⟨⟨(R Z887 u20 20),(R Z6829 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1767,(R u121 Z2953 121),Z4836⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5431 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z7153,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2123 121),Z3375⟩,⟨⟨(R u65 Z422 65),Z5621,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z7614,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u127 Z2443 127),Z3663⟩,⟨⟨(R u78 Z683 78),Z6142,(R u78 Z683 78),(R u78 Z683 78)⟩,Z1584,(R u126 (R u102 Z2806 102) 126),(R (R (R Z4486 u48 48) u100 100) u112 112)⟩,⟨⟨Z915,Z6863,Z915,Z915⟩,Z1822,(R u57 Z3033 57),Z4898⟩⟩,⟨⟨⟨Z247,Z5478,Z247,Z247⟩,⟨(R Z1203 u20 20),Z7227,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2198,Z3446⟩,⟨⟨(R u78 Z478 78),Z5650,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1425 84),Z7714,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2547 121),Z3786⟩,⟨⟨(R u71 Z745 71),(R Z6721 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2854,(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6912,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u102 Z1903 102),(R u116 Z3115 116),(R (R Z5228 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5243,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6964,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u102 Z1951 102),(R u126 Z3203 126)⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z5489 u48 48) u112 112),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1212,Z7243,Z1212,Z1212⟩,Z2213,Z3498⟩,⟨⟨Z500,(R (R (R Z5687 u48 48) u100 100) u112 112),Z500,Z500⟩,⟨Z1430,(R Z7737 u28 28),Z1430,Z1430⟩,Z2560,Z3806⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z6738 u28 28),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,(R u80 Z1642 80),(R u127 Z2862 127),Z4722⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5301,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,Z7019,Z1064,Z1064⟩,(R u7 Z1986 7),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u71 Z328 71),(R Z5527 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),(R Z7356 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u42 Z2246 42),Z3566⟩,⟨⟨(R Z570 u28 28),Z5807,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7799,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u116 Z2645 116),Z3861⟩,⟨⟨(R u65 Z854 65),Z6772,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u65 Z1701 65),(R u116 Z2921 116),Z4811⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5390 u45 45) u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,Z7120,Z1123,Z1123⟩,Z2024,Z3333⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5581,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1328,Z7581,Z1328,Z1328⟩,Z2336,Z3616⟩,⟨⟨(R u78 Z628 78),(R (R Z5847 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u126 (R u78 Z1545 78) 126),(R (R Z2741 u54 54) u61 61),(R (R Z4022 u48 48) u112 112)⟩,⟨⟨Z897,(R Z6841 u28 28),Z897,Z897⟩,Z1788,(R u121 Z2962 121),Z4870⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5439,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1163 71),(R Z7178 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u46 (R u42 Z2137 42) 46),Z3386⟩,⟨⟨(R u65 Z431 65),(R (R Z5632 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z7646 u28 28),Z1386,Z1386⟩,(R u57 Z2509 57),Z3713⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z6434,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,Z1590,(R u126 (R u102 Z2815 102) 126),Z4602⟩,⟨⟨(R Z941 u20 20),Z6878,(R Z941 u20 20),(R Z941 u20 20)⟩,Z1831,(R u127 (R u121 Z3055 121) 127),(R (R Z5201 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5254 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6985,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u102 Z1957 102),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u102 Z292 102),Z5494,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1221 84),(R Z7252 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2228,Z3505⟩,⟨⟨Z519,(R (R (R Z5691 u48 48) u100 100) u112 112),Z519,Z519⟩,⟨(R u84 Z1434 84),(R Z7747 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3826⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z6744,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,(R u80 Z1651 80),(R u127 Z2869 127),Z4778⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,Z7048,Z1073,Z1073⟩,(R u7 Z1995 7),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z332 71),Z5553,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z7494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u42 Z2256 42),Z3575⟩,⟨⟨Z581,(R (R (R Z5817 u45 45) u48 48) u112 112),Z581,Z581⟩,⟨(R Z1495 u125 125),Z7827,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u116 Z2694 116),Z3866⟩,⟨⟨Z869,Z6802,Z869,Z869⟩,Z1712,(R u57 Z2939 57),Z4824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5400 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R Z7132 u28 28),Z1127,Z1127⟩,(R u102 Z2059 102),Z3341⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1340,(R Z7592 u28 28),Z1340,Z1340⟩,(R (R Z2346 u110 110) u125 125),Z3642⟩,⟨⟨(R u78 Z635 78),Z5858,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1555,Z2761,Z4238⟩,⟨⟨(R u84 Z903 84),(R Z6845 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1813 u100 100),(R u126 (R u121 Z2996 121) 126),(R (R Z4885 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5449 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z7208,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u46 (R u42 Z2149 42) 46),Z3425⟩,⟨⟨(R u42 Z450 42),(R (R Z5636 u48 48) u112 112),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1391,(R Z7691 u28 28),Z1391,Z1391⟩,(R u57 Z2524 57),Z3756⟩,⟨⟨(R u7 Z722 7),(R Z6550 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u127 Z1595 127),Z2826,(R (R (R Z4624 u45 45) u48 48) u112 112)⟩,⟨⟨(R u84 Z947 84),Z6894,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1871,(R u121 Z3059 121),Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5281,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z6996 u28 28),Z1046,Z1046⟩,(R (R u102 Z1971 102) u110 110),(R u127 Z3245 127)⟩,⟨⟨(R u71 Z318 71),Z5503,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1227 84),Z7258,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2237,Z3528⟩,⟨⟨Z543,(R (R Z5796 u48 48) u112 112),Z543,Z543⟩,⟨(R u84 Z1438 84),(R Z7754 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2611,Z3830⟩,⟨⟨(R u1 Z814 1),Z6753,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u1 Z1668 1),(R (R (R Z2899 u52 52) u54 54) u64 64),Z4786⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5345 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z7097 u28 28),Z1077,Z1077⟩,(R u71 Z2012 71),(R u126 Z3303 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5566 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1282,(R Z7526 u28 28),Z1282,Z1282⟩,Z2278,Z3593⟩,⟨⟨Z588,(R (R (R Z5821 u45 45) u48 48) u112 112),Z588,Z588⟩,(R u126 Z1530 126),(R u116 Z2703 116),Z3895⟩,⟨⟨Z883,(R Z6819 u28 28),Z883,Z883⟩,(R u102 Z1744 102),(R u121 Z2949 121),Z4832⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5424 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z7145,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 (R u42 Z2086 42) 57),Z3357⟩,⟨⟨(R u1 Z405 1),(R (R Z5618 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1361,Z7608,Z1361,Z1361⟩,(R u127 Z2439 127),Z3651⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z6002,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,(R Z1578 u63 63),(R Z2770 u125 125),(R (R Z4442 u48 48) u112 112)⟩,⟨⟨Z908,Z6856,Z908,Z908⟩,Z1817,(R u57 Z3021 57),Z4890⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5475,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z7220,Z1182,Z1182⟩,Z2189,Z3441⟩,⟨⟨Z469,Z5641,Z469,Z469⟩,⟨(R u84 Z1422 84),Z7705,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2541 121),Z3780⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6614,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1606,Z2848,(R (R Z4651 u48 48) u112 112)⟩,⟨⟨(R u84 Z997 84),Z6906,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u102 Z1899 102),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5293 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1054,Z7009,Z1054,Z1054⟩,(R (R u102 Z1976 102) u110 110),(R u127 Z3255 127)⟩,⟨⟨(R u71 Z324 71),(R (R Z5514 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z7273,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2241,Z3546⟩,⟨⟨Z548,(R (R Z5800 u48 48) u112 112),Z548,Z548⟩,⟨Z1447,(R Z7763 u28 28),Z1447,Z1447⟩,(R Z2635 u52 52),Z3854⟩,⟨⟨(R u1 Z827 1),Z6759,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u65 Z1694 65),(R u116 Z2911 116),(R (R Z4806 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5360 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7102,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u71 Z2019 71),Z3319⟩,⟨⟨(R u7 Z344 7),(R (R Z5570 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7548,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2292 u100 100) u106 106),Z3611⟩,⟨⟨Z599,(R (R Z5840 u48 48) u112 112),Z599,Z599⟩,(R u126 Z1539 126),(R u116 (R Z2713 u100 100) 116),Z3990⟩,⟨⟨(R u84 Z891 84),Z6832,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1773,(R u121 Z2955 121),(R (R (R Z4842 u48 48) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5434,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z7154,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2125 121),Z3378⟩,⟨⟨(R u65 Z424 65),Z5622,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z7623,Z1368,Z1368⟩,(R u127 Z2444 127),Z3668⟩,⟨⟨(R u78 Z686 78),(R Z6194 u28 28),(R u78 Z686 78),(R u78 Z686 78)⟩,Z1585,(R u126 Z2807 126),(R (R (R Z4487 u48 48) u100 100) u112 112)⟩,⟨⟨Z917,Z6864,Z917,Z917⟩,Z1823,(R u57 Z3034 57),Z4899⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R Z5481 u45 45) u48 48) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1205 u20 20),(R Z7228 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2204,Z3447⟩,⟨⟨Z480,(R (R (R Z5673 u48 48) u100 100) u112 112),Z480,Z480⟩,⟨Z1426,Z7723,Z1426,Z1426⟩,(R u121 Z2548 121),Z3789⟩,⟨⟨(R u71 Z746 71),Z6724,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2855,(R (R Z4660 u48 48) u112 112)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6913,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u102 Z1905 102),(R u116 Z3117 116),Z5231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6967,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u102 Z1953 102),(R u126 Z3204 126)⟩,⟨⟨(R u102 Z289 102),(R (R Z5490 u48 48) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1215 84),Z7244,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2220,Z3500⟩,⟨⟨Z503,(R (R (R Z5688 u48 48) u100 100) u112 112),Z503,Z503⟩,⟨(R u84 Z1431 84),(R Z7741 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3818⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z6740,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,(R u80 Z1644 80),(R u127 Z2865 127),(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5320 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z7027,Z1067,Z1067⟩,(R u7 Z1987 7),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u71 Z329 71),(R Z5528 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),(R Z7359 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2250,Z3568⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5811,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1484,Z7808,Z1484,Z1484⟩,(R u116 Z2649 116),Z3862⟩,⟨⟨(R u65 Z856 65),Z6775,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u65 Z1703 65),(R u116 Z2922 116),(R (R Z4819 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5397 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,Z7121,Z1124,Z1124⟩,Z2030,Z3335⟩,⟨⟨(R u71 Z367 71),Z5582,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1336,Z7584,Z1336,Z1336⟩,(R (R Z2342 u110 110) u125 125),Z3617⟩,⟨⟨(R u78 Z629 78),(R (R Z5848 u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,(R u126 (R u78 Z1546 78) 126),(R (R Z2744 u54 54) u61 61),(R (R Z4024 u48 48) u112 112)⟩,⟨⟨Z899,(R Z6842 u28 28),Z899,Z899⟩,Z1791,(R u121 Z2963 121),(R (R (R Z4876 u45 45) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5440,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1165 71),Z7181,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u46 (R u42 Z2141 42) 46),Z3388⟩,⟨⟨Z440,(R (R Z5633 u48 48) u112 112),Z440,Z440⟩,⟨Z1388,(R Z7648 u28 28),Z1388,Z1388⟩,(R u57 Z2512 57),Z3716⟩,⟨⟨(R u7 Z716 7),Z6478,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1591,(R u126 Z2816 126),(R (R (R Z4621 u45 45) u48 48) u112 112)⟩,⟨⟨Z943,Z6880,Z943,Z943⟩,Z1833,(R u127 (R u121 Z3056 121) 127),Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5278 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z6987,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u102 Z1962 102),(R u127 Z3242 127)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z5495,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1222,(R Z7253 u28 28),Z1222,Z1222⟩,Z2232,Z3506⟩,⟨⟨Z529,(R Z5702 u100 100),Z529,Z529⟩,⟨(R u84 Z1435 84),(R Z7749 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u116 Z2589 116),Z3827⟩,⟨⟨(R u80 Z801 80),Z6747,(R u80 Z801 80),(R u80 Z801 80)⟩,(R u80 Z1652 80),Z2874,Z4779⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5333 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,Z7088,Z1074,Z1074⟩,(R u7 Z1996 7),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u71 Z333 71),Z5554,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z7497,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u42 Z2257 42),Z3579⟩,⟨⟨(R u80 Z583 80),(R (R (R Z5818 u45 45) u48 48) u112 112),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1496 u125 125),Z7829,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u116 (R u84 Z2696 84) 116),Z3868⟩,⟨⟨Z871,(R Z6808 u28 28),Z871,Z871⟩,(R u42 Z1714 42),(R u57 Z2941 57),(R Z4826 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5401 u48 48) u112 112),Z88,Z88⟩,⟨Z1128,(R Z7133 u28 28),Z1128,Z1128⟩,(R u102 Z2072 102),Z3351⟩,⟨⟨(R u1 Z389 1),(R Z5593 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z7593 u28 28),Z1341,Z1341⟩,Z2401,Z3645⟩,⟨⟨Z641,Z5860,Z641,Z641⟩,Z1556,(R Z2766 u125 125),(R (R Z4342 u48 48) u112 112)⟩,⟨⟨(R u84 Z904 84),(R Z6847 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1814 u100 100),(R u126 (R u121 Z2998 121) 126),(R (R Z4886 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5450 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z7210,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u42 Z2151 42),Z3427⟩,⟨⟨(R u42 Z455 42),Z5638,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨Z1392,(R Z7692 u28 28),Z1392,Z1392⟩,(R u57 Z2525 57),Z3775⟩,⟨⟨(R u7 Z723 7),(R Z6554 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u127 Z1597 127),Z2829,(R Z4644 u45 45)⟩,⟨⟨(R u84 Z948 84),Z6897,(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z1893 u38 38) u45 45),(R u121 Z3060 121),(R (R Z5215 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5283,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1050,(R Z6997 u28 28),Z1050,Z1050⟩,(R (R u102 Z1972 102) u110 110),(R u127 Z3246 127)⟩,⟨⟨(R u71 Z319 71),Z5504,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,Z7267,Z1232,Z1232⟩,Z2238,Z3531⟩,⟨⟨Z544,(R (R Z5797 u48 48) u112 112),Z544,Z544⟩,⟨Z1439,(R Z7755 u28 28),Z1439,Z1439⟩,Z2613,Z3833⟩,⟨⟨(R u1 Z817 1),(R Z6754 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u1 Z1672 1),(R (R (R Z2900 u52 52) u54 54) u64 64),Z4790⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5346,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z7099,Z1079,Z1079⟩,(R u71 Z2013 71),(R u126 Z3305 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z5567 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,(R Z7527 u28 28),Z1288,Z1288⟩,(R (R (R Z2289 u100 100) u106 106) u112 112),Z3594⟩,⟨⟨(R u80 Z590 80),(R Z5828 u45 45),(R u80 Z590 80),(R u80 Z590 80)⟩,(R u126 Z1533 126),(R u116 (R u84 Z2705 84) 116),Z3915⟩,⟨⟨(R Z885 u20 20),Z6822,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u102 Z1757 102),(R u121 Z2951 121),Z4833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5425,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z7146,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2097 57),Z3372⟩,⟨⟨(R u65 Z415 65),Z5619,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z7612,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2440,Z3656⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z6014,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,Z1580,(R u126 Z2800 126),Z4462⟩,⟨⟨Z909,Z6858,Z909,Z909⟩,Z1819,(R u57 Z3022 57),Z4892⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5476,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z7222,Z1197,Z1197⟩,Z2194,Z3443⟩,⟨⟨(R u78 Z472 78),Z5643,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1423,Z7708,Z1423,Z1423⟩,(R u121 Z2542 121),Z3783⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6638,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2850 u63 63),(R (R Z4652 u48 48) u112 112)⟩,⟨⟨(R u84 Z998 84),(R Z6907 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u102 Z1900 102),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5294 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1056,Z7016,Z1056,Z1056⟩,Z1977,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z325 71),Z5516,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z7274,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2242,Z3550⟩,⟨⟨Z550,Z5802,Z550,Z550⟩,⟨Z1461,(R Z7765 u28 28),Z1461,Z1461⟩,(R Z2637 u52 52),Z3858⟩,⟨⟨(R u65 Z843 65),Z6760,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u65 Z1695 65),Z2914,Z4807⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5383 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7106,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u71 Z2021 71),Z3321⟩,⟨⟨(R u71 Z361 71),Z5572,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7557,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2293 u100 100) u112 112),Z3613⟩,⟨⟨(R Z620 u14 14),(R (R Z5841 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u126 Z1541 126),Z2719,Z3998⟩,⟨⟨(R u84 Z892 84),Z6835,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1779,(R u121 Z2956 121),(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5436 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z7159,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2126 121),Z3382⟩,⟨⟨(R u65 Z427 65),Z5623,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z7639,Z1372,Z1372⟩,(R u127 Z2446 127),Z3691⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z6202,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,(R u127 Z1586 127),(R u126 Z2809 126),(R (R (R Z4488 u48 48) u100 100) u112 112)⟩,⟨⟨Z935,Z6865,Z935,Z935⟩,Z1825,(R u127 (R u121 Z3045 121) 127),Z4901⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5484 u45 45),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1207 u20 20),Z7231,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2207,Z3488⟩,⟨⟨(R u78 Z483 78),(R Z5675 u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1427,Z7729,Z1427,Z1427⟩,(R u121 Z2550 121),Z3801⟩,⟨⟨(R u71 Z748 71),Z6727,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u80 Z1635 80),(R u127 Z2856 127),(R (R Z4662 u48 48) u112 112)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6952,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z1909,Z3120,Z5233⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20352 ok20352)
