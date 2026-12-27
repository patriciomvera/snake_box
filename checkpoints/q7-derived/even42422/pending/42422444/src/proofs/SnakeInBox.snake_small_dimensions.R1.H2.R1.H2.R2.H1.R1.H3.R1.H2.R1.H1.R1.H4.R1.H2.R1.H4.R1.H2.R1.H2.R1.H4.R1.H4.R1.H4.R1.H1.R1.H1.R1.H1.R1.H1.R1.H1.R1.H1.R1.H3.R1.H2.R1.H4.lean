import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 1035913683047989276) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 666609718919331852) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 891789696731480076) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 79174032212100) (lf 981879282806915083) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786292748) (lf 109962706092076) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 1103500667773452336) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583256) (lf 891813891356016662) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 119855827861590) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 9150485882748046737466) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603593) (lf 8191029983444245594120) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522841) (lf 7305703377987562766374) (lf 3522841) (lf 3522841))) (node (node (lf 85231410240267290920763402) (lf 981901273039798296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 119860458373196) (lf 12819325087) (lf 12819325087)) (node (lf 6778806339) (lf 8191264170624869285896) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 972888582535184458) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 109955994812427) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 1103490770289606676) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742797) (lf 8559964871516177481748) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000833945388945089052676) (lf 425995) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 125355869110316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 134703462531140) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 738675005847797786) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 12482953274) (lf 12416508055) (lf 12416508055)) (node (lf 16711885013) (lf 7674584199774221926408) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 7453376409769309945894) (lf 3309863) (lf 3309863))) (node (node (lf 1279072873654468620) (lf 16643981336) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953559217) (lf 981901274113589332) (lf 12953559217) (lf 12953559217)) (node (lf 107598678076771388835266596) (lf 7305577262904345001996) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539285) (lf 972891874627551300) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 774704906874748956) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1026937269984591912) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 792723702625468452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 855785094202769428) (lf 1007735) (lf 1007735))) (node (node (lf 139271) (lf 12483387450) (lf 139271) (lf 139271)) (node (lf 7449468967) (lf 13422362676) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1103503968992739416) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251))) (node (node (lf 83417800140907063963435012) (lf 136347495235608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957843482) (lf 125357211287616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410684874907) (lf 8781397851398063046664) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326257) (lf 891806189405896746) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 918820090991247388) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 136347495776342) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 6272586616372495335436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 8560262136579375169606) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 126452897726504) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 954857684640104492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140421) (lf 1103496269055787046) (lf 51132727140421) (lf 51132727140421)) (node (lf 1728691) (lf 7969885233938512265236) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 112159514869836) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 704564) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726246480931749908) (lf 6272559592575707807752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3244303) (lf 7674638258362913259556) (lf 3244303) (lf 3244303))) (node (node (lf 10256777027746147745798) (lf 1035930175722176536) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559213) (lf 125357748158536) (lf 12953559213) (lf 12953559213)) (node (lf 1576312102153994270) (lf 936849886690279432) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3309887) (lf 7674737344151785357360) (lf 3309887) (lf 3309887))) (node (node (lf 1581213) (lf 109961632350236) (lf 1581213) (lf 1581213)) (node (lf 127007083520195) (lf 1103472077786349576) (lf 127007083520195) (lf 127007083520195)) (node (lf 1908841) (lf 765688907030675468) (lf 1908841) (lf 1908841)) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 8412697168098940895260) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 792710508485935116) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 7969885229540465754124) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1138699) (lf 11543085067) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 8486421102795223040044) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 134703463465030) (lf 7449731143) (lf 7449731143)) (node (lf 136905574121656) (lf 891795194289618966) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1187977) (lf 1106006) (lf 1187977) (lf 1187977)) (node (lf 1466515) (lf 918836585679126586) (lf 1466515) (lf 1466515)) (node (lf 48934106505241) (lf 6493947543058389352456) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277083) (lf 8560081975002093977638) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 1117009263874179096) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564847) (lf 126457528238156) (lf 1564847) (lf 1564847)) (node (lf 15504023779) (lf 8191327221019652587528) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 1044949475108126800) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 116557292929048) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 102261695397928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 1103472078725873686) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315497005) (lf 6272631656766815633428) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479126669) (lf 900822189384204346) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 1116987273641803820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513254010252492816) (lf 134705073340484) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1949918) (lf 765696603612069914) (lf 1949918) (lf 1949918))) (node (node (lf 14161207443) (lf 16644137080) (lf 14161207443) (lf 14161207443)) (node (lf 104465954128038) (lf 1026922976736215098) (lf 104465954128038) (lf 104465954128038)) (node (lf 1794139) (lf 8781388844198808289288) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 8781559997477323096102) (lf 3195179) (lf 3195179))) (node (node (lf 10537361549) (lf 85767678656540) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 14227947604) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 8191020978444014092300) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277145) (lf 1044953867785797700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 954848891969896476) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 125351037157416) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 1103490771363348516) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007715) (lf 936849887495585812) (lf 1007715) (lf 1007715))) (node (node (lf 385035) (lf 12886040640) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 981896874993221684) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1103512766159634536) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 7969741127546529169444) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670533) (lf 954857684640038936) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276715) (lf 8043699260418551283784) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410617757850) (lf 7453250292487068925960) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473717) (lf 8781541985277836836906) (lf 3473717) (lf 3473717))) (node (node (lf 1302679) (lf 10469408796) (lf 1302679) (lf 1302679)) (node (lf 55531042021381) (lf 126458467762266) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777095) (lf 7453178237092054122508) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457381) (lf 8560289163674697580624) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 327691) (lf 1368199) (lf 1368199)) (node (lf 783720904639398026) (lf 1116987273641361452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 1103512761730449446) (lf 130305886871693) (lf 130305886871693)) (node (lf 958549) (lf 8560226080294565445652) (lf 958549) (lf 958549))) (node (node (lf 1695879) (lf 13691347020) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 15301640244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109332) (lf 7305577260705321746440) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178773) (lf 1044936279626416164) (lf 3178773) (lf 3178773))) (node (node (lf 86871553228934) (lf 954873077803057176) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 13422641224) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 891787497708224520) (lf 1827023) (lf 1827023)) (node (lf 3522881) (lf 108863999754308) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 8412634117704157593628) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 134702523547656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 7969759128750899150860) (lf 66527500755017) (lf 66527500755017)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 9060401163) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 125354795368476) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 1103509461450686476) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 8560199054298754662412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 116553870114827) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 8043735273822407524396) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 118759604838488) (lf 14966989007) (lf 14966989007)) (node (lf 1007707) (lf 1044917583901917206) (lf 1007707) (lf 1007707))) (node (node (lf 1712273) (lf 14630469643) (lf 1712273) (lf 1712273)) (node (lf 1387172460461703188) (lf 8043735281518988918842) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865689) (lf 7674539163777948139528) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391773) (lf 909828290939273254) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 136347495612440) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475369022) (lf 136353133035596) (lf 21475369022) (lf 21475369022)) (node (lf 1035953273856082082) (lf 5682263784414951669772) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 891817184522174526) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 119852807421963) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211819656) (lf 134700241289238) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 130307430383788) (lf 6494001592850987663380) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552835717) (lf 102260353220615) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 102260353220660) (lf 3288719403) (lf 3288719403)) (node (lf 14027432137) (lf 1103500669249847366) (lf 14027432137) (lf 14027432137)) (node (lf 15973728446) (lf 7969759136447480545306) (lf 15973728446) (lf 15973728446))) (node (node (lf 1220629) (lf 85767678558232) (lf 1220629) (lf 1220629)) (node (lf 104465551376534) (lf 8043681241621995257920) (lf 104465551376534) (lf 104465551376534)) (node (lf 104576584825608357357961290) (lf 7010510420318724866056) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375405) (lf 828759099868315690) (lf 3375405) (lf 3375405))) (node (node (lf 12684861589) (lf 774704901304713244) (lf 12684861589) (lf 12684861589)) (node (lf 14161600707) (lf 1035947767908483158) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 6272568601973985820684) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440987) (lf 8191264204709729747014) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074084997) (lf 10470121500) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 15301640232) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982156300426) (lf 1103509463061299236) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 1071957876316946452) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 109960491614280) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 1117004865827602484) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 6272523563778688778248) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178765) (lf 7674611236765148987428) (lf 3178765) (lf 3178765))) (node (node (lf 116558232961156) (lf 102258474123288) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221098) (lf 8412670170690432434248) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241869853) (lf 7305703361494888349704) (lf 6241869853) (lf 6241869853)) (node (lf 3391803) (lf 909828291610361904) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 8043618171436002656284) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 15301689444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 7453223273088327909388) (lf 131407143526567) (lf 131407143526567)) (lf 3342697))) (node (node (node (lf 40133852274697) (lf 837764098019508268) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 9150422824656682041388) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 1103503965905731626) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 6125057705276382412822) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 981901273039798283) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 136347495776308) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232775720983) (lf 6124994647185017716744) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326229) (lf 7969885242734605287460) (lf 3326229) (lf 3326229))) (node (node (lf 48929945329673) (lf 1117002666804314136) (lf 48929945329673) (lf 48929945329673)) (node (lf 1432179320012783646) (lf 116561923440716) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 14967054545) (lf 999873890375729160) (lf 14967054545) (lf 14967054545)) (node (lf 3227973) (lf 127555697705028) (lf 3227973) (lf 3227973))) (node (node (lf 3422871587) (lf 954848888681562140) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 1103492968507588616) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 7453277316283856453644) (lf 66527500738601) (lf 66527500738601)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 9060024344) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 918828887084204072) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745161) (lf 1103473178103300116) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288167125515646877738) (lf 6051207677487115059220) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1663115) (lf 125353654517812) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 11543429164) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1103490773108179006) (lf 16040714443) (lf 16040714443)) (node (lf 958557) (lf 8560199059796312801302) (lf 958557) (lf 958557))) (node (node (lf 1812111379) (lf 15301959780) (lf 1812111379) (lf 1812111379)) (node (lf 12416606375) (lf 9150539925943575281722) (lf 12416606375) (lf 12416606375)) (node (lf 103972048106303450790821912) (lf 828752500516749320) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162407) (lf 1044936279760633894) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 125351439925272) (lf 1286173) (lf 1286173)) (node (lf 12953575609) (lf 116555346788436) (lf 12953575609) (lf 12953575609)) (node (lf 57731139018789) (lf 6493920523659648335884) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 972886377069330500) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 1105944) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 112157300195368) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1103509462121775126) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 828755799856988180) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7527046280383705464964) (lf 1035930178205564986) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 12482723892) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 1103509465611436106) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 891797393312874522) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 1116978477548142616) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 112163071557696) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825607806998102042) (lf 7674593206973476683784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178801) (lf 891813892698193962) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 1302559) (lf 1302559)) (node (lf 1017928978064261315) (lf 125351439925334) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 61029942616103) (lf 7674521151578461880332) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244383) (lf 8191291226307494019142) (lf 3244383) (lf 3244383)))) (node (node (node (lf 738671712145571973) (lf 112159514787880) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 58827831877675) (lf 16643981352) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 134702523793446) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 936830091722784788) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 13422911560) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1117009263874179124) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 7453115184498247565320) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 7010555471708161441828) (lf 3293453) (lf 3293453))) (node (node (lf 47830433718291) (lf 136347495333912) (lf 47830433718291) (lf 47830433718291)) (node (lf 855786745484361882) (lf 1117002666804428872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 8560081958509419560968) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 7305766433879904206896) (lf 3522875) (lf 3522875))) (node (node (lf 14966841503) (lf 7527136358968959959068) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 16643981418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999206) (lf 828753600296828940) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457387))) (node (node (node (lf 79791760533807327459983364) (lf 954857688062918700) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 864785692227010604) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1103486374122078256) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 6494001593950499291158) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 14227767307) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 864793388808405050) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151174) (lf 675614715459846152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 828755801064947750) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 1026932871938015256) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 112157300277324) (lf 1581247) (lf 1581247)) (node (lf 14899937488) (lf 8191246156226359771144) (lf 14899937488) (lf 14899937488)) (node (lf 3211591) (lf 999907981276201030) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 116558702215196) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1103509461182251016) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 891813890684928012) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 85769021210652) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1103464381473275916) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899593) (lf 909804095509397516) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900799099506311300) (lf 1026915282100977708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 7822338316140471222316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 1103509463866605616) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988130267224) (lf 936849887629803542) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187981) (lf 119856096297046) (lf 1187981) (lf 1187981)) (node (lf 3959840787) (lf 918836584336949306) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 6051225685288554807304) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 7453277330577507614758) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 1026937269984591896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564859) (lf 8486529206778466173004) (lf 1564859) (lf 1564859)) (node (lf 7181492323) (lf 7969930263337716285448) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 1044946176573243466) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 109960491499544) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 426024) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 1103500665894404116) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742765) (lf 828747003763834900) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 1138740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 9150611975841031946284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 134703730999364) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941693) (lf 828753601236353050) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 868363) (lf 14161191059) (lf 14161191059)) (node (lf 12819259559) (lf 8412697184591615311930) (lf 12819259559) (lf 12819259559)) (node (lf 136903762026697) (lf 7969732104954111623176) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 7674737338654227218470) (lf 3326247) (lf 3326247))) (node (node (lf 10478164980977407000588) (lf 837755296490520604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526449) (lf 119860995244116) (lf 12953526449) (lf 12953526449)) (node (lf 107598678076773038304034852) (lf 7453151215494289850380) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359063) (lf 999913472794427460) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 85770967089180) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 116555346772008) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 134702523777060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 101165002424340) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 1035933476740448320) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1117002666804314164) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 1103509466550960216) (lf 6107586627) (lf 6107586627)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 94561490010136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104749883086422042) (lf 126456722931776) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244874) (lf 6494019600652427411464) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375413) (lf 7674737340853250474026) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 954848888547082268) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 16643981398) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 6493947545257412608012) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375461) (lf 8191291228506517274698) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 126453166161960) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 94563771777068) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1103500667102363686) (lf 44535388872717) (lf 44535388872717)) (node (lf 134155586912434) (lf 8560181044298291658772) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1695883) (lf 112157300195339) (lf 1695883) (lf 1695883)) (node (lf 35737416572945) (lf 136347495612468) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400518164) (lf 6493920521460625080328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260687) (lf 7969786163542802956324) (lf 3260687) (lf 3260687))) (node (node (lf 10256777031044749778950) (lf 12482723864) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953559197) (lf 9150611991234194735176) (lf 12953559197) (lf 12953559197)) (node (lf 12913148743045081579550) (lf 972878683709308936) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935))) (node (node (lf 1581201) (lf 7822338307344378200092) (lf 1581201) (lf 1581201)) (node (lf 127007486189767) (lf 1103473177297993736) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 7305676342096147333132) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 29139809902627) (lf 8486484144393913319452) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535120437257) (lf 134702523580428) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093896) (lf 8560181039900245147660) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 106507) (lf 11543863340) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 918828889097732140) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 134703731900490) (lf 7449862223) (lf 7449862223)) (node (lf 136905573990584) (lf 909809593067536406) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 11879456905) (lf 704523) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 828747002958528520) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293467) (lf 855785095410728998) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 125351037157400) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564831) (lf 9150621000632472748108) (lf 1564831) (lf 1564831)) (node (lf 15369789635) (lf 8560262102494514708488) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 1044953873154637912) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 9060401176) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 12482723880) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035209) (lf 1103473178237517846) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 6493992585651732906004) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 918836583665713163) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 136350985551916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858317001) (lf 134705744511044) (lf 114912858317001) (lf 114912858317001)) (node (lf 1949886) (lf 7305676349792728727578) (lf 1949886) (lf 1949886))) (node (node (lf 12013756563) (lf 774704900767711256) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128022) (lf 12483117114) (lf 104465954128022) (lf 104465954128022)) (node (lf 52233044189259) (lf 6272640657369000624136) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244331) (lf 7969930279830390702118) (lf 3244331) (lf 3244331))) (node (node (lf 12684861595) (lf 981870486713860124) (lf 12684861595) (lf 12684861595)) (node (lf 5033730115) (lf 1117009263874359380) (lf 5033730115) (lf 5033730115)) (node (lf 1099008067021611234) (lf 8559955859918876213260) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3342681) (lf 1044957166320730180) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630814725) (lf 954848888546885643) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 7114244136) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 1103492970386636836) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007699) (lf 972878684514615316) (lf 1007699) (lf 1007699))) (node (node (lf 647179) (lf 918844280247222283) (lf 647179) (lf 647179)) (node (lf 16040468655) (lf 1026932871938015284) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 8560036937906308562980) (lf 3260681) (lf 3260681))) (node (node (lf 85771907383428) (lf 94563771711512) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276699) (lf 112163608428616) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 8191120055436793167880) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506485) (lf 8560262121186212380714) (lf 3506485) (lf 3506485))) (node (node (lf 1564831) (lf 1116978477548339228) (lf 1564831) (lf 1564831)) (node (lf 97926090784102505085681668) (lf 14630600794) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 7969687071156861091852) (lf 131407277777063) (lf 131407277777063)) (lf 3539301))) (node (node (node (lf 1630343) (lf 1138728) (lf 1630343) (lf 1630343)) (node (lf 837765199746654346) (lf 7084387488397454164012) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306155323533) (lf 1103478677137915946) (lf 130306155323533) (lf 130306155323533)) (node (lf 958517) (lf 8560262109091584475156) (lf 958517) (lf 958517))) (node (node (lf 1433759) (lf 1117004867103031372) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1117018059967332404) (lf 106114751783085) (lf 106114751783085)) (node (lf 134154714497172) (lf 7674512142180183867400) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195157) (lf 891802890871013412) (lf 3195157) (lf 3195157))) (node (node (lf 13745439023113) (lf 109956934729752) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244511) (lf 136352864600136) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 909801896486141960) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 111063023042628) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 918820093004709916) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1103486371437723656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500754985) (lf 8191120057635816423436) (lf 66527500754985) (lf 66527500754985)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 1138695) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 10469851164) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333810761) (lf 1103512759985618956) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261609034) (lf 8781559983183671934988) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1155211) (lf 9060401204) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 954857686116761644) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 134705745166440) (lf 16040730831) (lf 16040730831)) (node (lf 1007675) (lf 7674737329858134196246) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 14630871130) (lf 14027202705) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 8412670162993851039802) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426767385) (lf 6125057697579801018376) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440925) (lf 936849888703545382) (lf 3440925) (lf 3440925))) (node (node (lf 8043492070650799079562) (lf 1026940568519524376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369008) (lf 981901273039814740) (lf 21475369008) (lf 21475369008)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 7969885257028256448574) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 119856096296984) (lf 1597603) (lf 1597603)) (node (lf 10847144907794660253702) (lf 1117002666804314152) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1044949476249747592) (lf 1103490770423824406) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 828753600833699860) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 981886979388424203) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 981886979388424244) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 1103503967784779846) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162371) (lf 891813891624452122) (lf 3162371) (lf 3162371))) (node (node (lf 29138736029715) (lf 981870486713761816) (lf 29138736029715) (lf 29138736029715)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 747672309497905160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391789) (lf 7969786166841337839658) (lf 3391789) (lf 3391789))) (node (node (lf 12684861581) (lf 7084324429206577840156) (lf 12684861581) (lf 12684861581)) (node (lf 15235342531) (lf 119853881704534) (lf 15235342531) (lf 15235342531)) (node (lf 1099008067021611172) (lf 6493929530858903093260) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3473755) (lf 8560199086184591867974) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331913224) (lf 1117018059967332392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 981896882577490058) (lf 1103512761596231716) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 7969849205141493235732) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 981894675969933323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 116554004594740) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 828739306377019400) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 7969759141945038684196) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 5771788312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844221082) (lf 116561655005256) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820749) (lf 7453277314084833198088) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 936849889374634032) (lf 3440955) (lf 3440955))) (node (node (lf 14966579355) (lf 8412553052910864777244) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7674584201973245181964) (lf 127008828350631) (lf 127008828350631)) (lf 3359083))) (node (node (node (lf 40134926016521) (lf 900814492802809900) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 7379562415175108132908) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049612) (lf 1103509463463952426) (lf 129756131049612) (lf 129756131049612)) (node (lf 8121147495) (lf 6272631657866327261206) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1026937269984591883) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 16643981364) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 6272568599774962565128) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 8560181053094384680996) (lf 3162391) (lf 3162391))) (node (node (lf 1261056275853262868) (lf 954875276826345496) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575611) (lf 981896874993303628) (lf 12953575611) (lf 12953575611)) (node (lf 1827033) (lf 1044909887320522760) (lf 1827033) (lf 1827033)) (node (lf 3260741) (lf 909835988728627270) (lf 3260741) (lf 3260741))) (node (node (lf 6644097059) (lf 8043735265026314502172) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 1103496267042521096) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 7969786150348663422988) (lf 57731139051561) (lf 57731139051561)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 9328459800) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 954857684640038952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 1103478675661520916) (lf 119311039013063) (lf 119311039013063)) (node (lf 109412288176132714901618730) (lf 6124994653782087483412) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1155085) (lf 126453166161972) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 1116987273641639980) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 1103496270666399806) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 8560226081394077073430) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 12416606359) (lf 981886979388653626) (lf 12416606359) (lf 12416606359)) (node (lf 12691900403601495359512) (lf 738665110243147784) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211559) (lf 1071957877524906022) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 15301640216) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575601) (lf 14227783764) (lf 12953575601) (lf 12953575601)) (node (lf 59930162274341) (lf 828743704692031500) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424597) (lf 999907975236206660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 196619) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 13690830888) (lf 15503581351) (lf 15503581351)) (node (lf 50033081294923) (lf 1103473179177041956) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 7969759133148945661972) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046286980976582794) (lf 102261695397899) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 1116994970222805044) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1103500669920936016) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7969885237237047148570) (lf 3252619) (lf 3252619))) (node (node (lf 29138736029701) (lf 94560953106456) (lf 29138736029701) (lf 29138736029701)) (node (lf 32439015923739) (lf 116561118134336) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 7969741112153366380552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 909828291207708714) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 774704903586414620) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 15301640278) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273252903) (lf 8559964867118130970636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 8560226107782356140102) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1105927) (lf 116553870016523) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 837764092583641132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1103486373450989606) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 972858889278619668) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 1117002668079775816) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 119852807929908) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 7674476113383164837896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3326221) (lf 792723698934480932) (lf 3326221) (lf 3326221))) (node (node (lf 47830836387863) (lf 954865381221548056) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559227) (lf 981894677043822664) (lf 12953559227) (lf 12953559227)) (node (lf 1576312102422495310) (lf 101164197117960) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3211583) (lf 891809487940780080) (lf 3211583) (lf 3211583))) (node (node (lf 1302685) (lf 7822284264148849655836) (lf 1302685) (lf 1302685)) (node (lf 98531217821732469624815622) (lf 1103458883646619656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1044962122311188646) (lf 7305658327697637818380) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 954857684640038923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 864785693569187884) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 134701986119728) (lf 5436465223) (lf 5436465223)) (node (lf 66528440295513) (lf 828753600967917590) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 864793390150582330) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 7305586267904576503816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 7305676356389798494246) (lf 3293463) (lf 3293463))) (node (node (lf 50029859676187) (lf 112157300195352) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575599) (lf 13690912844) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 8560181037701221892104) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 1044943977549987910) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1103512759717183496) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751456828358694338600) (lf 909828289194442764) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 10469687324) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1103473177566429196) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 7453376395475658784780) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900799099506311300) (lf 94567328989228) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 8043699245025388494892) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 1103512762401538096) (lf 7449731147) (lf 7449731147)) (node (lf 136904835801273) (lf 972878684648833046) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 125353386082390) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 8043699252721969889338) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 6125012661583527231496) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195163) (lf 7674638259462424887334) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 116555346771992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 1026932872340865100) (lf 12819325103) (lf 12819325103)) (node (lf 6913024067) (lf 8191291192222633558024) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 972891881070067792) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 112155286503435) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 136347495333928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 1103503964429336596) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693645) (lf 7969687075554907602964) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136196747268) (lf 136348502523956) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486564) (lf 126455380754476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396576851988690042896) (lf 134704133701700) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16376496316) (lf 7305658335394219212826) (lf 16376496316) (lf 16376496316))) (node (node (lf 10403111059) (lf 1138794) (lf 10403111059) (lf 10403111059)) (node (lf 12819259543) (lf 981886980462428218) (lf 12819259543) (lf 12819259543)) (node (lf 16711885001) (lf 8191093033839028895752) (lf 16711885001) (lf 16711885001)) (node (lf 3375401) (lf 7969885243834116915238) (lf 3375401) (lf 3375401))) (node (node (lf 1279072873654419468) (lf 918820090991149084) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 869299194305118384) (lf 125358553464916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425509) (lf 7674512144379207122956) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490135) (lf 1044949469739221060) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 85765396856843) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 14227767336) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1103486373316771876) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 891813891221798932) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 12886007872) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 954875276826345524) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 1103512765085892696) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 7453232293481722200100) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840614172431630340) (lf 864785690750451736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559979) (lf 136352327729216) (lf 105016045559979) (lf 105016045559979)) (node (lf 122060489244826) (lf 765686708007419912) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391797) (lf 7969885246033140170794) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 85767678754844) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1026940568922259546) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 693631312992616460) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391845) (lf 8560289160376162697290) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 9329000488) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 94565113954348) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323595) (lf 1103503965637296166) (lf 130306155323595) (lf 130306155323595)) (node (lf 991349) (lf 7674755343157132083220) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 112159515033676) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 119853881704500) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 828743704423596040) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293455) (lf 8560081973902582349860) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 12885426200) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 126457259802696) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 999900281473581064) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 7969930285327948841008) (lf 3408193) (lf 3408193))) (node (node (lf 105563720745104) (lf 918820091662532636) (lf 105563720745104) (lf 105563720745104)) (node (lf 127007486173379) (lf 1103475376321282056) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 7453250294686092181516) (lf 57731273498697) (lf 57731273498697)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 29140078338083) (lf 981870487788011548) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745221) (lf 1103486371706159116) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080077512) (lf 7674755338759085572108) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 221195) (lf 109960491499572) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 112161729380396) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 134704134553680) (lf 14027448523) (lf 14027448523)) (node (lf 1121530463204868280) (lf 936831191234412566) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14026940553) (lf 1138774) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 9150503897146556252218) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 693629113969360904) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326235) (lf 101166210383910) (lf 3326235) (lf 3326235))) (node (node (lf 120409073885339) (lf 7114244120) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 13691076684) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 8781695088973470040072) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 1044957171689521246) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 9328836632) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1116994970222805032) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 1103478675795738646) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676909) (lf 828752501322055700) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 918836587893719098) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 918836583665713204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448525) (lf 134706147213380) (lf 14027448525) (lf 14027448525)) (node (lf 1818814) (lf 7453250302382673575962) (lf 1818814) (lf 1818814))) (node (node (lf 14161240211) (lf 837755296490422296) (lf 14161240211) (lf 14161240211)) (node (lf 101167016493206) (lf 1116994970223198266) (lf 101167016493206) (lf 101167016493206)) (node (lf 51133398212635) (lf 6494001586253917896712) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260715) (lf 8560262118987189125158) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186389) (lf 85769020833820) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 136353669906516) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 8781316788803793485836) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359067) (lf 7674755370644922777670) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 981870486713761803) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 704552) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043708269824413548682) (lf 1103500666968145956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007667) (lf 999900282278887444) (lf 1007667) (lf 1007667))) (node (node (lf 385055) (lf 918844284475113544) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 112157300195380) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 6051162634893771505672) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 8781397866791225835556) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 11543085080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 9150503904843137646664) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869909) (lf 828759097586614280) (lf 6241869909) (lf 6241869909)) (node (lf 3522869) (lf 101166881472560) (lf 3522869) (lf 3522869))) (node (node (lf 1826975) (lf 7527109337371195686940) (lf 1826975) (lf 1826975)) (node (lf 97926681079912863791333380) (lf 136354072559706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 8781343810401557757964) (lf 128108608413863) (lf 128108608413863)) (lf 3408231))) (node (node (node (lf 1122313) (lf 136348770959400) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 8412553061706957799468) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756332400842) (lf 134701583466538) (lf 129756332400842) (lf 129756332400842)) (node (lf 2040053) (lf 8560289130689348747284) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 116557292945492) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 15435874356) (lf 106114751766673) (lf 106114751766673)) (node (lf 134154915848340) (lf 7969660047360073564168) (lf 134154915848340) (lf 134154915848340)) (node (lf 3227925) (lf 972867685371641892) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346069) (lf 981894675969933336) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732417495893935505438) (lf 8043735291414593568844) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070927) (lf 936823494653018120) (lf 14967070927) (lf 14967070927)) (node (lf 3178821) (lf 114361557975108) (lf 3178821) (lf 3178821))) (node (node (lf 3422855203) (lf 112160655638556) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177416278150) (lf 134699301765128) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731273269289) (lf 8560054939110678544396) (lf 57731273269289) (lf 57731273269289)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 85770966892568) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 136349911810076) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852041) (lf 1103464382010146836) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609002) (lf 8560262104693537964044) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1269899) (lf 5771788299) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 116559775957036) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 134706147819630) (lf 13893198023) (lf 13893198023)) (node (lf 1007725) (lf 7969885235038023893014) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 1035953267949748324) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 954865382698156090) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900403601495457864) (lf 6272631650169745866760) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522845) (lf 972878685722574886) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539944263818) (lf 119853881704472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575613) (lf 1026937269984608340) (lf 12953575613) (lf 12953575613)) (node (lf 57731139264549) (lf 6124985642184786214924) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342673) (lf 8560262132181328658494) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 125351036649483) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 954875276826345512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874296258696) (lf 1103496267982045206) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1648378493627318318) (lf 7969741118750436147220) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 6346382602072256233604) (lf 981886982677020730) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1026922976333217844) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 1103509465343000646) (lf 14027432081) (lf 14027432081)) (node (lf 3187075) (lf 936849887898239002) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 85769020735512) (lf 29139004465171) (lf 29139004465171)) (node (lf 16644571321) (lf 7822338327135587500096) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357895706) (lf 7305658325498614562824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440941) (lf 8560081977201117233194) (lf 3440941) (lf 3440941))) (node (node (lf 103914386137229) (lf 7379472334386467536924) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 14630469718) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 675616914483101708) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 8781560015069509140550) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 94567328481320) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 15435874344) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1103475378334548006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395718072385586) (lf 891794094777991188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187979) (lf 1026930672914726923) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 981901273039798324) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 630578719186059272) (lf 51133264076869) (lf 51133264076869)) (node (lf 3244301) (lf 8560054952304818077732) (lf 3244301) (lf 3244301))) (node (node (lf 116558702747780) (lf 119852807651352) (lf 116558702747780) (lf 116558702747780)) (node (lf 855787295844155546) (lf 9150539933640156676168) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820701) (lf 7674638242969750470664) (lf 6241820701) (lf 6241820701)) (node (lf 3473723) (lf 972878686393663536) (lf 3473723) (lf 3473723))) (node (node (lf 12819095703) (lf 102265050841116) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 15435907174) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 7969732107153134878732) (lf 131407143297191) (lf 131407143297191)) (lf 3391851))) (node (node (node (lf 40134926082057) (lf 918828887084204043) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756332400780) (lf 1103512761998884906) (lf 129756332400780) (lf 129756332400780)) (node (lf 8121147479) (lf 6493992586751244533782) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 116555346771979) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 7527136375461634375738) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 6493929528659879837704) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 7969930278730879074340) (lf 3211543) (lf 3211543))) (node (node (lf 1261056275853262856) (lf 112155958018072) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575611) (lf 1026932871938097228) (lf 12953575611) (lf 12953575611)) (node (lf 1827025) (lf 7674737322161552801800) (lf 1827025) (lf 1827025)) (node (lf 3342661) (lf 936857586492899398) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 8412670146501176623132) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1103500665089097736) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 8560081960708442816524) (lf 66527500509225) (lf 66527500509225)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 94560952975371) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1026915279751708712) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035271) (lf 134702523645972) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 828744804740546580) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 425991) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 119858310889516) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1103500668712976446) (lf 16040714439) (lf 16040714439)) (node (lf 1711434936395595868) (lf 6125057707475405668378) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 1026922976333447226) (lf 12819308711) (lf 12819308711)) (node (lf 12691900403601361141784) (lf 7305649318299359805448) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227943) (lf 891803990382641190) (lf 3227943) (lf 3227943))) (node (node (lf 1279038238836817932) (lf 15435874328) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 1117009263874195540) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280644) (lf 7010429357724455305228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473749) (lf 1044943972181000260) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 1138712) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1117004865827602472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 1103475378200330276) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911023) (lf 828759098391920660) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980775231620) (lf 102263910383674) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 12885426228) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1103509466014089296) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 8560262112390119358490) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 3489988632) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 12885606464) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066907) (lf 8191102041038283653128) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 972878685991010346) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 8043555121041219354652) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 15435874390) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 6051225687487578062860) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 8781587036667273412678) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 119852807553035) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 864785690750517292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 134701315031078) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859795) (lf 1044916484390289428) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 954875276826345483) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 125351037157428) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 6051198663690790535176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162383) (lf 7305703376888051138596) (lf 3162383) (lf 3162383))) (node (node (lf 10256524826167014998022) (lf 102260353220632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 119860189937736) (lf 12685107373) (lf 12685107373)) (node (lf 12913148743045081579550) (lf 891813890416492552) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244351) (lf 936845484885573680) (lf 3244351) (lf 3244351))) (node (node (lf 1581215) (lf 7527172387765978988572) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768226848774) (lf 1103463281693196296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166769830) (lf 7453232280287582666764) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3285391))) (node (node (node (lf 79791760605869319544422404) (lf 94567060389932) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068262641749675245580) (lf 105564659515436) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 1103490772168654896) (lf 6376005711) (lf 6376005711)) (node (lf 13872496543863466164312) (lf 7305658333195195957270) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957257) (lf 1117009265149542484) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 7527172404258653405242) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 7674521149379438624776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 8781415882289246978086) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 13690830872) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 8412697194487219961932) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 8781541966586139164680) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 1071965575314260038) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 981870486714236956) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 666609718516678668) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835916005) (lf 936849886958714892) (lf 136904835916005) (lf 136904835916005)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1116978477548617756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1103478675124649996) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080093924) (lf 7674737324360576057356) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 109960827576454) (lf 11543830572) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292645) (lf 8412634126500250615852) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 16443179076) (lf 6375989319) (lf 6375989319)) (node (lf 136905574121688) (lf 1044936278686892054) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14026940557) (lf 125353654517846) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 8412634134196832010298) (lf 1466531) (lf 1466531)) (node (lf 66526426882121) (lf 6272586614173472079880) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 7969786164642314584102) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 14227767320) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 125358016593996) (lf 12819325087) (lf 12819325087)) (node (lf 6913024035) (lf 8560226073697495678984) (lf 6913024035) (lf 6913024035)) (node (lf 3244363) (lf 999913478834339920) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 112159514787864) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 102260353220648) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668971721) (lf 1103509461987557396) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693613) (lf 6125057704176870785044) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 136348770959412) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 11543593004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513254010252525584) (lf 134704670638148) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16040845503) (lf 828755800259641370) (lf 16040845503) (lf 16040845503))) (node (node (lf 12013723795) (lf 16643981323) (lf 12013723795) (lf 12013723795)) (node (lf 12819161239) (lf 119859250413626) (lf 12819161239) (lf 12819161239)) (node (lf 136354006204616) (lf 8560027915313891016712) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162411) (lf 8781541983078813581350) (lf 3162411) (lf 3162411))) (node (node (lf 10537361557) (lf 954848888546983964) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 130307497681061) (lf 7969660049559096819724) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178841) (lf 999917870841004100) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483200005) (lf 837755296490422283) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 119852807929896) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 134701180813348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 909828289731313684) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 12885426187) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 112155958018100) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1103509466953613406) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 7674593222366639472676) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 900814488306286616) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559963) (lf 918844280918343752) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060489179290) (lf 7305676339897124077576) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424565) (lf 8560181056392919564330) (lf 3424565) (lf 3424565))) (node (node (lf 1302683) (lf 981870486713958428) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 125358956118106) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 7305604284502109274124) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424613) (lf 8560262142076933308496) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 1105960) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 11543150636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 1103509463195516966) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 7969930269934786052116) (lf 958565) (lf 958565))) (node (node (lf 1433735) (lf 13690830859) (lf 1433735) (lf 1433735)) (node (lf 11215841098488869093392) (lf 14630469684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134154915848402) (lf 666607516205088776) (lf 134154915848402) (lf 134154915848402)) (node (lf 3326223) (lf 972878685588357156) (lf 3326223) (lf 3326223))) (node (node (lf 10671546515) (lf 918844280247222296) (lf 10671546515) (lf 10671546515)) (node (lf 864795044787617948) (lf 9150620998433449492552) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1827035) (lf 1044936277747367944) (lf 1827035) (lf 1827035)) (node (lf 3440961) (lf 8560262124484747264048) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 8043699236229295472668) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 1103478674856214536) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273498665) (lf 7674611223571009454092) (lf 57731273498665) (lf 57731273498665)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 548875) (lf 548875)) (node (lf 55528357404707) (lf 119857237147676) (lf 55528357404707) (lf 55528357404707)) (node (lf 48933166948361) (lf 1103490769752735756) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930564976683) (lf 7969903243938975268876) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 352267) (lf 116557292929076) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 134704671424600) (lf 14027448519) (lf 14027448519)) (node (lf 1007723) (lf 972859988790247446) (lf 1007723) (lf 1007723))) (node (node (lf 1450129) (lf 136348502523990) (lf 1450129) (lf 1450129)) (node (lf 1387172460461703204) (lf 954865381355978810) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972287513) (lf 7453178234893030866952) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375389) (lf 891813892429758502) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868947) (lf 704536) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 1117004865827848268) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 1071984267011932264) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 119852807421959) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 12885426216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1044953874766045382) (lf 134702523662358) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906480301) (lf 7969732111551181389844) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 954865381221548043) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 954865381221548084) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1103496271203270726) (lf 14027448521) (lf 14027448521)) (node (lf 15973728446) (lf 7674611231267590848538) (lf 15973728446) (lf 15973728446))) (node (node (lf 7748434236364146507923) (lf 954848888546885656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954029718) (lf 136351925076026) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 8781695105466144456742) (lf 3309867) (lf 3309867))) (node (node (lf 10537312397) (lf 10469310492) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 1026940568519524438) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004452) (lf 6051207673089068548108) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391835) (lf 7969903275824812474438) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 10469212171) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 14630469672) (lf 57727112224777) (lf 57727112224777)) (node (lf 927853687049044106) (lf 1103503965503078436) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1044936278552674324) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 954873077803057163) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 13690830900) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 6124949611188743929864) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 6494019616045590200356) (lf 3326217) (lf 3326217))) (node (node (lf 116558702747794) (lf 1116987273641295896) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 954873077937373256) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 792708305771692040) (lf 6241869901) (lf 6241869901)) (node (lf 3359035) (lf 891813893100847152) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 7822257242551085383708) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 126459138850916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 6493992581253686394892) (lf 131407143526599) (lf 131407143526599)) (lf 3309929))) (node (node (node (lf 22541666230281) (lf 837764092583575563) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 102266124582956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114362968260748) (lf 1103490771766001706) (lf 114362968260748) (lf 114362968260748)) (node (lf 2007269) (lf 6272586621870053474326) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 116554004594699) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 868404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 6051207670890045292552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277077) (lf 7674737337554715590692) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346057) (lf 13422362648) (lf 48929945346057) (lf 48929945346057)) (node (lf 1432179870104141854) (lf 954875278302806092) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14967070879) (lf 972852292208853000) (lf 14967070879) (lf 14967070879)) (node (lf 3195205) (lf 118759604551748) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1103490769484300296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 828759097855049740) (lf 66527500738633) (lf 66527500738633)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85763786211339) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 837764092583575592) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 1103472078591655956) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261412394) (lf 8560289126291302236172) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1400971) (lf 119852807651339) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 134702925643838) (lf 14966972619) (lf 14966972619)) (node (lf 1007709) (lf 7674755344256643710998) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 12819308723) (lf 116560715481146) (lf 12819308723) (lf 12819308723)) (node (lf 12691760790363645214744) (lf 6493992579054663139336) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227941) (lf 999900283486847014) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539877081226) (lf 14630469656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389105) (lf 1035944469373567060) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430971941) (lf 6272559594774731063308) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375445) (lf 936857579513495620) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 7113736203) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 112155958018088) (lf 11745419427) (lf 11745419427)) (node (lf 1044953874766045320) (lf 1103500666028621846) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13503516619794991923246) (lf 6494019607249497178132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7526974222789667537028) (lf 1026922976333217803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 102261695397940) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 1103512763877933126) (lf 14027399313) (lf 14027399313)) (node (lf 3195139) (lf 1044936278955327514) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 10469212184) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 918839884214009920) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 7453232278088559411208) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3457325) (lf 101166478819370) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 7527046286976412385308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 1035953265466703958) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7453160222693544607756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539291) (lf 7969930297422576746566) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 9328558120) (lf 11074183301) (lf 11074183301)) (node (lf 58826892337187) (lf 868392) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 1103478676869480486) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 909808493555908628) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 14227767348) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 7305541231908302716936) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260685) (lf 828759099465662500) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 426008) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 13422477384) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241755165) (lf 7969786148149640167432) (lf 6241755165) (lf 6241755165)) (node (lf 3506491) (lf 1044936280431722544) (lf 3506491) (lf 3506491))) (node (node (lf 14966579351) (lf 9150422815860589019164) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 136354877866086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166999238) (lf 8560027917512914272268) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3441003))) (node (node (node (lf 79790579942186610048679940) (lf 918828891312324652) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 7822284272944942678060) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 134702523875376) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 738672806824542230) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 14228185172) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 7822284280641524072506) (lf 105564995960976) (lf 105564995960976)) (node (lf 65426780905495) (lf 828744803935240200) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 8781695104366632828964) (lf 3227927) (lf 3227927))) (node (node (lf 1261056275853246472) (lf 981896874993221656) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575599) (lf 1035940071327055948) (lf 12953575599) (lf 12953575599)) (node (lf 1777873) (lf 7969885227341442498568) (lf 1777873) (lf 1777873)) (node (lf 3162439) (lf 972886383511928902) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 954848890023739420) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 1103503963624030216) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 101164465553420) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 9060122648) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 11543085096) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 134700107071508) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742821) (lf 7305586274501646270484) (lf 7315742821) (lf 7315742821))) (node (node (lf 80999653353768227677749252) (lf 1105972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1026915280154820652) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1103509464806129726) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 6493992588950267789338) (lf 2007277) (lf 2007277))) (node (node (lf 10403094675) (lf 15436177510) (lf 10403094675) (lf 10403094675)) (node (lf 12819308695) (lf 102261695627322) (lf 12819308695) (lf 12819308695)) (node (lf 14564368585) (lf 7453223270889304653832) (lf 14564368585) (lf 14564368585)) (node (lf 3260711) (lf 972868784883269670) (lf 3260711) (lf 3260711))) (node (node (lf 1279072873654468628) (lf 868376) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953559225) (lf 8412697198885266473044) (lf 12953559225) (lf 12953559225)) (node (lf 107598678076773038304280612) (lf 666609715228344332) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490133) (lf 1044946171204288580) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 85771235426332) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 981901273039798312) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 1103478676735262756) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 7969786154746709934100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139275) (lf 12482723851) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 918844280247222324) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1103512764549021776) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 327704) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 119859653066816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245001371) (lf 8560036922513145774088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 1044936280029069354) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 94568469331996) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 868438) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 6125012663782550487052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342687) (lf 8191327255104513048646) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 125353654517800) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 918828887084269612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1103490771497566246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7674737328758622568468) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 112159246434380) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 126450683002932) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974708232082422267924) (lf 6124985639985762959368) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211535) (lf 7453277329477995986980) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 981886979388424216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107357) (lf 8486529204579442917448) (lf 12685107357) (lf 12685107357)) (node (lf 1576312102422429726) (lf 909828288926007304) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3277119) (lf 972874282441408560) (lf 3277119) (lf 3277119))) (node (node (lf 1286289) (lf 8043681221830785957916) (lf 1286289) (lf 1286289)) (node (lf 98531217821735768159698950) (lf 1103464381204840456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 828755799320117260) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935))) (node (node (node (lf 79791760605869320014209030) (lf 94563771711499) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532859376786292772) (lf 900814489246040108) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 1103496269726875696) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583272) (lf 6494019608349008805910) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5436219409) (lf 119852807929863) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 109963645616186) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 7969669054559328321544) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 828759099599880230) (lf 3490073) (lf 3490073))) (node (node (lf 50031738740763) (lf 116554004594712) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 981896876067078220) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 7674755336560062316552) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 936859785516154954) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 1026906483659030556) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 1103463281961631756) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 1044936278015803404) (lf 128108608659657) (lf 128108608659657)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p30948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae4832513f822644ea89ec7790f0b1ff43c2513b812e0b1407844518132114289cc10f01e144de02e80d30dba1fec362807b000a445a845c0d32116057a22ac09908a944d603482c701e144ce20584a2a18306f404690c0a263037407782f2844b164c112512f8072028a896c0dd05ed44ae364872aa23f03ec240911ea24f11e402e83ad224d44a602e912787fe0f62370c6e101a5449608180f08dc31b84364807a8dcf1b9c069512381b203ac17944478c22111a890c6c90f25447e12884050ef701743bd511d89ea42d288dc6dd01a5446619c8370a22f419c11847e790061f9c32a511580ae052a889c6c90e79444602e803f082201e284bc1b901b203ac1b7838d05ed41ce02e90970f7a1c841178011000a41ca84bc05d0d9a1bec84b475f8fba1d7a887c0eb05ed443613882ee82bb046c0dd808f067206040ae910b8dee1c1a884c2c9065141de00b80d320ee1ada883c7bd0e5d4416033816903aa0ca283dc09720f5440e3c784a8a203019c0eb81688ee31fac3b850ff823a43f603381c902d11e063b18780a1f70e5c17b50f98f7a1c2a854d0a901a543de02a828f21eb07dc11050f38dbe034a83cc33901a641e40c050f187460cd2877d0cd072542f602b90bca1d7017407a90eaa1db19e419a50eb813e01e4874c6c90da9057608d815c84b70ce412d50e181d64382873c08f04b5439616f8392a1c7043c1d190d08ea3200c3a850e181b20bda86fc065009e416286ec3a30655436e3428334a1b3043c17b50d78f2a1d8c36d50d58e5e1ef436c50d3821e434616382f6a15b024c08282972159433e0289002a19b1fc43b346bd8d7a1e52865c67f21931a743f7880310011a0633284bf0a22153434046c38d861e7a3d7c8030f5d1fc63f987f0a18f1b94069479990061e62862c66b05fa0c42861c2fd061d417e081905e8dd71bac3fe86c6a183046c85a50bf892603c238cc1010e3142f60fa82208e4f1fec39350bb83de16f411a50b98fd61c72364c7eb0d9142be0308245215d42de02f815ca16b017c069908b02c91d3e406874ea16719ac187904d0cfd424e394909305cd42c60278082a15f00ec03b46d38ffa1b4a39cc73905cd3fa632a869d1fd21f92835c65520d61f0a856c05501691aee06986e10d761c7411950ab8ffa1ca284fc061213d42a636e87fb0da1421e07b827905cd1c66049804d01691afe3c086bd81a61afc37346b58e321c8435a86bd0d8a1dfc84350a78dc2034a3bdc0d30dba1b8435a86bb0d8a1dec843d08700f5429606983d90dc2428e3f5877aa1431c843de877ea13f07bc118509d835e079284dc3ad09ea0f7a84cca5704b228aa84bc077000605727fec0511ff9425636990938ffa1cea848c04f0101423e04c908d891a03c2844d08901a51bde3f586f6a1171bdc3f586e0a1131b8c80b815c8e7f1af439f5087800e0f6282fc093035e417a379c7fb0de5421610a8a66a0c3034c83086c48e131f74384508381a61b8435d871d045d42061cc81e4a0df41bc38c507f8376057283ec7fb0e311c163fe8704a0f707dc13747778ff61dda83cc70520ef1ff436f4195812a065283ac10101011be637c87dd0e3d41ce0ae807720e31bcc837c7fb0d8941b63fe86eaa0d720343f2422b812e08aa804c099201141a635e87208fab200c3ea50678e42034c35e86e484570b3c13542238446007c1154197812a065a832c1ef045d065e0928196a0c70b9439cc0d30e7241863fd86dca0bf014c05a505d80d20b4c0fa823ca0b7008401982208fff1ffc34e50598212020282bc095032d415624d857889cf19c42735043a0861d3a829c1ff0402198a291c66d0a461804343468189ba1e7c34086c38d861fda828c6710d49413e0be819ea09b1fbc3a2c8030e891b063f886c10ece0e3a825c6b50f1e1292824c67707aa13e2345c66d06661a2a823c1fb0069411602a8224a08720343a1500d86221d1e34e900d0e8d410633286808f371fcc3cd47ad8f5a2034387503f8e9605dc37fc6c30dfd40f62848d76a07720343d647a3901a1e8a81cc713206f1fcc3a34591805e00c42c85035840a0b441345033859e099a818c2cd04d140be315846c898b12fc26283cb002e1db43fd86b2a05b19a428084bd09b507e60fc81f706ad40ae1a98357012e07dc1678268851b07dc1468266a0530dd41a9502780ca042c0404ff3875e3fca812c099092a0ebc22a5023970e2e442f18b88a043052c0178226a03f0b9c38c87fb0e7140761ae8356a0370d8435243e780d60f9a041c0650212020a80cc77d202f1f7437c501587d2404e2e28662a023038c0748034a01f1a743e3900d8fe620120fdc1f903f6198a805c06b092a0f9a804c49708a9401e03281110852020a802c49f01e1400e084900180ca02027ffc11d02993ff6032842b01093fee336868a9ff3043c7fbc3a305ed3fd625187770ff61e3a7f9c099092a11327f8c48f083e0f9a7f7c3650d493fb61b186a49fd7153c348843f0c4214c434e87ad1fd320343ff4fe785a209aa7f2c1fd04cd3f8e3488621087e185a7f0c6650cfe167c7efc7ef0f8b200c3e24fdd8d3a1cdc3f188069fb719647ecc62f0d493f5e348854f087e14da7eac4af096e03c27e9c6650cea142c3404fd1825a064a7e7c4c9099600d27e6c6650d02191c1874fcb8c46295a33ec6650cf9) (ReplayFast.packedGroup 6 0x11f42438fac9f633f0c23d8fb0a37300c4090812307de173e2e78662a21f417c0d78053053a055433883a08767443c0f243b187660ec43315079811e0aec83c51b7a0de08c21d0c3a10d4946d60d986a4a367123c1f4515b853a456a8d8c4f102bd46be80181c9003a05a28d6d06f045d46ae2118084a353044c17b51a780ce075407851a5805e052a8d1c39d0d49468601c840b08c601e48cfd0e9014146763ca84a8a2c3019c8b0519b81d607928ccc39b232f0b2486c5195857a429a8c9c10f09710a6e14d909aa3230e5c16482f6a00b0764802518f87520f5a8c6c231002a0f62192c3250cc5462e24d83ee8c6f0acc2dc8636a00b0b5c802518989360fb28c3c49b07cd461623180a0a307123c1f351818eca0e3a8bfc5c907dd45f608181e4a137040c84d47298d0a1832150c2a10e5145ee2da860aa2f31e0c37386c50f0201ec00383d6a03f0acc2dc901f046145de118871b0e461dbc3c087d1079e0f6c28185faa2eb13d40b2510b89b2050a7f4c15f2216060a36cc0fb0562023c13a80390db10cee19d8fe8a2e716d41f7517180f641bc8a0516f8d9201ea8b6c051200145ae1d483d8a2d3123c1f7515b88d602e28acc2d7054f127407842a3854e1a8c151514b883e1b8a899c05502060a7c0d980b4a25f00bc114512ba07614c2894d12b00f5447e34e911b8ed20e4288bc1bf0f0543ae23f84a4a1270ac413981eb21260972860c04f200142ee08e8168a15310841f650a18d0a182a84dc73b09711cbe02981af0e5d1d6e855875aa12342841ec5021811642a235dc061222d131603086ba8987130c262501580d64052406c091223d202e240914a8d6b018c35a471d80c21c7212dc08f04b5202607e9132888f02442234807857e4302401c06321752006241909a8ffb022c87547fb80ae40823f9c06b22b51fae03591588fc711ec89447e1811644ba3efc057044101ee02e807a80ef017403b407d80ba01f203cc05d00f101fe02e807e8c371a3c30d46178d1e185a30cc68f0c31185634786148c271a3c30945398d2214e229ac6910a6914c634885308b43199c2d04181811a0602117c061045d028e04580a2814b022c052425d811e09720c1c08d03050616046818487b7018c1ed43d980c60f6204fc08b013d110e048844287af018c1eb43df80c60f7a1eec06307b908d6030823484630184118423380c208ca0b2c05f02c9057e02f815e82c3017c0b0416380be058a220c0910881111604884448143022c05043138cd60c4a188c66b06210c56335831489bf19a426f44e38cd2138a270c66909c1137633484dc861f19ac1874261811e098233fc6650cfd0cf6349833c8a6f1a4429b45338d2214ca1a1c69306850d063498340867f1a4c19f46838cca1a0a26dc66909b5097e047825e8b47199c2d1459d8cce16722cfc6670b3d1f7603390908f8f1fcc3e347c190062002399c8030e651c464018710802f1fac00b47178fd61c5a376c7eb0dd91e0e3fd911a8d671fec359476b8ff61e0a3b4c76b0ed11d663b587588e9b1dac3a647158ed61c52380c76b0e011ed63e087b48f4b1f043d2479f8f821e7a3ecc7e30fb11f263f187c88d73203435c47d3901a1f4a3b1c7630fc11f463b187d08f7f1d8c3df47ab8ec61eaa3cac7630f291dd63b187748f7b1ef43ef47cf8f7a1f3a3ddc7dd0f751ea63ee87a88d6f1ff435b476f8ffa1dba34ec80b0d392016404869c9003200434e47e9900e1a723f2c8050d3919563f486548d731f9432a40178d72005a35bc6b7002d1ace359801686db0ce40de82bb06d945060309140a0ff046c02f907ea28f123c8a350c38cd6430a81ac097206940c604b9030a067025c819428d812e0a327f8c06b1fe1113604c844c817b024c05e40b9812602e22d6c66f0b59113e04c844e88a70264229423d80d208f2137c09704dd099e04b826684d3025c134426b812e09aa7f2c0971fc909b604b826c8d0f19b434343e980d60fa2043c065010d02de04980b6816b024c05a40bb812602ea0b4c06702d116ae33785aa8b6719bc2d945af8cde16ba2d8c66f0b6113b633884ec89d319c427444eb8ce213aa042c06501091a2633686888d1b19b43464fd1812a3f420c9c0950325064604a819087d701ac1f543ed80d60fb2805c3af20153ff60868ffca2cf18ac35251498e921cde3f18736a15f03ec857473b88d61a92397c103012602dc05a81e50e5e18bc1b082a48e5f040c04980b7016a18bc394c29f0d491b6612e87290e5e1ff43de873b0db20b9404f838d229141d6026806720e9459611f82e6a1f318bc2365065839a1d86352836103c90fbe03583ee8ebb1ef43b04721a1f21c8238ec2bf037a0ce483283710e3a1fac3ae478d8ec61e32381c7fb0e05458e04580f704f2010c04f5161839203c282cc06900a241628afc1f5044d409e02890269fcf025c7f346e380ca014404240d38dc6034a8aec04d00ca41d20aec06102b9456e2128084a2b3044c24780f0a2af044c8aac49101e10206012801f010142a685480a2a2a703c40148168a2a30b2c17b46ef8fba1bba825c08f21691b76069904b0db9447608a911ca29f043c89a514d8eee1b128a5c05d01221afc8935149833207928a3c069083a17341f6514588ae12e2372c0d30dca450e3de87df0c711b7e06987850dbd111e1d68446a283)) (q (ReplayFast.packedGroup 6 0x5e421c833f0eaa184a7f1c6750c8e1904332928115323f8c30e862116f612d405584749fc7191c32086430d3a1ffc3ac87d3067e184c0bc84390a8d223e3398675177a191c3228665111e0da41c4838b07062c8492285590ad2243448480f116422efc7f18feb16f618bc54c928f0aa24b8a922c90d12121aa4319863b01e249142a88a05a41e2812922cbbf0c8e19043219281153249145bd862f25d149163208643087e18843f487d90c2502a605484b508e93f8e5df8feb16f612d4972833f0eae1ed429985390aa210e450280a908e1223e33a86430c8a191c3399245167a2ef448689090c82199435686ab0ab215ac2b486330c7a03c45df92eb1642223c1ae835f15c22a6450286230aa21a743f487690e9a1f64187861504e60e4a447c305177e14a4486890906a20d4c12a8179111e2dec7eb8fe325db1f643d9488f81e212d44478269015618bc97352eb977e3fac5bd92e90c5e2a649728342a5d312d45df852925ca0d0c54c80ab25cf479c23852e582fa4b8e0ef8a04a48b2ef4486890925b60de42b585690d5618f40f180f0911f00bc11c882982d20cc240fc35b2489205640a8829027e207a424c88f108604f4424488f827204dc447515380ce454a970c069047a00ac0784b838afe160c5c147ad8f5a068296cc35b0d4948de31292d8a2d310d48b484368c9f182434345a1878a48dc26f864f0ca6168421e8310a46f1e743d087c90e9a48da96fc3c525bb15fc2ce52ab8c8a191c95552db86f21ab296cc3c30bde167296bc1cb24a5229e2c488a6a5ab0d9431780b305514b4e33592baa5a334bc78683f91e1d46de8db807aa59f3cfc6ff82751ead13ee3d184faa59b0264049846ea597155409c92ae914f17fc2d54853914e04fc4294db98426168a6dad2cb1b7211646da52cb88b6117c74652c98aa647da472c62911c94b1e3f7874521894b1618892c38e9a1fe482048858c422212960c093012e0aa4151862d252d4afe28f84e6a57b167c21ec7c90e9110ee21d843d20ed4aee3a390c291331fbc3a290c290bf2264108821710bd226642b821311314ae62bf859ea56f026404a85670a8d239631188e4a563024c014801b012a4ac295ac43f0a614ace25f84dca56305440db52a58132025495252af897a141426e52ad887e1862955c4dd25530c44953c74d0f414a962638548a547006c0158220a543170c331529f86c2024c00d80970056406c94ed1db05550d0e3118259068618543aac7d90ea94a6e3f487c90b394a6615480e101aa0bda8f0c48123c14a5e00d802b044d4a569038614a5271a4c3e052918be221aa947c69325014a3617e900ca1d300e403c90e90fc14a2e36184dca513038406a82f2a44348843f25287a466136a942c2cd03fa08f2838d11120e242da941c2c724f94a0631182590ffe1d3c19e420584060814331527f811e0ac4863527d83ea08f293dc10f24f30e8c177527784a23c62082c105051202e293ac10f24e7072c078527187460bc2937c10f24db0734078526b893a0fb2934c48f0971499e1629266844b09c41125267850e07dc1334f5987460e647ac4fcd87221d943b387450fe23f32932c5ef16c9498e2f485e316c149867ef867ea4bf116c22c8d9ea4bb369c0b78d8e92e713640b68972a4b704440818da4a127184484950d584ea435292cc05702a1435604f90d521cd495e0dd811b030100262428611057a03e422d80a10da21c9c3b58443088a002400a91ed02fe098292ad1210949442e024910aa4a7025c16780f08dd7103c26c86eb00f1494608b811b1b211bae3758142a49f04ac82b508b80be422a926c2b103d609cc12e524b891216dc1ec524981de037411e801f010948ee24a923aa0670d3481942f9820a02e2178c2f901b60bc2923d0370ecd49161b9830506a1490e5798a230be22ba2920c57d0b3d055608f8190829f055400e814ea47f131c273523d8a4248c291dc3af07d148e63e387d6a46f0c4c32885a0a46b041c05c52338f3e2012918c4c709d148be30f91faa45b131c275522b816606340db52298fd21f6430c47318fa61cc23a9c753206e4312912c503244a1372913c18d0a8948963cf92238fee41023d8c7b124431e6c26e521f879a48763b78790a43719bc8b35215a42a0c4290cc14909d5485e2c6858b006948563239040a427131c2a1521186ba1a928f8c54d23e143368668390a41f077c0ed80f0a41b130429c520b827e068a904c50323ed481e3ec87e8a40b0da41c852038d3a19048205201a19219f28ffc2fd068547f60fb8268a3f7024404791f4a3f31fc43eb51f7a19241028fac57f0c3147ce24c863ea3e312fc29b51ef80c21dfc8519069214e003411851ed812212143c15125812644928f5c01d044147a6351846ca3cf11d422851e580ae089a8f1c6d30ef147861d6840523bf0f648a6807aa3bb071c0ef91c8a2ab073408891549003017c27a8801203205928edc66f044d476601f80fb04a2104403d51d781ee117c0229020a3ab00fc1fc83d9229a01e28e9d1d11ec6103c7ad51d187f2100c7af51cf809a02da8e6c1cf024a06428e5c62f08e5472629e8fd0a38f070485b51c5823e071c0d38190a38703e40228463014547060c88195025a150a8dfc051085a0212887c10f221e42728dec429010d46ee27881649f87044c1794fb19f62) (ReplayFast.packedGroup 6 0x113c7d84f4181d2035c9b44e5584f2028a36cc0e901ce039406b806b004e006401286050c5618b425c844f0c7e09a405c8fad1f7a3d0c36c8e069c031af41ce8d0107e201ac0338f691caa328474481c326fe3e5c07e847d082e3e7434281b10d4a3d0403580691e3a4d747ad8245056638048bd82309e8301ac0348f1d004a07bc0f48f411dd64e1614887de9c0301ac0348f1d0566016c85c9069214e49fc0458f411c020a4c82f46d98c221b629c1c5890b551fd63fa8682a6ff15dc1ce46bd87fe0fe4680839d26fe1af29b5c4f51055475e2ae909b8f7e1bf235ec0670aee3a32253c6bd094d3ebe0f4822e9ec70d7c0c94e7d99ca39141ff8e489cc339846ae840f1ed1398620193849c3f19d4820439d9a020e742ac8578873b019c70f839d07f2100c7478d0126fe0e76680806b00d2019c1ce8f25270639f21cece1f00d6019c1ce8e95081e3a221cecd01073a01ac73093831ec5398668081c31c3e0fc407480e701ae01ac02d8025056620e40b78e61196206c43528f9921364dac25c91cb1c123ebc241826923ae3d1613a8f44a71719fc8268310a713121c02d81c309ea204407d824505661e0c84586c5000601da70fcd0100d6019c0328e1f1aee4dfc67f4e1f9c3e34029c3c401081a35a270fc06b00ce019470f8cfb270713c44844e1f89de24221cec06b00ca0e7470f8ce919da0fd46734e1f873a387c1fc84031cb5387e680806b00ce387c9c18e60a70313c44154fbf874646a21cecfbf27024ce41ce8848a7031a8435180e7074246a27dfcd0100d601947df93811aba358c9c2c3f51ab54e06035806727023ddc740938389e205bc415538187f2100c7b7533980d64ce47c2d38108060ffc7c253819eee10547ba4fbf9f7e34029bfc4f512114dbe9b78f9908323e729b7c40f08223f027dfd36f1f7d4dee658840f1941464e1fc840508063ea27ecccaf081632827dfc55907e21a9407480e701ae0e8c2bc91930c5e0bd27dccca701d2039c06b8f6f23523f6425c4d019f7234049bd8fbea6fb07bc35d45a38c4e085c18a843d0b454dee9bd840307f215d47d3537b88060fe49bac3ff1f413efe7dc8d0100d63efc9ba840f082a3e5a9bac06b1f6e102c7cc509f8572427a7dfcfb91a0215d47df4fd9873a3f641794fbf80d63efc2078f9a9a033ee403580651a024dd46bb8d7526f3101c6b4537580ca4dd49bbcd8307e635ba9bac06526a30fec1fa8d6c8363008c00c81b102954ce603580651aba358c1fd8d609a033ee42ba8d0099a335ec1fa8d72999b035c00c935084cf039c032802504e2099c99c8ccd04e633429b9c02300320d940a5533984ea09e468a4d019a0224227dcc5771f72019499c85731b0a0fcc6b84d4588f6019402d93731a8a023c15c87830da2183407480d700ca009c00c862b0c5a16a405c844f1a3633546b5827708b6028a9b9c0e7004a09a4316860ca6df008c00c936ea6e3039c06b82f2a6df19c40a8536d831a0c141a9536387fa4d8a959c54d25654ce67dc806500d615cc6bc4fb980d64ce420583f90aee15cc7dc536b81d2035c23284b8a5874b0c8624fa38aee3e8a9b4c4b926cf18ac306533980d64ce41ff85731f354ce62bb85731f4533ae323831083e74ce467541f183e607c435c53658efa428c80b90a70016057a9b1c3f71ad94d862bf861f0b3d35666ac8d3ea6bf183430585890b614d7607380d70c1a18b4179535ba0d208ba9acc2bf20e54d5e3a28314a6ab3dd49a9c3f91ed94d460da80b4a69f18bc0598474a27b44f4220534d875a11029a5c7ef26931d141875347842a430a963d2c70d054d161f98d5aa6874cdc6ae51df802a00148ef45ed80d601942f683d51af54d0601f8079267f0f3499ec76f0d8d36e63138db8a09312f4824533b88163a2299cc06b26720ffc2058e54a67301ac0328ce907e6339a99bc3ff08163da299ac62d20354cce1998688a6630ffc7bc51d58c5a1a92738c4f31ce13c161d491d49d873b0c1258f009d8f01a40328d391d8e092c782532f847e09046ab532d887a0c3a995ccdd02da33ba994c24502e238aa993ccf502da338a992c06900ce01949928cf102e2386a992c06900ca05bc0b68cdea64701a403380651a2605bc73853218ede0f2a680c06b00ce01946c48d0109e635e298fc4f312114c7611a86f902c93a0e0b58e82a63723b409e88929ab308fc6ac484981ce035c17b48159092205298cd2a721894c5e12282411dad20661228818a62b16242ed531380d2019c1bc832ea53b1a8494e5311885a021a987c2b30d751ad635a8230a61b19743308206a61709bc1349309860a4c1e1ae8352a60b073c0b4530387520fd41eb530183d24bfe1608230a5fb139c0a840d187b2034411852fb894645be8b78792a48b013492252f98ee21e1a97bd01107d14bd624e83e8a1ab173493e4181867209d497a81810006004486a52f58e161c2488386d704b6001404f52f386be1a92978c52f0309435615890d4a5df06ec08d8164a5d7017c0e190c6a5d3040c0d480b4a5cb0edc33152e38a7e3fca947c2b904694a060e08164a48b04040424fe380ae16c2502d0cd0d05223e24c83b7089d1d563398675121224345de888f176a159c35686a906d20e241c583830c6618ec59080f1177e3f8c34d8755098e2e6c2aa8a048eab191c32185450a86))) (q (q (ReplayFast.packedGroup 6 0xf6e1d483da9ad71264168863e8d6b477c35a4d4583de4a3a69fc05702a5279e2a689e69a233e0c7c786111e7d34366868bd10c4a2e32686c6210c3e2e1a4f3c5550aa6279a680c99b12fa0f1c4c34cff87fe20425b1c5890bad2d7e5b1926316bd33f60f482bf045d33ee08091ce99f3131c2a2415583a60552674c551209d339e1d584590881336e2e492f499ab07f481845a99d8609142d44ccd82124c42480c1c90206427246fc04b081216641e6487d858e08f23efce3d19ca409c7164717880e118c07c847b07521c5c7fa93028f7f1e4c2514717880e118c02280f90a0a0f2c90e84a2873b0ea423d8463008a470c81086d502b6428c1eb434782164c4217ac02107cd099e312859c83e716f497f41b180ce07cc0d882f504ce100c1fc8e8e84cf019c0328cff07ea33e20f9c57703e5086e36a8717043507ce17a81b100ce21f41fc83ff1d1906c617a87df03e60fe41ff85731f4606c40f9816b26d60bd20f9c7df03620d1c17a813104ce0fc403285270ce213ac26385770ae61efc1f98d7109ea0e7448083f301d2035c03280270032237c2268d6b08b614bc0f98d0d121306a405b47bf8ae603a40728065004e008c6c28d6d09ea24041ce88df089a35fc297845f1a2207cc0d48192873b0e741f893670d4a11d41cf87be84cf0194342857704cd24162a684bf09b5220e2a284548d831b043414879a0d208c21a2c53f03250a361a2828c903308842d847df85ea21e41ff8403110606c41a388190fbe3d9240cc0691e5605ac40c48f78d8a41f411948838aea06c443c816b05ea0fe420183f100d23c7c7d38fb92712474243cc879263e0bd243cc2f500ca4ddc43c82f500ca15d49b58d8890f3019417a81b1026235bc1f98d830aea13b46c484f526350d1e0d88065068e21e4441816b02da358a441c87905ea019c0328cf708063a1243cc1b1068e019417a806710f233dc1ff85771d0521e60d8834702d633321a3c065068e019c67b82f526d60d1c0328879267215cc6b24879868e0bd403285770aea358c6b284ef10551b660e184f502bd0d1e17a83ff07f2100c7b785771ed90bd603582f5068e1b6499b85771ee91b6617a81b100ce01ac1a38e8102d63e147bb857527023de21a3c2f503620d1c36c816b10711b6603580670db10d1e3ef806b02620fc407480e701ae00942bb91d309da0d1c48284b90c5618bc134890911ee220c43c83c50a023e6247bc06b11ee14047a28e08868f1f7c035806900ce15dc8e9937b19aa3a54792816b022e42bc36286f3238e3e4c352834720fe3aea66ac06b00d2019c0b8840f1d123c7408b90af0d8a1bcc03580671d12471c7c886a50aea0d1c7cd8eb9037e46c2408c811081610447dd48119f2e105c7ce47df874621223dfc0e501ae46d40f247a58822328236cd33b1d2513e633a84f90f4a488a2d4c2411db90bd603580650362357417a85a88bdb023c0f786b68b5301ac03285a91aee15dc0338cfb0db2045c2f686bd83c20cd22f6c06900d6019469a806719f6039406b857303ca35e41d18577038635446ba82b301fe11f440890b48b530194035806719f605b441542f580ca01ac2d48d7505ea4de46bb434781ca008c0d5834703210bd6032806b0b5235d40338cfb1aba2fbc1f8883902b615cc6bc86d90d7a1a9417a862d0c1a0e7217ac47d00d201ac0328d3501ce035c3df85ed05660afc6a88f5905e917b666a806900d6019469a80e700b6009485390b90bda1f7a66ac0e700d60194012808f0fbf09a46a347bf81ce035c035806501fe49e46a845ed83de0ae41f89141046a16d430585ec8db31a141ce46bd873e0cd22d4c06500d6019c67d85750aee35e42788d768ac316ac253c65d09d50e76035806504ce35a46ba84091af5099e9b18d7307e6361a0f9ccdb07e633520d8c6bd073a340407380e500d6019c032805b04ce33f43ef81b11ad233ec67485771de6070c6ba8d3908fa335c04580f908c63fe46a882b3094d06c63ef83f101ca019c03281f319ce33e40e184f50aee3bcc0d893631ada34e436c8d7319aa03e46a280431a3616a430641f38aee0fcc24387df01ce0394032805b03e621f40e184f51de634e466d8ff91aaa34fc3df85609a7f022c15980f70dcd34e6887905f05261cba67ec6bd073a333603580651aba356c1f985771ac1241607480d708d612e243ec06700ca33e41f98cfc83e701940f947df80ca008c00c867102a22f7236cc0650cda1a142908d7311da0f141e0890522ce237a133c6bd073a34041f8806b00d2019c032802300322f8c69a8d2f19e2337c69984f507e60fdc69c8d3f0d0a1b6435193730fbe052c666937106be21f41338d2c8db301940348be31cbd1af61ce806b00d21af4700840b0db215dc7914e5f9e821a9236cc39d0aee1b64700841108161af41ce83f100d63dd472f8fd91f761f7c7774ef383621a92777c68526bd1f7e3428025066a406c3ef46d99c02104420586bd073a0fc403580251ed23ec436c81ef03d23bcc7d68f43270a3bba779c0e700d600947a38ef3052209a27d8c06b1cbe398c7d6c6851e813da6700840b073a01ac2bb93548db33804208840b0d7a0e7403586d90aee3eea36cc39d1c02102c35e8d010ab20fc4074806b00ce009c342935d1e823a4c7b081c301f6091436c880f0c1a16d4987862b0906) (ReplayFast.packedGroup 6 0x15643545419892e1142a0bc48d08a150568368778a8270b7c5115411a07614caa07c6910d1e2dfaa06ccd528170c741a854098b124e5631585aaa6ff00bc01984d0a1cf04f49bf502d892e113a1e0c3c120591cae0f580170e56439a904c51127291ace359876d079940a62c485ae959b19d49044a93959a18a43108a92959b2dbc3118a8294cb40a45668a64a80f06dc08180b8a80b191494354038cde162433151f7a4061d34187864d0c8e47daa00cba90c462a525d0c6910d1e2e82057c62b004202bc98d438f85be0e3a9ffc169065d206601980210b1620629fec6650f814fee22893f9892e4fde24c86a895cb1a443478ae4a7e74fcc51153f5944617d456053f38bd62bb2810c66520412b363148acca7e3025404b8354a7cf0d7c9e5818906be4f2c9f3818702d10c360d888d686170c2c1868034a7df025404981b6a7db06341af93caa01b19ac80652038ff2480a98dd31b08e54fae1628268a7d30b4435553e7860a0e0c9d78330a06b0d4481a8662a7cb0dd435647ff8ffe40ec7eb53e38262459a9e0d3c10c42188c546504fa09e14ca9f0cbcb0c462a729efcbd90c462aaa9eec4ff09d912ce25d8653096520a61b9830510514f6e25d84e6a7b3176c2ec93d7893a0f9a9eac62b114d4f4e337862b25e512ce25984eaa7a307ec11053cf82f214da9e6c62b240d477e8ef8734a7970c141c18352a7930c141c18350a78f1f043b28392a78b16242f085aea78718ac2d85383903e0dcc9c153c1971a18a455353bf97a2189c5535167a2ce190432692c4a6933f843f7865126914ef6323932ca777014c05a51d1a3a21a0a9dcc66b0e261c5481b869d0c9a0c429dbc43d24814ed62608530a767163c33153b1842e085451053af99aa0d429d5c65d2755459e3329166a75b19948fb53ab8472177a900c6652401104e209840d08023e5a9d4d3a90625459e9b387e50c8e459a9d4c13109d54af695e8314a74f131c9d2c05709d54e8e1828358a4c3187c93092dca7430b641c9539f8c4e1f029ced00f25b94e6e09e84dca73304f499d53978e9a191c1875395827a48aa9c9c02120014e4608180b4a71f13d46d4538d8f9e1dfa9c4c3870d5947e68fc8612a70b085450d5381887a0c52872c76921c94a1e3349286900b19a49c08804a707335472f53818f3e38229bfd2a91c114dee0bc819e9f2317bc7c840bd80aa02f2972c3b525c94de610b8314a6ef187c9bb50298c46188452f4a9f86b60c148144a8b953e189c3128a8a953f2a7c3148b84a6ef188c3108a86a6e704fc9154b3580aa02da4edcb350aae276a915d2ab24554136826867ca6e30854920536f891a113a270c74b0e9a1e7c34e864b09c14dae1c186aca6d3413c27053678cd647da9b1c3af092a113a9aec61f0f814d566c282a4a6971a3c2bf861f201e167a99dd1d120814ce67e784e6a63f17bc560531b88aa123423a5311823e052a982d35f0b654bfe162826ea5f700bc018826f01de115293cc0eb01da49e297ac131218947fe0bc91fea5e300c40108150896704c418840e9896603c2013c02701d143be87790408d0304f434051f58c3e47d296fc335188503a60748454a4470edc22a47e78d1e160c33987e724454a7625e8bb4a51b1a4c335928ca51f1264168927984de00cc22a52758a0614345ab52698a062b82932c32b24c7073c0928192a46708242d8522ba08248a63f787450f3241e2912d34b0d05488e3f7867e99d71f043f287ef206e33ac33f52078bfa4e0a8fdd23309c1477e81b8314a3a34d5c3f751cf827e283236ec0ff0db9461625e9184a393008411351bb804a039c13751b98cda1a92821d1ff2086430a8d8c5830cee1ae28d0c3c52059464e25885250af1461609f8675244945ee10f85b0a2cf40dc188515b838e03c288cc2c505ed138e271910fa54e0c52818c667206143260fe82cd04dd42be20e85df0c0d427606d80d904de00bc0c850318d1e187c818507989ba413e3298310a08b1fc438950318afe48a2810d0c90d052ade349868f156d407e574861f15dd3f9607e92fa83030ad40c04fd9837a41e20a2c04902893ef634f929c9f7304240434801838620027d8c2bb22313eb624e91b89f4f091c80f480b81fa202a6bcc65f1af133fe2508cfe9cab010c72a45ed80c217b27d1c40526c53e6e8c9936e9f2706fc9784f918c3e4b7a7c7c1c323753e162f192649ed303e48c24f59822649a27a3c2c924e93d161af922a9e8703e48d0425b8576096a223c481088d200e15e88028ffb00e43fe4ce788f2339a1a2c1d306893d061658ff89e7f04949824f2b820e456a3f0c0f50fc10a36167828c910b18a44424ef383a64722777c2cd1fc93b0e23482931d263b0c05c41f983f24112761c01f004209a4077844e9d7716f435a4eb9831a151a74ac08d011e47fa749c0db01ba09a4019844e8e6f248c39b88a09d1f127c16880f09a3f3a3c68f82451dbd3a3e11f82411aa51cde3358e8f0d1e187444487e90116023c39b8283042221a2747c68f0c3a18b448b920723f53a3610b82828d871b0c7e94e8982620c52741c51f0af13a062fe8689063a176246ac5250a4223541e388ce9cbf0c141944e09827a4aba700c51f247d36261bc86aa828b13640a24d85805e00741134d7986a60d641ae90349ae303ec35a4d6d8cc20cb2397d10f0e5d)) (q (ReplayFast.packedGroup 6 0x3c842db8f289f6b16ec2dc8fb4aa0712241d483f5295154061fa83a903de53fe24494a88be753fc2f98a58944b294c512821714412bae108821315d553fea7f8a510bc62952a7fc5eb0be22f3a2f9cbd30bce2f5a10dc5f317a5010e021827904363952829d053047953f601c809ea9f7046c0af545da8ba052aa7cc1fd0b9608f2889d11305c953de33c860ca9eb123425c54f389e6145aa78c3ad09020f62a77c03900f153b6290868aa9d70bec19f54e9811e02346e04e0788fe12247035063811e0ac41399062a9cf1dd436d51bd821a46f2a72c051044e0884a71c62d0b55538624a83af07dd537e2dc93010e461f442fc54dda3de0f64a6dc00f002a1aeaa6cc5670a894ef62aa93aca6934d2432193bca6934d2433f54d7827e155491554d588f21292a69c13109d10ede32e85450a920edc816444d892e1132a68c5510f81423629286869ae30acc6b8478b94ae188451d4727838e0254088908c84bf071c0c8425d8352071c0c880232249002631782f0800f184415b848508b6002413a8007000a110c12e91070f15002622d82750c220adc07f84850012028c36887270ed6097c0be84448dc3017437054cf812e024c15188548e8303fc17384a50f2a1d02a40c183290201e246fc45911bd53360e184f128f1532e2439302a99311ec2799302a98f025c16680f0a98b12041d683d6a98704941a246eb80761baa8bac1c322e953061d483f509b20f2aa5fc0fb00f552f631688a6a9771dc41e654b9891207a4a5454b787f23e92807d00f04cd52d634982fd0d7152ce3a2869305fa12cc35c528ba51619f2a58c06b00d2019c2ed865f066152be2ea946a9a731a7c69c4fb1837a3ec2a56c0b32395184e30f8612a857187ca1554ab8c5e45ea96ec61f25b9395607b8e549eb310747ac4f338c5a3cca1cec05f073910ee048843aa12f0b0c84b508980be42229b2c05f26c94ca61209328808f011c20083a90b3213641e754a98b7a42440f954a7881600fc03c539f8cce4e7aa52c2ed05d603c2a51c54f0fc94aa670482fd25515286354949f85ae1ab2a4ec04f0109526e31e86aaa93304fc86243c18aa60f02a4bc111217d33a66749039a0724312a4ac6ab05a24fa41aa812b0325524e866867ea9230bf4962c1372589112e2258542a91f0b2c937548d86fa0dec078548b97b218845c84e859c96358c0b58e84a913024c04c8472a8e73e6c6b794731b15521e241852f2699040608080b8a90b162c2d5418181ee0602a41c54d0f8120ce285851311a1209e413854f1065520638286c6a8ff131c26590569e67163410e85ac9da7071c82b427f84b209fa1c7c211071d37ce26484ea961318a43118b08966f18a43118b3686af025404b83569bd337a47998df304ee3b8a6f4ced304e609e46f44ed39baa09d4769545981aa0384177418b8316516219ec25906793da60228f68a8fb07dc136547b8cbe16aa8f5c02f23d551e608b815ea8ef0b3c1374af195e229a2a3ac61104b9491e1da844ca20b13ac33084cb1f9e07d47b0d10506593d76169823c871f0e3c92390c29aab35547ae83f91ec151ce1fb8d76a8e351a4331545f807601e298bd45f1a324c5c760546f8422430aa36c32d1e7b04a43314ee79eaa3b9c1398f3c95e32aec12c8af09abb0ff420b8d5ca8d30c1ca3647e78cca1f9aa2fd46928bd51b61848034a8d70b5411e5469849608fc69754679ace3d5c1228f18a8cb3f3c01a814709d1518e0598470a8c31984194545f9dfe4c5c6a6545d8242048c331545b86120ca2a2bd4571dfe09246a65459899e1512a2bc24704a234ba964c6650a064b2253fcb5914fd5156266844ea8a72b842838ac0a8a3085c95e4b598a062ed24c2c9850a0614444c64a7f9302142c5c94991887211c24b8c99112e2143c2828b5888931124238494b975a26842828bc28893479c22490088a1b1434289897e928f251c53f85131295251e283850b128d2e66a299450930b2e642858984a8a351445cd54538a0614444c754518a16261a5aad23f28a126465ce89890a122d524b8c9710a02264291bc57f246d2bb62f18aeca8a312c427384ed099215e40d7944fa01211baa26c217154d512612a9448a89705a4a23544988721862a23c335065d51162bc8569241d184e2bf86128bcb17945eb54438bde17c4518529d897e4a72a20cba30a9e2dc2a1fc5f1145d4e1610b9384a44f159c913543d9556085c579543b8f0a1e42a1cc5250c031804343438786be0e1c0c383529b730f0c2f98db8a7d30e149f48350a86f12d425680f0a5db184c97685348fff1a3c2a787fea77b4ef42cf5435862a04c427647f58fea167a27dc4fb0fd94ebe1c193aea573187c95c5433a1ae128aa18c0ff09491fd63e487f49fbf3f7c341461584aa18cc30a542f84aa09fa95cc67d1fbf3f7c95c5411a8221d0aa16c3c7078a2d2a895d12b0f85157606987bb0ab94ebe18293af1cbd110600b84850f0e1102897c057225d4efe9df86230c3e2a82a15c57f0c29477e10b91df05054e76347939c927b084c49e5429842e4cb699692b8a84f1a443478bca978b1a443478bc4a84b1aaca11c49f0d5912ae24c92e508a903a625580e8854f01ac1534a8ba6ee2a2aa10c3b107dd4d2e333934aa55304f4954541f80a60542a0ec6030d0d1b7e36f84429d031624740541b8c66) (ReplayFast.packedGroup 6 0x37c06a839503ca206c09893ef06be0d94442883f0cca026404980971026232441e891311d223044458827027604cc2a792bb05b60b8488f827304f208341b5843b1bc9206e95b891311d220f42a78925000e18848b3850b12190e560f08395107a04dc428439f8a3e13b21cac01b005207840a580d50126025c015809520020e5454f839f07464b041108d471c6e38a46cb8ce104a209e442a439581aa006c800802903c2052c95b8ce510b20e541cd92c11c7a094440d48598132391c04b8e39012a388c1aa8e41067222d4456843f1179215e48f8918907f1a4434988b4904f0e4c41f87670fe2209a41fc665278d206e00d80290296024c42b883f10b2206c42a8137013a366a413c82711ca153c7e988e091cb3f4c481488591ca2214546491fa522001a48dc335065521c613b82751c55001e00380e3005a24a41f3943907dd20463178fee8d7f197c2eb42ef8bc210144084007800e038406a8929123621c417782f725810bbe435891b01aa0384177824f04a2017404c80930112006c04b802b012a088448f8ed71dbe3a7c76e8dcf1d9e08f4190831d09020eb420280f50b6a39d476c83d903760aec35f487190d6093c128891b01c2035400d8097005602542f0868910e224841778221123e3a7c767831d06723b62490c0df01aa2482438c0df01aa21c4490c36503c921c6127825100ba038406a80990126022400d8097005602541778221123e3a7c76e8dcf1d9e3b7c190831d09020eb407a80391cea4e8c76c88bd0376046c43882bb04ae41da48fc0e101aa006c01582ef0442226a48dc5e12665226e1248251049e3afa2b1c4c10a65001e2b1802b01c208f444d80e30bc218fc49487b90d0e247c2bb8006918718aca444007800e230c6a04915860a0d5a003c097122a02647908093012a16e42db80071d49245648a85b90b6e3bea48acf490b763bf2461c5bb1af922e604b8095060a407244dc0e101aa178417b93331251158e2b185e11136006c01585e1044240a244dc58929c521b66c985991b3d158e2b187b981aa006c800475b812e02543ad4563812e02542b1875b87064e8a2b1ccf312361ee443685b70b760384049801b012e00ac04a85e10d1208f41138d131a5634146678d4103d609dc2b18d311f621d6c12d4563863e1a9c67885631a791ee6070801b012e00ac04a85e1122a248445c9333118608f44318227113608548618d031a2a344c3a28339048e46022b1c0951a0a06ec04c8d37075a120427a852f0ac61ee485183d707ee34ca687c3ad09020fdc22f913d07b10d5604b809506a933ce67989290bc21a241998d0e86ab0d6c1aa4d0f81c20354049801b012e00ac04a822705ee0a8c9d18d491a2a350c42f824d10a933ce67985e10d1224a2679c91b12520ccc2f080971a1e354c04a8d070b6a0c7418f85dd19e61a9c08d88011a95354e2f080e101aa006c015831d0bba1a9c17b936b044e352604980970546351e445892504b22302687c5e10d0e351c18e80970132352404a8d0f0b6a038406a80890bc234dc2ee82b903de1a9c6c081bf090e1aec12390fb1aa5351e04c809319b203e42bb8d7e923724a404980e101aa006c04b802b0bc24ccc1138d1d1236335e17b82a29237024c66b80971a8e09dca2c8855049a3542436c91b0bce21b2253c4a72785551634786210aae1f02aa1c69b1d9717c4765517b8c5a45eaaa0c58d043a4f0a09ac301026a0c42a95c66f2a5554de5fc9537197954fe21c8612aa7b19b433894c195e653045d6553b82121b8aa9cc40b195554de1ff8cb495db2bb457455358b6a181aa99c625269154c607e80fb18fd54be89a85d882c3045c0b0552d80f246768ce86ceaa570a5c11155278ca20c3aa92c66f0cda1832a8ec7770f4d254e4c7951d2a4e254c084808722ba19b40f09525066a324c605842b084a54a664687171911549e4c781710cda2fa419a81e112a5549633681e12a470cd46435521a29a5312a7ac467020e53d2835c6271e01272e835859c92a719c44a989cb0a2227c409b8ad290f31dfc0f482b310f1547e0f482b304614e763bb876c9feb11ec7fa94c4973b10746554ae381fa529a4e5c66d1395281e30f939c93972b8c3368671173a04fc50348fd93f604f44e5485382621a84336867127de214c47e551d949a19b45e1866f0be22eeaa8dc5111315530609e89a092a719c44a98931027e25faa47c049298132ce27984f119654bb6310843f0a9e4bb281ad2db1ab236221a7c34f1de640d2a36c6711fdd3c9e1099360876b0ed429d84549e4719c4784c329065a0754a36816882ab15240aa85429e03085c9a44ecb842a4d22740c62d20b5376e74086aa9ab3127ca474d279bb635646934ddb9bb609141208ee49bb73b2c1258f08800f3c8c7938f01000e376a97cc2ff062147960fa91e4a2570eac22192f907990406026810094db015491a4a5b94da296c10a8a1684cf153425f857f078e099c21f912aa56b130495a55198c5616caa8bc09705a2525aa8ac2bf04653aee2448ebaaa270e8c8a8533f807e0eac22f933f2a1d544622f8a8caa1f03d403d5423a84618faa86c2d104dd542e24783ecaa1354247748f57047e3c62a84d509049a090c77f55099dae091c760548da91a1ab2a83c3c304cd541608885789f6b19a42aa87c09e5314843434f219f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x351c6cc8247080236847c7913d9b2e433c6c982a304e6287a200cccd1b56091c2fb8da71b3e0ea420085bb0566042480090cf006e364c43681e922ed17de6668dab021246f404390cf1b4a108c6c985f71b41351e165810922860bda666d5151b4245946d69467199a369c6a3848708f636a47d7c5751b49351e6cf916f1b2a45946d68faf227a4c0c6a3877e8bef17dc6cf5515884a3ee2a7cc4111b3d237e1d588de9f1f12740848065012e4b5c1688d9d01e2458415f81cd038e363c6d492511f1e1bec6a3d0691a8e07a4117823f28cf366c7a08d989f1f3e3c6d38423010600849eb5159800e16ec2dc8da122b236b2008c1c100be4c7485390b52172004411a531d8016003498e5459855e0b1c6ca81ef25df08d437c92eea8af0ac413982e69e7b049c79e53c788f211ec9c7cda329c236829c6cefb1b294df61ff84031b4a15c46d35375811e0aec853535b88f611e423e847f1b42368c6d48dad013253846ac8d731b3144fe15982b91b3244fc6cb52df875e3fc2964c2412577366c1908d94a52300fc6cf527f8642363a90ec12502d146de6c790919e7e36427d7c2af05620acc15b8d971b2a53e46d64d19847e07a415984991b4611ec83791b7075a42441ec85bb1b5528768378d9901fe092c01e807b0d8a41f450e8d9505663eba50ed06f1b3203fc125803d00f61b3439f86c50eee11dc3f185b5040236b424f84991b52368c04894c509ea363c79f83271b2236740de8d188403366412580ff056e4a1417382731b2d042e1cb8d9a810307d46c98081040207f46cb820901ba042c6cc82a304e648742128dab0b5e21b41268a1ca43b00cc1f351b7a6b61dfa8b7d1651b5a0b542e5823d003e400a8b2d16f22ca36628b7cd9f091244f46668da726061dfc83490271b2645bc8c0c2c7229545be6ca82c10b7a07a411a51658212367c89e8489199a021c6d383f108564c0c6d2915fa14603fc3c984a8a29743648a1c3a31b354246a628ccd1b4e13cc848513d9ffa42468d78d8e9ffb13cc27a8da70ae636a277ec01d010517de1d4906f08f6001c2fb90910b32366407f8efd0b76365416a8ffd07ae44f424c8da31206487446f513d821201948b080f11b1e07349c74ffd8b32012c1d487790ede237c7fe8da2a23f093c1268ccb212236627fec7810d9e1dfc3e7906f21d2332c2fb9091093236647fe85f8a1d303f403d4ffd8b6e36b42dd8d9505aa01a43c086cf2146001c23d806301fe47647fe8ccb021203c40dc81cb214e0ad46ce4efd9dfa0f62848cd9b0bee0b2c0848ff68bef367c1d4906f1b5a350c2db924b1b321dfc81387cf10da17dc33c90f11b3541ce07f84a8a0df0fcc6cf4ffd8b6a02446d1808f1b2e350c6b58dac9fdf09cc8b24fa79cb2365407f87db21461ef424480630fc616d4942927d1b2e0b4c93f8d9d03823d266c78d318642366a3f1cd310fc53c862db8d9f10da0fdc9258efda71a17e21dac49707693bee18e8d9a9dbf402c6d04ea5811e4df2732c247047e09146d58d93199639647fe8da49cb3381c8678cca9c0f03fc160824507fe3aea6e7c3f91b3d360e29f90248c6b030c2dc8247213e1c8c3b186350c22360c6d146358b720acc31a4d83848e06e46c184a124b636ce24a806b0b72091c9298d9703de427c7d3907d04e61b146c98d9f23b2452c6654d839b4a350c6d090251b5e360c6ce4daf838a06f46d4853f1b21360e6d28d431b420ebc03585b9019e06e400382b317fe360c6c881bb037e363c6d4853b02d20074a3882330e460edc3ca84572861360e29f8da90386363c6c0c31f1b3535fe6d285b50566000489b847b08fe11f46d08dad1ae636a2000c001001a46da6b9c1cd093601ac2e48dab000e18f46b980f09afb024423c91369ae717246d58109199617546ca82470b6a1a9c6ce8d9f2a2a41bc8ec4d53a016368a6a5cd8f24ba41ca6a4cd9d064e363a6a3d0cf1b25350e2db83fd056e11ec69883d922861dfa698c3a91b3d34ae6958dab0486409c6c94d2b872a0fc46cf84250856368470385bd075242444014b258b7a0ea424483de94c329849ba8d6e94c30fcc1fc8d8293631a3c5924949929209dc1398db2929336bc13a8e74925724ac4a489b9027a26c24a4c13702722982495c949125604fc4a14b258d221a4c5924d29a4be3962693cd271cca117c6d24d2788c611646d14d19856a1b8268ac0fd22de240a689c6f720fd33ce6268c291892290460b4cb3893a32ca670c66f22bd32cea5785d500660fba610c49d1e8d2a366648cb50b7a319a520c4f312a524963369522924303d4874491f8cda0cd460549198cda4b7a0a9c05302a524363c887850885240e22c94d491d303f420a952c91cb29045298503149123266198cb1184232cc4a948b5893a0fba44dc89b0b7216ec65b489b98d216dc62f488ba50a4a0c15548858cda0cd45f4485988ce4d8a42bd08b26ca215600983d690a321447748f190482359a428c8510492090c68c48519d82093c697483fa8ae519a41ec243049234a23d8c4bf0f6214c240dc12b0321204e693881b1136204c693881b1136345a413c10d2939206e693824d049e090c6964813848e344a3ffc3ff07e635ca21dc4091f6d0e56085808686d718843ff420d8cea4b2209dc4bd0a061372099c13722cd001e00388c310ad001e45192b7000e) (ReplayFast.packedGroup 6 0xeac4864ff780660fbca7088b507d611dc24d8da31b5a0244a538d9503fa365c3088ff7084a332c6cf925f075624344044ff783fa365c15e81f51b2636a41f48dab0102332c127803d1fee35260e181c51a91529e23b81e7294e36ac83f913d8b720b0412482310e461d8c89e54a787e210946658d9f24be0eac01f88091fca1e4412087851b26110c0fb86111b2d51d620e9182a767181c2f98daaa7570c1c9d593b2a5df0b0427a85bd25dd4d9623f8489090a36946d08da301321faa9acc2cb01e20bdc24f92daa61f172c93e52c988fe0b0c853527b9b3a42460e08d8f037a4242938c00b02d149461629548a32f0914a5f50e387d212846d18d2729a942fe16590be9ff33fe46ca8a491cca36627fcc03f075212241fa85b507b21e0436784ff21c6366407d807906424972524c08119962ffc6ca8a490482366c6c99271052b0a6414a86a4949336546cd8ff9058a365ca808d9e821729240e28d9d0216465a524c3ff07d2122403182bd011e034c3c186e7202e1b143c0925124f616f46ca92831b2600f403d8a491b1e13d442a9174a4f7023c15e848924a2018c1f490c720d21b9c3c083ff0ef64c0c6c78a4910063652928c06307d21b9c3c083ff001616d43bd93031b1e05a418481292592500c6c28d929f7f0af4a3a488b8b6a3efc6ca82c705ee0bcc1b0888b0c5a181c1998d9a9f7f16d42de8dad093e3d06165863e900f3d046cd4729a50a3652200c08f04e61ce217ad36507ad075e086808682c741a46a2400b83ae332c00583f1100e368407680d902c5075e00582f51b4a102c6cf400b85ea3694005847d2a5901cea538d9e80170bd46d283e9001601cc6ca81b9080207240e381cb1996363c6c892511b3a023415f9137211209146cd81d71b323d046d643e981fa41fa005d07f0b6a201c6d082f51b4a01cc6ca8061037203b493d8fbf07d248ec1d38da31b3e024492f803f0016429c370877104920f346cd8dab0b261ca293dc0732a2636527dfc5b524f6367c005cfbf05ea36940398d9500c206e4a5386c50de61e0c046800b1b2242dc0e78d8ea4f7201c6d080731b2a06e42108dab1b3e092401f86e1012249ea403c807261d33f61f9918e900f0bd46d2847b00e6365420081c7039a072c6658d911b52367407e84f5100d0bd683f94af261e551c17a80731b2a03ac37d906919fa09148a58d9899fb01cc6ca81b901d64d6467e914101f6364c6cb8d992a930a1c7e155478aee3efaa89c2bf295d44468888d9ea95f072c6ce53c7840a09ba93dd4e11b453fde20b8ff6a2ef03ec83fc0811995285ea7c807c85eb07240e38d8f20fe3642039cd31010201ca0ffc5cd047901ce0398dad1b1e45dc66540739b1e03ac03994af1b4202046658d9b038e07340e58d9124a236a46ce82f522e901ce0fa81fd1b2e07fc03980d9038e072c6c883591b3a366c19c9513142d425e20b80fd1fef11f43704a179b2e364c6cc82a304e6285a17ac6f50dfa42ac3c082f503ce07d40fe8d931b2e096c138827324f6366217ac23d295e16d42e58da11b56121c202930282c70bd404240739e9203ac0408ccb00e6075c03a8dad212e071c0e681f524fa49446d494af0b6a36848ba84f5090e1bf43c083dc80e706e40758ccb00e649f49428d93212e365c12592c91b5a023c15e8d991b1e058c8d48da5278e03f40e39251211101ce9878ff71b56172c6d685cd1b42122466580732a5b07346d441639996366c12583a31b3101ce6d084f51b5a16d40dc81630dfa1e0498183df00e6003c00990892a470b0c6a34ff79996036407582511fee366a8b2d01902c542a61ed8d9ea12f364c12791651b55075e0eb8fbf839249720ebc1d7212e36ac02e80eb0392071c0e681cb1b1e36446d48d9d22ee366c6ca90a901f603f46cc8fbf1b4942a6161808d037203b437388070ec613d431c8da10b6a42a284bc1c924ba425c6cd41d78916537c6d481d724b9425ea6f90971b2a45dc93f54df891211fc2428da11b4a368ca33c41b2015425e2dc8249212d4c3e0e48d8ea12f0b040dc81c7039636446ce808d0466131438f80fb0ebe425c6cc51779b36017c06c80eb22ee03ec7fb530389ea0f728bbc1cb1b3a0b0c0e68da90916071c6c8808d0372034c373875f0ec618e42da928522df3ec46cb4ff79fee36628b2c0ed01d645662e5863e9b67003c6cb83df0b6a4a1231bc28705e518d6035800701e2494c15782d30592365c6ca8d99011e07bc8ac823101f64c3c39186350ec6105c31b8da50c2236cc6d1513d858211dc31c511fa002332a790c5d5116933360038ccd1a8f3bec6ce4ccd856a0b0c6cc8dad0226124c89a4a49a5064b246c9486d821e45822fbc4790756110a040cd47010236842008ccd1b5617dc6d38d9f0752366c867900310da007c1908d8f09e62924a358f211b5929268148a489a8f366c0408da108023bec6668dab000e042403290cf1b26093488f8d991b4a0b1ca8991550d6102066668dab021202046cd90cf010e364c211824d1b320e8c3438334810333346d5840100ca04240408da9039a001c24d91351b32531c89e40819a8e100404094ae9a8f15642008efb0d6110066ca8ccd1b5604242008dad22ca366481380871b260fc41218d46a2cb33346d582470212021c86783f11f1f364c6a3c86d29bd10066ca8ccd1b56)) (q (ReplayFast.packedGroup 6 0x368a118c02f04621cb48bb887d1b311cb635f80731b42008c014800b091211ec6d68da505aa525a118cefb00de08c41f491771b4a366416391a906124372118c2311b56172c6d6872180e6368424486bf80e636840378d8f011a06ec08a830b1ffa42d2118cd9d02f201cc6d0806f004600a400585e104620b5435f870988ee11ec92d80f08d7f01bc03981790bc208c416a86b11b1e06ec046805f0616431c3ae8fb106e2365c19b90c884631afc2eb865d025d08962478da480e701bc6c7805f061600c40398477093612542478da91b4636940e1809107d21b9c3ca822507d60fc44818d9e844b01cc24d8da900de363c23b81c3091e36941f4830b092a368c048805f218e1ef424e8dad025716d431c407380620f9c037812b202e1b2c0408ccb0e1236541188d9922ee096c6d2807324ba10841128d9e80e745dc039425b8836107492e91111b5508c6017800b04620b1c12d47098102332c09590170d961bec83483f1061608cc3848d99018a08c2384c3f100de0c2c1b682491b56108420e925d00e636921b6c00500f508ce1229197000b0014117412b80de363c3848d9d0e42033c0dd82311b223664040812b025a332c1b68d95048a0c2c0188bff07de16d42e782331b5a1c8c3b1863886db0b4c1b647218e1236741f8806f1b1e0c2c08a8031004642dc04083ef199616d492e841b0842366c6d28dab07d24d6c2af831d1b291c261f8806f1b1e0c2c08a8023038242dc0408ccb24ba106c2108d9f1b4a36ac9ad803f07d208c46cc825110d21b822afc24900021312118c06f1b1e017c18581150062157c16582c705920b146d68d951b3a365c0e0808f0462429c1f48da507ce106c20e8dab0b723514834841f0df6332c92e91c68df31be46a2455f804600a4005913886db00a4011800b01e201bc6c7802f17fe070c0dd8da91b22477409590190479096e9b28dad0baa08f2118d0b922e63512112d1d91b55034e385875d220e1c1c85c81ef04b608bc16f836c80df00c40378dad044a157c069806f1b5a0b546ca823105a2365c00e80db059636648a08245223d08c6069806f1b5a0b546ca8061024a364416b8d9d05a2365c19c82cb1b3245dc75280ef011a0c2c08a80310e3642e43828789214d0896069806f1b5a0b546ca82d11b2e07bc1658d9922ee0b5c6ce80ef024a3644094812706162ffc2da85cf254236846d582470f761c84118406f9d4a034c0928d91011a04a4093830b17fe08946cc82c5058e365c6ca872d0e3601bc2da909f1a56332c1248dab0e12404c6d047099b2a018424490f307d2369452481f38aee369a037c72d0e36034c1128d99058e365403081251b220b246ce82c51b2e0ce40f7812706b23a94046830b0e1243cc3e78da10b7a07cc6958ccb00de25823e7c0d301de00c41f7472d824a364406982251b320b246ce82c51b2e0ce41638d9503de3a94077830b022a00c4855870504c20614308872c844b4aec06980db003a08941228e65048e332c6d087f31b5517e694886e0844b45dc1858031003a00bc89b847f091212143848da51b42368c2da918325be51d41f88d9f199636ac8ec8f8f0d9a1cfc3e782e7044a17e289bd17720fe3a940928d91011a0c2c06980ef006244dc6d085bd098944de1f783e70b6a0fc489b4ea581a603bc06d81251b2204a4093830b0062008c01480c3019e06fc0de8da91b3a40140408f4705a636b46658d991b2a09147528da126fa3aea752c00b17fe18d46d5901307dd36066d185b529c1034e0698d811b391eee0de830b022a00c419c8ea50f130614240872d8a5211546d140d3824a364409380d30ebe0da4017925f22dd157e45a8da081a7157c35881251b2206f46988d9500c20234094812706162ffc069872d08f611e46d08da30b9e5382396c1270abe04946c881bd011a0c2c6988d9500c21ac406980290046002c23b80f10f1236a438f8369005e36948ab810d1b32332c122863f0b6a427c396478988fa496a358c0230052002c07983e901e2124c6d2455f824a36440de8369024e008c014802f001636b435880f307d203c46d2848f092212346d08da91b4614bc2af8789088e1cb692f8d968abf0fa46d284911b5212346d1852f018a1eec2af4709891212149c746b19b5a04946c881bd06d234c46ca8061011a049c1858115006200bc92f8d9703de0ce439682610c22368ca5380d30e12061429490090d61529e01880230052002c23b847f0912113c6d28da101d2460a396c08d0616045439690ab0e1243cc0c28489090a14a46d090251b45497e137930704d140662e986628e1b00bc11e430b8e1a0c2ca918dac8f1b059480c94c486171c34157802f061609bc6cb82bb1a8d0c2e01482af00461c34018801d005e2ffc185878d047a46de2e886628f1b0abc017812d0f1944fe3538da89f274c1c66a83588f1b0e0c98593a28e1b008c0148d95057e0acc6ce8d991e8e365415c8d97055e00bc13782c11b5a12646d1849f1b52008c89f8da50572365c15f8d9d022a0cdc1a68d910a5e3e4c386878d19ce367a89fc2c11b5a002c249913e863f071418f8d9ca1c7070c0df91b68abb0174035847d07d22ffc3c1878f1012438c22b8099075e12547f9852907de15742e2801d099e51c22aec05d07d2002c2ae84f102d2363a486c47f0942368c69390e30c22) (ReplayFast.packedGroup 6 0x43623f5c081199610146cf8709007e1e0436790e887cb11dc00883e50fd600dc11c90108fd7020466582c7000e002c3f58da5082e0fa43e7d19d21d11eee00380811996002c3dd8d950d7e0b1c9418d930fe61f3c6d087eb0dce36923f9c081199634c40c747cf8102332c202803d08ee478403d8da30d8a125c3bb8da926063d223ddc8071b5a001c040800b0f1244ec0788d97025a427c83e86c50102332ca7c808119964a4403d47898582001c0408ccb001603bc23b87890d6a36843f5849b092a36946d48da3082e35f489e81bf038a07bc6c88d9d1b2e0d3493381e91b251ad620286b48f13020466581f1031d1d8e0408ccb0492093c6ca92831b251cb602890f48e5336646c98637858a18da392c2f304e23efa390c2b308f60ff42dd90730f26428c85c918c8e3f10942e6924907d9075e21581d68e1b44046d4470988f60fcc8b5436d9b4236541b68d930e1236b4703907e86db0acc03183e908ee037472c8dad0932127c6d18da901220eb483790e329ba431c3c190a70b7641a436290a31b560f5c2778da706da46fc665470985b2346450e8cca880336b424f8da900c60fa423b81f503fa364c6cb82b11a92100237dcd9922ee127424a8dad1b4608f40fa81fd1b26365c12690928dcf4a0c6c9803d0dce12546d186f91b56105c1278d151b3d1be67fb81fe8dcf043c00592e08d7f002c8a746b1856608ce36490b9046513de250824522ee35fa1efcd8f0382352a1cbc4891b4e0adc8bb8403072e365c04783dd1b2a399475d43dd9b4e100c18e8d9d0642363c92e84f30382215a1cbc2b722ee0e5c9428e651b290e5e2018ebb0e510dbe6e786b484a7201c6cc8dab0926002c04081111996094c1228d9506170b542e592e084a715dc6d391770926094c1b78d970d8a0c2c6ca82d522b10dbe0408ccb0022002c27f836f00fe05a492e436f881e367a185d07d2281094e0408ccb0222124c005809705a2545c8b0806b0362363c6d085771b4e4974279807f229a53146d18d6b0b6a42a2118cd9d071a0dba0c7c18f1b1e001c8bb8d9907d23694005806d025a1fac6d084050aea36a427a882b1faa25aa0c7c3e9031e3692096cccb025a07c60089270825b0fa46d28d8f025a063e2bb925c825b45dc6cc82c71b2a09241658dad0b720b146cb909f20fa1b1438f9017018642dc0018a168227415c6c840d3880a492a039c113217d01be008802b003600b404c80071b4636ac2408da10b92107497b4011806201cc6d080d31b22004423b848709020e5c6d44011804600a4005812d1b5200441298dad093e03c492d80731b4241bc1298dad025a36a40f88081199601bc6c7830b00be0f7c0088231031e45e40e086a71b3907c61298dad03e236540968da9004600a40408d59199609146cc4253802204b46d483dd1b320f7c0378d8f03e23654118830b00e636842de825287bb01cc6d081f11b2a04b46d48011004600a404091551996381c6d2401187be07c46ca80731b4201bc6c7830b09ee0f746d685bd0022367416482cf1b32365c732909f0e461e045928d9e89ef0f7c0f88d9500e636840378d8f022a030c8bb8d9905960b140b28dad1b2e1bec2de816287bb0f7c0378d8f0616045416b82d11b3a365c0e0904a872f368c29f8454846b419c6a241f180de363c0968da900e636841cb8235058e36648bb806f1b1e0b4c6ce81c1059a365c047830b03e108d61ef823500e636840378d8f022a020466583ff0e1a16d41ee877d202e4a046a343df825a36a40398da100de363c1cbc4f30ae6369a11ac12d1b52008c01491551b4908c60118029001603cc1f480f109223692096c2311b2a04b4169806f1b1e070c0398da109ea034c6c8830b022a08d485a808f1b2e0d348644235805e1cb42da823c825b36740398da1022a01bc6c791750dfa1e0437b82311b2a070c27a805f061604b485a93751b6504b60698d91025a2ffc8bb8d99058e414c2da872c846308c46cc80731b4208d46d685bd072e01bc6c781c309ea0c2c08a872d263a42d21cbc0731b4201bc6c78115058a365c37c917484a700446ce8d9b072e436211ac2311b3201bc6c781c300e6368427a830b022a0b2c35890b5031f034c6c88031005e023c0488d97031e368a118c23120fd04be2de8e65025d08c68bb806f1b1e070c0398da109ea034c6c8830b006200bc122812f0b7a36b4118808f0122365c6d182d1031f1264137818f08a908c60378d8f0616070c039911d1b4107c608a90b4825f47bca6d83de81a7034c0978dad004600a400582cb0d6244e40978dad00de363c0dd808d00e6368402f830b08ee126424f84930dce368c6d48da50f020eb427a906f07ad034e6cc80d322ee1afc0398da1004600a4005870881a745dc0978dad046236540378d8f037601cc6d0830b022a00c407782d705a236746cb833901a61e2435f412f825e36648bb8720825f04bc0398da1046236542de806f1b1e0b146cb81ef28b24bbc27987211b52369c1f485711b4904be0398da1091208c46ca85bd00de05e46c781bb011a017c1858115004600a40058bfd18020c2409784bb0e5a431c3739089216a1314834878109ea13dc73282351b52366400a81e903e2455c1ec87251b4a01d41fe82528e5b01cc6d0806f1b1e04540118029001603cc1f480f11b4a12442468da91002))) (q (q (ReplayFast.packedGroup 6 0x42c6d14295846a01fc0698da50102332c6d58251082e28c211ac081199601fc6cd917700060abc16a8dad059a365c1698d9d07e2034c6d2847f011e01741908d8f03821e0c88140d380060b546d6807f0102332c069823504a236ac6cd841d084e36846d38d9f1ff20e5a11ac2af05aa36b41668d9705a636740408ccb22ee0fc4047805d1b3e00fc03d86c51b360c846c781c10f06122c118c5751b5108969f38a2a840300f4125807b0d9a07ce39f9456831f1b2407140d380fe034c6d58081199609446cf84111461038e8ec8d9e81a7034c8a38da081a7020466580d300060b546d6807f1b3615dc1cb40d380060b546d682cd1b2e023c1698d9d055e01fc6cf83a90b6a12248bb808119960174008800b1b3e0fe41ec90a302d2429c0e08d8e800701a403f91770102332c02e800b000636948478da30122038c6d080d309020eb4128824b04a6364c6cd8dad24fa0c7419082b70b6a36746c781c1214e428c6e783d881c7000c6d280690016123c078802d000e36ac2e6841d2365034e0018da500d2002c0698da90922531c0788d97000e094c11840d3800636940408ccb01a6100c0f940d3890202440018da500d201fc8bb80811996034c1298dad056e35243bd86e10b6a00f493e8d9281a701fc0408ccb0016001c07884931b5a16dc15b90e31019000e034807f05b20204665800b01a636ac0038251082e03c407186fb1b42350c6d6849f093236a46d18d491e9213d43c694c500061e04367812c81c702046658dab082e01fc12880e31b420f8c51840e38b6a11dc0408ccb082e01fc6a18dad0932368c8af912681a701fc0408ccb01a6368423d80e30b6a172c6d682b7031e08041258d931f4e18e2100c08119964a44096418f8102332c36287770fc5038e0698da100fe0b640408ccb001649f46c9803d049604b4366873f040208f420092e081a7173437c407f8102332c6cc807f1b56038c0c78da501a6365416385cd0dcd034e0c78da51b32038c035800b052a034c23f84791b5a368c165809901e1034e15382251b2e0ae404780811996063c6d283e91b32034c02e8234854f366c6cc919124f50a561128d9703de0ae40408ccb1b36063c6d283e91b32038c02e80ef08ee126c24a849d1b52368c6d68295063e070c6c74295811e431c8838724844b0204665822504821ca2112c18f1b4a0fa46cc80e300d6034c0058d9b052a44ec11284770936125424e8d931b52368c6d681e901224c04160906906161aea14acd9b031e36941f48d9901c601ac069807f1b560204665805d0016365c04782b9213e42e483482a7052a03c423b849b218e36a4185c31f25d6363a14acd970132218c14a8da2854f365c04783e90102332c02e82cb059236b46ce927b25910a562e482319b5a184443242258c6e36620c7cd99001601fc6d580e3091e08946ca818f00d644ec6cb81ef083a094c6d680d305e209c46a2871b21563efc6a94225858e1734970418f80fe36ac071848f04a636b4005806b2276365c7ac845701a6063c2328da31b3e121430883ab08860a9c3c340e3a286157c6d080811996367c1fc8da100fe038c6cf83a904a636b4112808119962ffc12082f1052a364a112c489295252e40f78d9324a2365a071c2251b42034c0058da50462368c1858d97012e44ec89a8d9507ca019c6c780811996111c40582bf01c5111e0e080e2861736840698081199636941188da3224e1dfc834830b1a8a3652185c55d04aa36840698081199636941188da3224e1de43c2822500fe36ac005830b226a207c6d68095057a18442238d91101605fc45e455d8462368c6d08da50aba157e8688d948abb034c0408ccb224e1de485581ef0572202c8a88dad24f63efc164910c846336846d2847b0102332c1f4822500ba002c04c91351b2a450c1f28d9705ee45441648dad1b3a49ec11843e58016212489d42a7a1723512118d3752172200a112c0ef2295063e5ff91a31b3504b61ff90e881c70e6c6ce40d381a636542da807f1b56450c8a88dad0b7a3684071923b025a36947ac91cb05e104b68a1911900fe36ac8a191511b5a034c6ca85bd1b4216d4071923b1b4602046658d971b3e042e30884a1090a00fc2058d272256164c30440e387e2034c6ca807f1b56450c8a88dad058210746d28d9f01c6002c035913b1b2e16d4a70890d1b49038e24d84951b52368c0488d9f0842369c1f880811996438c2ae40d38b6a01fc6d582c725064a140698da523520bcc1b082ab0c5a18249d984270d15034e2da807f1b564a146cb800b01a636b416392e1025a36840408ccb0216222c6d440d3858e4b84071806926b101fe0408ccb000e01fc2da876301a6365435f92830fe6364c01e812d1b4216dc2028dad00f6126424f86c51b4636a43bb94c51b3613d493f412d858e020466586e70449034e03f8007001616e42dd8dad1b420b2c153407f8102332c03f80691b2a09244308d9b00fe034c07390fa81a71784a58407f8102332c03f82492302365203fc8071b5a001c0408ccb0016034c6ca82c10f1244ec0788d97025a0b2484f8d9d20fa1b140c7807f03e2363c92e81c129be157a0c7c08129f2332a069c7bb100e36b4003800b226a11dc1f28da10fd636942468491199a368c6d4808119960eb4069877d0ebe024420282c71a921dec0c783270462) (ReplayFast.packedGroup 6 0x207c1b98125250a0cc2166c5890bfe16ba15cc62f05460ab41ae928f08e10a9e66a8330852b4e8c7b18350851b15544ef4277806200840a5426184c204e409e89c884c327e409b8ad684b7096c4f9813715a9096e09c813d138d094e04c849724d900160028df51bae09cc6f64235942a04dc5794231896211d2117c1f109d508065c08625178d07fe182924e83fb3a140fe8e1d02e233da0fec16f02da33920f8c661065507be530840b1aed063e79f832a82ff18bc25c412f8c5a16c2095c11b1fd1044e25e83c70aa6136a085c46d08e6038e08380b481a70d7c82840818c5e518a03fc65f065101be23e81c50f05004616b92728017013c8d54005800a3cd413b8ee4800b09e413a8ed480072d7c7c28b6a800300040878d9900060ad46ce82b32719000e001800b0002035c9ad4003800a365477d8002800b00140088d9303d246b40408ccb000a0004037925a8023001400080811996496c00886c500dd00460018081199607c46c78005000203cc02e8bff20fa00443c181bb045e45046c881e71b2e40cc14682910d490046006822e800b00040408ccb048a0042001cd9d000636546cf8001000a00460878d98800b00140468d910122368c0478d970002496c00080f30102332c205807f0eee034c36686cf0e7e1e540088dab04a21294173845704e23a4a008c1fd0002036c94281ff0021034e00080db0102332c03b91d9049636ac9428d9321aa004203fc0811996102c00080dd17fe1b143c791d91b564a146cd85c70632198ca18854108ae491a002c1f11b1e070400080f301b60204665805d0f06429c36290a3001600146cc8d9f00ee47641258dab1b26435493e80119b4216d4384400ba4b60002002c10f0001000e0f88d8f1b3a070400080f30102332c92d810f1b3209146cf803f00ee102c37086c5001a41f41174001800a368400080030936438c6d44003800a36840408ccb00fe000c6ca8245000207c46c781c11b3a002c03592531b2e0acc8bb80110d8a1b3483e873f213e0b9c7f785b504e2364c82d83ee802300446d28081199601fc0018d95048a01be03b8d9e800300446d2806f000a368403f80031b2a0acc0408ccb048a45dc6cf803f08161b8400080911b01033e1f8900a80ef00fc20590e8802301bc0028da100d601fc0018d9505660204665917700ba002c247801104a6001c07882d11b2e023c03b818f214d01de00880051b4201ac247800b04a6001c07882d724f5004606780051b42042c03b8da31b5a00146d0848f001601ac06780e301a6494c6cb8611000636540f7806f00fe0acc0408ccb048a004484f871b21561e1413083370972115c222852902fe044a071c0771b46024407180051b42033c085c5b52a15038e037807f000636541598081199609148bb84c481a736740e28230819f36b40028da100de01fc0018d950566020466583f1083a1ac46d587db0b7218e203bc0051b42538400180051b4201fc6d680771b3a01bc6ca82b30102332c12291770b6a033c1f880010bf236bc81240cf800a3b7a03bc0051b420ebc247806f0102332c03f80031b2a0914005863528ea36aa037c0051b4201ac03f80031b2a0acc0408ccb048a45dc005847703e2033c1ef925d1b3a494c6cb80d31b4a01bc0718dad090a367c6d1803f247601dc20e86c51b5641f42dc909e81a7034c6d4807f0006365415991770102332c12281f1019e0f7c6ce80051b4201ac23f84791b5a368c04c900481c7002c0028da100d601bc6d684851b4611dc03f80031b2a0acc8bb8081199609140f880cf07be36749298d970b6a427c805907d0d8a096a037c0d31b5201fc0018d95056645dc0408ccb048a07c406783df1b3a00146d0806b00de4012069c07f0006365415991770102332c12281f1019e0f7c6ce80051b4201ac005847d0916120c6d28dad1b460b5c84740cf819e36a423e85771b49033ea6f8dad000a368403f8d9f019e369420d8d7324d5033e0408ccb019e00146d0807f0006365423c840b1b4613dca7040058022002c00280cf01a500160028da50102332c03f917700063654159824501c60dba069c16901a5038e2de85bb04a636b2069c0051b4a01fc0018d9505660204665824522ee034c2da80e31b5a094c35a84871b5200147d740e38102332c03f80031b2a363c0028da5056609148bb8ebb091204bc20184f51b4e15c46d440d380fe000c6ca82b30102332c122917701a636b42de8489123a1312069c0051b4a01fc0018d9505660204665824504a616ec4068da31ad6365c84f907d0d8a038a002c3d300fe000c6ca82b30102332c12291770016381c1b683ff08f636b40698d97012e0b4407880671b1e042c407805d214e1b8485c8004821707040958d9c81a7000c6ca8081199601fc1228e071b5a0f4c1b6801101a6367416b810b0256363c8d380951b2206fc386412b838644fa085c0031b2a07bc047847b0102332c03f82b3048a45dc02e908281a7000c6ca81ef011e11ec0408ccb00fe0acc122917700ba4244841400380fe45dc0408ccb00060abc16a82cd1b5a365c0698da508fe042c6d083ff0402364c7d3812b0102332c03f917700060abc16a8dad059a365c0698da5021636846a18dab046a11fc0478d9b21420f72085c23501a6369400182cd1b2e0b546d6808119960a542e68d9f2476)) (q (ReplayFast.packedGroup 6 0x18844f648df968250fc5a244a988fe12a2436c1cd0af11f7e35680110af11d068c584308c2b1a8c30e838327921854355428780aa089a121c5130a0e263a119c50b258d08b64b78ac116d62bfc0b592c6840717fc5b140778932113a036ca1723c6470a030c0971d1d00a67268e49005201dc6d18077084a393c0368061048e090c3ef406180ee11f41f884a30f261dc485c878f1c8610947278061050e38f4159874104e20afc7118203011608cc000420380c211f415f8e23045a1e0c03791410386390471c8e1d206604941018f60857f023488b4287800e01ac23e806110da0a1c71181bf0f060afc1608e4118423942143c10900d6071c8a08e39050e44ec716849511be391a436c08f0116023471c80011c460a24119c04d25d101de23e83f119ca03f411984211c9e390c124925500ed08ce1198e3d19ca03f423e83f109461e4c3c786c910da367403b8e429b3b043c67280fd00d601841248e4f1b3a390c7288ae3058247b40fe87831c8e07240478495227638e2436c1b9038606fc70e921d1c4508ce67280fd07e20acc43682330f2521b623e84a587e21292014ce4908fa0fc47228da119ca00a471e82451c8600fc7f2402981fa11f41f884a300c21e4c3c8878f21461e146d284f51c3a43f401481251c4602340df8783055e0b044368e510932521c7234da587e2463c7214da19c8a392423e83f11b42428c3c984a31b4703e48ae80009b43390c38489610b76392c2168e4e9b3f13c44014d9d893a17246cf8e3d1b3a339421283ec9b3f172424e8f409b3b36741228e32903707441a5881a9b3b0b54128824b1c9e4c3c7164d9b9da2374c13a8ee09133226433e4d99a2020cc26cbc261126e04fc4ab46dd88fe1b72438c871000115962b2854696cf1aac6ac86ac9603023c0458de2958702cc317931a94672b0c5808b671466365610a93470bce4eda6b9d49b286e35cc0784d9386ca28526c8c5670d59363e1c4949a9b1b11942ef4d818996052a6bfc4e70cba4f0a6bec68709fe24e2559c6910d262aca6bbc667140d35ce0558d6b8d464b9a6a9c13d1271352e82690c49a93395484a908699d719946754d47975218845b84d438b1204ba6a0c23b066134c604982a29a57123c82a4d198c422b3a68ac0290295336e595862116152abe3aa938a930305f44aac13f19b525460be9411218907c60f882d31ad906060cd818084b7096c4c0813f12a924b6557892d12a12abe09b8139155d33f62a8819f0e261c3c81b903b209d2566a8281e48ecf0e443b287670e8a1fc490a4939a6324aca375c555027e4ee437548fd927223f409c813715b124e64c48939027e256211ac235134133de98f8af291170bf410a888a99b740e4375492d99b6273c09e892c99b704fc09b895a93ab2c5c4ea813f157133361b08334999709bc15142bb857e0aec77c4c01a13a0a8a5ffc3350d69223e447854286274a9c1894bfd94222ba45d2937317a52f3e32d8661278d0c8e32f85d906461aaa5afc67516ad0046088801085cf0c241734721848e1c825aac48726051ec62a687b08fff0ff43ff427f8c4609fa5a8c54f25692d3e23f9430964b18ac23a4acd8a3e2d52530c555241506060de81809493091493b4a1d89024d322fbc4590bed285e23d8cfc92e303d4a77496b8072543a4b4c16d2999258627794ca872f06bc1cb49498852209a1eec1a707b9243604594e8832f073c0cb4909a15e18321c2c385292922f63348acc873b0fcc1ce488b8c3e4cb243ec66b23ed21a6332920289c319a427048658c4650a2431c6271d19218631391de907b14344b8456f8ade4e22415d1d728f1203e0818908901b015c8234807a47e053a401c1bb29f5200613a94fc8fe70b448fe46e5838a1b920f7c1ef14c2100c9a841ef83de1fcc20784071ae91fce7cb84151ad107be0f78f988fd74d0c7ba47e98a4215e23f1c62b096211b23edd3e70d6718bc97945878afa161c35947bb8b26181a3c4c42119b51e1e11c82068ef7148427447638a4205a408e812909d113ee27d867c8ebf4f2c182838324c91cb62c493c28e5318bc908415982b6056483b47258cde4752008c49300211b0e2aa81390d8604ea386c3890d551126055844883df07bc7db46fb8bfa4cca37cc7c50f32167c34d92ae8dd704fc2aa819e887b167c21e86be850b02742ab8fdd05091b9e1af818d280d1b86333866916a1143637085070a191b86370850b0a222d3a370c9690a0625aa241c483129236c235fc2fd06251aee9c092408d6b0cac19682d320a51ac63349220874b0e9435646558cca432a324c375074a4f9231bc47b094918d602283cb29ce02822f2c66b0fd21a743e4874d0bc917e631382170f8a1d142f2d5270b3d05d602f805d02e9171e03f85d88abf50b45a983c316e115762be86770ca913de2b484c58c761aa21d2c3a51ab21aaa242cdb51d15120e04d89491ce609e473f446587620f9a223c0db2335111608180ba850f0a1c39640c58ef21b1c1eb80c500f10f3e127859900fa4cf41e7440182321baa1f4c05700aa06da1f2c7e50c9216721efc5ab0b164c6a1eec11f038e064a1cbc10306df014c05b436d842a17c495e400380060db42f785e9179d0db62f28bd2866f35347a9840b1e990c7e90b85ae86170c2c7978ef704823632185c83d1a82093c76642e7953e) (q (ReplayFast.packedGroup 6 0x196c1ab838727d250dc29388418032511233dc33b0cf60b8e2b3922705c63ae233dcb571a1a12f433d8b610abe20f40d892868cf715342a98b488acb159ca6c94550a8d0cee5a9833b0cf64adc2b2467b8cf60cec2b386ad06d2210c3368aff166625bc5ab884113c220445408ac1071e28c2420c555108121268e0854690872bfc5a98b4b0aa62d5c4b78841a5522b0233dc67b16d520e6317901a8cf70cec2b392db0676159c5a9833b0cf62d82414c61f16d119ee33d80190eaa2ccc46c81b105ba1ab41b482d7140a000c27b920f16d2278430f93bc8f3b18cca9f45658032159c35681e306fa52349fc856503c24702167c26f2a1a0b3c35546e186ca02cca5681b708724f3a146c54d05190cee5a986e10676178457f8b5d158235f409e896e86771b8419d8aff0f3a2d742a68b6115022b043138217036217923cecb5d0cda2044560898113c11b865a98b6b15fe2d74560896f0a22354a33dc50316ad14c631780b305550cee5a58b5d16c20cec5b48b5304cf10fc2a783c7097e099c2f0868709fe24143ce87970fb240ec309941b0a61099e1e3843f04ce506c6e9433b96962d4c68686e103622bfc5b08b5d16d22dac2bf843f097e0f1c2a99287140e0dac818867b06752056290830c8b0f159c9b5430d8032159c95b87df05b90b8e266807705bb159c35442278ae61aa20d8c68f16d105960e381a703c9039e00c80932672054a072c1af01af052c0a7812309cd01b61a6819480d313d40364067821e4462032cf3d02d1009e1d483ca804b1904325928a8033219c00c830c804708fc5f1401980ca019c00c813105ba0784013401981ce035c179802703c2009400c8221004621040a5884304220592033c027036201a403380e52036196c1cc833081cb009c0d883a3004e089c0f080690c5e009c07280d70046006405b82a3105246ea0d8d313004d019641c81b105c6009c2c38019004606640a5881500ca0e8c0b24815826e227a032c019004e008c0cc814b01ae01a40328815016e18bc80d8bdd0482306240ac02700460664072806900ce20540c8830506e60cc240ac02701ce009454f826f07460a8a3c6c66f26690b8e17185878362089e012801923b6009c99a822685c7161c034802700ce0e6c19741b181ce035c1798199004600640128221029606c40b282dd873e20520d8c89f0422221a0b2c06900ca389c66e82451c5501ae7188ce3048238aa014cd1f1d8a3c0c1258d36804f00a446b90db1bda009c433806500d6348c48788491aad01ae0358867048a21246f2406b804e219c07380691d9243644878f06804f20e443380e71bda43640138de5048a092c991402781ce219c6f690d900d2019c032802719ea016e678823f19dd009e073886701ca37b46fa90d901ae07940d781a7033220e4462806b00d2019402d80271a5a34d46828ccf26460b8c16e808d0376458c368878308f634f42ba8ec6804f039c43380e51bda37d486c80d703ca069c0cc806b00ca345c11f8d511a1213cc08d81bb00ca01ac6a88867036205943c686f51a3e1c140c18529004d345e073886701ca37b46fa90d901ae07940d388c500d6019468e8d171a0613cc17182dd011a06ec08d90b5090e11ec69285751a4137d641c886701ce019c03293251c0e43646fa823f2655381e0b8816f048238626fac06700ca4c9a6f6c025061a006411388d70052180c19a4de59072219c0348de502de3b8c1208f069bcb01a40338e751bc7090473c48d7805206c446b806500d60cd429284349baf0d7c9b64d3d80d601a40328d3d090e34d26c3c62d28d9243e0348065049608fc69d48fb8d22528a476c365016618bc15648a586ca18b48dc48938c4a15f48074029805220e20a8c6250ca900a61868d87118a01ac03380650046006447684d302a207f42bb857300522294487813d1c3a391427a8e4c8053019c03280190046134c0a881fd0ae613fc0348893027a48ac71985530051224e0338069112523b6462806900ce23ec6eb8de311d9375e47d830d118a147c033806503fa04c403480671bae224e4498de3865e3f4c1b490cc9baf01a40118dd706220bec7b04dd780d2019c3a287651bad23ee1868d8711f6147c03480671ada139a6ebd205065d361e0d888d71af714947fd458780d2019498b45858b0a161a67fc24b1a75073e8e68125039e20a2324c35b06ea4fc432446538ca6361ca5b8fba8fff0b3c5e7465399fe1ffc6bd45618c561582270c4e10622193432991fa89c71a6c2714dd3a5ba48e43094dcf812a456a6e4cc930437086ca218b610bea294210dcb6b0436296221dc3f7087536d67d48fc107e63f1a5aac463008a0fcc1d48709273a0f3242bc1c309ea45945aa42f589e6215c00782f49b6714fc6d64daf811602446e4453b8a76125c9234dad83fe0a5482b463988fe0adc31c4dab86ba0d422fbc6110bed36a627a878c9b4f0b7c5554da588f2116c25190d70145368e047808b01223792672cce513f136867e784ea8ba70ea42e8c0630912429201ac4cf099a00d2242cdb5090a36846db420380a2400406d927d03ea080c2e585d129c9080e101871f0ba5080e028900101b649f40fa82029b43118c74b42038406089a2e9c0512002036c93e81f50ba653926cec62f046133964f3855716e127be4f189ef13ca279c45e4c219426) (ReplayFast.packedGroup 6 0x428c9ba42a7860a0dcc54f881f24c60a9a0b3c329065608ec0b391529bf719c426386629bef05f41b54df58ce20b8c68f4203840610ca1bfc37f070203c26e9c329065a0dfc8d34da981624c6a594c3051651363626484e69af30c1472f8b29831e3e4a46fc2a5050e0aa2406d54511f627ca361c80d09d517c62aa92088b2b3cfc6bc44df891e1192099c679026617ca21ec33b108104ce0038d2d0d8619e410d88df248617c4526893f1fa61fbc3a287ed0a161d5426f8a450a3e10f45158595135e36a40998551149d1656182851f149a24fc7e987f90ed21fb43d1850b0eaa001c2ca823b165116562f08d8c887b1994961843d0b2936361c883691ba60cc487f84e889bf12f409e86751c3e1fbc3cc84df0b324cea2cad0c30b2a52d22cbd2db093e3622099c1370266165c99d4739856a1ce2361c6790d8617ca142c62905091b0e00386c31a5b13dc6c78bd1a5b62eee2b581e301e125462a889508d872eec4cd850b0cea36345088665000e2d047e986c30ff22e943b4867107220da427b86ad0ab215ac2b38bc7178a2f442a884c11fd64eb45c3861d277e34b43524ded860a0e0c9b583310ad63cfc0b48359005e4c2a4c1c50b0a06260a6f2c5552309374e25d865d0cc2176c19883d302ae13f26e7c5550a9a28226d4c51f1b43201c91845c785920b2c2e34d8d8cf217cc0038d7d9b1e2ca627b855e94673cfc198463b8c7a18ec07849dda6f64c1a26ec68f16510c4e25e813f06261372191c3230cc51eb651989dd13bd14ae3b4852a8d5f0814136467ba4c60cc21a7c37506b64b6c6c4834f103d10f625d94d2874b1eb429b428d84b250aa001c6af0cf6000c46c8b6113c225bc560828d026e0ccc1bc93330c920e942f08aff06c22a0410b843d0afe2da233dc6af000619ec4f0855116ba35662b392da969704c49ee467b96c20a340018b6b13c22d2c560428d8d5e19ec1b0828c969725bc0998b498a162d5a598d4230d55246e3e187d328550a36146890f8c3a4142357c6af121e1a1c598828d0c120c141c1936b0d5615ac2e587630661243e146800316621abc5a4891b16c2243c5b5896f15822d5c5ae81370a1615448b34b498ade159c4ac4b318d5e000c1468b3111b22bfc4b789e115822d74298813702fa156467e4b478ab214c2598c4c724624714a6c4a338aa2155c5a446af96660a3429086ae921f187433d879d86ba4142357c91b16c2243c27f828d0ce206c45b58b570eaa25bc7e987ef0ff21f543b4839106d228cc9d6855116ba159c90986af0f3a2da2519c61d242219ea4eec54f13b9246e00189e0921f0a3429084ff04362d8457f8b6b0d061fbc3a28ac1268e28c246dcf7b1bfe3e347c48e8700d23dc2468c0dd01da0792454c3790749223644688a908b611646fb48a99ed6118c6fd488d9bfa3dfc22f8f6c8f6715ac31f86ae8c9f15ac35640d39da606da001c1e100060a3432780d30ce2205429088d916c22d5c5ae85310fb615645a58b690afe2d443d987d90c29193e00193e700060a345b5896f06be19c40d886a50c9e1d543598b570c3a2d745a5850b0a9e4eb2439c30507064f2c79f891a8fbf142c5a3464f898e489a001c003051a14843ef856911b2193c6c7855e8fbf148446c85318fbe1aa2295d3a111d908b67ef8aee83fb0d942984003851a07f4098852b045a000c2b581470d5621cc16a944a90e7000c0fe81310a5615a42af452b800e22a446d88d1111a0bf433a938a845b000c2b482078712157a0fec003051a2d840fe82070cf608b4003852a845b07f4355828d000615a419a85730abe13a416a9460840f15ac2b48365045a4fbc35582d505a2081a0fec0030ad615a419a838903be15cc7dc855f22a607f4411485f8cba19846c642078ce20d94275865d0cc21324a3f81b70ae60a840568207121d14ae46d888d1e0221ca116c36527de157a001c6ad045a0d94306821b066a088c774800310be21ca001c6a907121f7c27f855f06d213dc0018d58845b0a340e5860d043614ac46c86a9066a051c0b48e872162359c3ef84ff045914ae10d828d0c1a0cd47c686710d4a18741b48b6103624fbc1c486a90abe1f7c27b849909fe28cc9098f83204214ac5028b309ae7070c08b8da89ab32ccc5028b6a9aa7354c54f92db05ce15ac0c94d538ace4f9269ec6750ca9006600c8da080c300640304d378032373a01ac0190069192600c86488fbf00643ef480d803220325b3c01916cd34b600c8d728023006400843a580320e9218fc019063d094e00c82529a4b00648474073803201ca690c01926b1347e00c94709a2f006490b4d09803240d2682c019291933de00c951699c70064a52472780321c9a667c0191ab1281e00c9104921f0064a324905803250da46bc01928d103a600c80e8918b006496b489f803244ea443c01924dd219e00c9252908700647a34829803244922afc019241d0d5e00c915481e30064078433b80323f52171c0191f9d0a365a982e3051a19b419d8b6113c21554560813f06ae1ca45408b57042e25bc1c3d10f1c110d5e171833b16c2157c5ab89e1158204fc9b5896f029e14142b98e5a85c70cec1468b610cda1f6c5a58b6904ce0b8c5ae428d86762d841ab8b5710520e1c2c3828c8cf7189c540438796d619d428181b126ce33dc900435780320cec1af867b0fb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51e0a481471a2d38b625393c30292051c4618d169b2f188453a42619b2e09844c34827904e38ae1fc8d669c3b111c4144e1984121672700c4b1257e47a41da8e829b5f0b8c132930c9a1f4adc68745c7858e171a6d6c66b296912a607f84a8900303d4400406d83a201b26d4c58b27291ffe0468dae86930d243ff4d758cd652ca0acc05f02b1063e199818e87cb199c1f243cf807a0f3a36ec2b70db90e160758384873b03e41ce43df8c560f7a2aec6670ab910060b884009ae3105ca9c42c185823aea587c2451ae12b2634992d28b3b07f4a2494ac8b030eec2c0859c92bb1544564495b9ee23dec1f98f888b5b18ac2d6451192b6140c288895c92b7256c2858b0e931b144c283898c9ad3402c2364d5d804236a2012c133204200945d04b9386d2281240dc661103653624f8c9f10aa22e4a5bfc133204128365bf8a0d0a9e27aa5bfc5510aae2dfa68cc89f06a1263e4c3813b131d17762c4941708a2390c24c85dc934b15344d24d0f8ace192e27b86a90c7a157a17cc923245e245a14bc29705f117d632585570be9339631e85d896fb279c5be855716db15445b64bd197a2270c2a989c097a315542ab8ac493ef2f444fb855313d52f462aa855716dd2df634b89e71c3227ba5bbc55714212d965708b498a16255a26dc4db16e2155c4fc43438b060d0a5a1c65d1c56345a4edd363086927664ed85550aa62762372c48b0dc928e651c85571359298e5a4896e941318bc82849e993d227b42a78a0e93d3155c2a88b809037159c40d86ac85df0bbc7d18d69081235d2361cd5d1ac210147ba464b9412153c4f445f58aa22df22f4c2111461169e5b48623150114b62aa8e1c89b715542a989ec84d3192c26d413384d204cc33c80070bc214b42d3862d114e16cc2d5947b043e197468b85f506f217a22fac65d09d604745ea45a7826609a429686790bea298c2d3837907120e2c93e91eb20b60cd40b48d6d0d85169e2fa866f23d6416c5a185a71c9a19843614b438bea47ac7164a638cf204cc134852d0bea47ac5318e0106f2198419a8f61217a0e7a531c8a70bea001c68c8057073d17d62f090291c9216bc1bc865d0bd30cd403f84ea8a5b04cc296862d1c6217a2296c13314c609a42f48e310d4617842c49395278216d4104866f0cf247ac82d93f51c024f6433084c7047242f466a8453044213b49e4805509fe17d427b8ed308ca2d0c19a8ddf1e6e3a9c79d8f3910fa14b46874b438266298c2f485e10b12416c9ec84f70476001c5e84a6382664f142f4488fa0121aa2434c65d0ace223c16e478b8aa6153c548472586ca1c9235ac6750ce62b7a2f5c8b523161aa2191c67316ed09a62f581330d6a298c2f4866f06460824134836927e60de45a1878b16ca38e4392836519c91e2e434830c8bd7298c9f982690716001c1c485e906760e0c35a8209026617ac71c878b10fa13fc1868841136236b271cc62d0cde1a9414f8d9c8bd7298c9f983230d6a0824099866f16ca17ac18684ff10f9298e191826906f21ad4099866f0cf217842c494e314c536b633287e525a640dc4eac9d50629298e003905b0442235c0fa83351e110c8e134837906d21ad410485e10042014419185e927e62d0c8b4886989fe3f32191c1330bc209a41bc801d07060e241b4866f000e16242d593950c3a13dc19184ff14c62af42af825f1b5a21a2191c007004200742f0830d0a621a9c268832294c709a41c48007070604cc2f08589272a13dc00e8a630abe097c6d6c56519c9298e35a8209026617842c48e410b5509a635a81330cde19e42f0826914c61ab42b386ab16ca18b4799947b28d60ca480d833496cb47ac82d822109a207ea552cd9925b5298e2f485e1004201448b486ad231615c421945eb954a17ac5b242698d6a04cc00385e10b1238e435586330d5a159c3278d8f0266162435a82090cf2178400f801d043e014413485ab272a36b430e86a307d24f2c6728e4f289632cc53184ff086a20f2727c0071a5933964f38ce49c7316ac68cc62d0d5a47ac82d822111ae08e46cc4bff9a322bba569c67515a5298e332887d15de2adc9d686430cea4a54558825914c51ad672783790cf204cc71c85e90bc24fcca8c83350716001c1c4833b0cde16bc2d98e510cba197c2c6807f0d4618b427f8bff1eba0bc479f81692a120074522893f280e04f435a922a9ca3001c2f085af085e162c8c585309c9f38e42f485e11c9204ca726cb3117aa03ac0324e498b5e197c2c58b310d5a2f5406d80eb02d20074800857322d121a688d886897ab2cc45ea86aa95f71a4c3478afa97ab0b541984b43945e17ac5a1478b971217ac3c54b8997aa18845c44e47828e052418f4e018b12178481485ab1d021b0a5d8cb770a9e38045d849a58aa62e022fac9a50bea2da457f82591501269684c8a1e8d6b535c2a989a480ff197c32e866f0d6a04740b480eb03aa01fa722c2c71f852d967e58a1e954b2f543118aa48bd317a451885eb16c917a62fa85e914a9390e10185ae9c83187443e4e39a78a04ca361c66f000e1b0a718c5890bc216aa5cac01d172a38b62f094850cde001c2d5865d0d8538ae0a384ea80ff163411e807e9c4753842374b958bc216ca327c38b0c9d260e4c1951b1729387609f86b09baf48146eb44dd8d2613720aac4c702a938662a789f29c0f) (ReplayFast.packedGroup 6 0x9601290210d221a3c57291cf17410b9e332867f101a19520a3c5a913763472097c65d028e13aa05dc1e1025e0b9c1bb80bb073e4afc166865d0cc2132c0a5801f047a0e6479142e7825e0b9c05dcb99025e19bc05d839f257e0b3432e866109961c740a5801f1eba0e64784471d825e02ec173d2bf0cc20e7c16690ff17a902ee09780bb1b12165c16582cd0c7d02ee05d81cf8ae64b6a05dc12f0cde4cd41668379029e15946c48d531662395c4fb80db05aa02ec6f4892b1c7638fc7178e531c4a38d411f871c825f090c1738589025e073a357cd4717fe3b449048936839f073c9448d0885cf073c1bc8d890596508a0e7c1e105ce162409782e70b1219bc96d8d8906f2073c32780652052172c19886610ae6139a222c9e92041073e17381330cf2053c0e78e5706f6165c6c483790c9e159429389f7088a06040f18fb90b963554078431f860e1e1a135ccd504d63f9c35780ef10bd073e1828373103e2a7c66a81cf06610b9e33c831f05ce0de4598891581c216be30585af0cba391c275431f8cf20c7c09986790c160de46c48b3101b60b5416880bb010e00144098a1e865f516c880832e863f18b498242e783c219e44b3814f05ce18b4099866f0c1616bc32e86af0a4e39ac2228de912550b9e351862d122a11140f1860b010e0164173831e92cf3a042d947df92ce144c3ef4ed1827e4aac914867c9d9b04fc6754ec995b605f44e24a1395ae4acc573499f94262caca48899e96b719e439547ad95aa141c3d649df93be141c4fe4a638fe21fbc33288fb2a8a2d6c2838bb28487090c531426984d21f0233dc67b260d3b1e942940a8b5f182c2d7482b838620aa584cb0914dd173e95085cf01a70bbc21980028173278c0698055017128fe51f8a5889f719d427d4d55812633fc6aa4da781d211d26b0cd6114ad35566f494ce9aa345740eb846e99af025c04980d501c2335a69ac1f10479349e2b894a112090aa68ae902705512d1623184591ba126ee2d48d35047e354246dd2cf11b526d64db89bb078226d251fcda71689246e48d936093c70fa4a03429780aa0a5a167c9e314a1081610282ce86f70deca4d43bd877a0af2498c51f1261224e1e3889293c7189451d49a7a45a278a3d9c9a70aa2155451f437d81d603b41be87b28ca73554693865288e324142384ec597b2187c5e9495ba5ca11ca413cf7b1ee2209c4ad408581aa021275ec32b1d7344043564e618a423fea596c6930d1e2cb272bcfe704561aaa714c527061927de0ca81d103a61ab24f3d31b00a6038c05a846d01ba488a406c9f713ce1fbc3f8880c825b00f40964e1590e238a25dbc6750ce62eda548c6651c2917062be85c0906720cc2aa854d141d26e64dc85550aa22a4270ac7f113621f926dacd910c9e159c16e838923e6212258dc703030926f6732846c92bf1a44349895f0a162c6a4dcc9b90a9a26f26c5c62911f5252e5cc894a9a5334a45554d2b90da07921f6cd2b07d9358e2a6855513f910ee31389be8173034c05c80d920ad0ee633083b88827358c5e943fd87fa104c6c58fa507f63e721fecdb508763e841fe8f989b17101c1fa8fba9ac718945c84b238d221a4c5914d298c4e2f4a466c099012622344664b43a8e63e6c9c38b4283033d9c75e8f4b1f2a39ac0c08e149a4f102c1ff8f5a99bf349c6948e5699bb337411f8cde9ac3187c5284d3b84820b02699cd3b1a5d2db678a816f1cf516ee7308b6c8b7334d41fa8d328b6f16dc2dc85bb1ef916de78785b71e35356e6c58d5b1e5934ee78783ff1e2533fe67f932f1a4609147714cff9e0e33fc7644cd199a234ea6a6cf4f1e9a0fe46a64d5b848a3d9a668cf1f07f23c92329cd4f07e63542177c2ef0ca52d0e7cd8cd0953713fc207840323a6092c775494f929e142454d44179686358420b84091ab535866b3840b1ee11b0e3618eb88fd71fac6b193531ac13aee31590509d73359c7c483ff1ef50ee632f83b89d4b462493586a896db2db47b74dcf8c5e1d826b1d33726892e7e9988f868d63155434986b096db358c1fc8f7696873e246b084111ed920ce5d1855113f120b64d29440904720cc416850710452c164618b4295ab2dcc2a889e493c7129c461862b1be64c6c02a80192a8202d406e810708aa40ba406c80d16da278a4e6c9b90aae2a0a4e0c86d22f9262e2898507131525764e0855712b9271e4e385570a9e26f24e3c9b70aa22a124e1c9c30aae153c4e849c3960a15444e645658c9e161c2b382dd109212642278565006206424d5c9ab138e15344e149ab8aaa154456a49a7935615344d349f59b9e2e7c2a889f49d2f11642318e0e9d2712c49a743e58cfe1fbc3f887c507c93a3e04b809325313a362539541043e00622bdc57b0b611b8609886e09d17025c04982aa9d0b008422a4b7d8afe38649b0480d8c422032395c69b16f90af6917861323ea0af43954e818cf2182a73fc62314cd27064e0854f138d39e64e4855115cd39ce40d86629ccb53842184e5f8d1e15fc9ed86b89cb31a3c332935c9c0318ac4bad35f2a3124c6276923f09ce38042589051099215e44368d39289d24be49785031261259e4ba850712cd25e630f862112f1393e09b8e4f0629394687287f89c9f092c0bb4e4d841204c42534e4985be2a62476c8ed00ce07f2720c60b1f1538c615592ff0559)) (q (ReplayFast.packedGroup 6 0x28d48428a1e946b084c10b8a2294673d8482e927d065603ac0b449438cc2139a49ec627143d21c6000887104f238da49dc93d127608544a14a27805e0c1c75e459180ca16440b4418f860a0dcc0c78a9e943709dc6f94a0d8cba198478440e380aa038a501d30d09cd24f610b893c93e70e0c6bc4207840e36424f7c62f05320cfa086d2450dc6043423a49eb8c9e349a4efc0b11b39274e04b8d309397139c6c084ec8897131c2b6844a938f094c9fb44c58ada13124aed2f1263524ae01991c8917b088c16747ad9392155456b471d89623a0c95f839f076a417c23745afaa861eca264c3611fb64afa19fc26b067e2e1c1f2c33f04d62ddc1f28133099234f42d743e5867e09ac34983e5178916be09984c9067e09ac5dc868f11990f96099833f04d6161c4e583e48b3719e44c18bfc87cb1eb455a433f87ca19c419f813304d616bc1828d0d0b3641ac32789cb0706503c3558643138e0d7433d9307070a508c7e891b68b3704cc577868f0b3516be1f2833f026609ac686871d139626c42d786428e3b04cc55686930b37272c563895d1a790f9633c892b067e04cc33c83e50b3627ac2b2868f0c3e27ba2cdc59b1d96163c09f8a348b37187c5b78de516f10f965628aef0d1e187c45e8ac686d704fc18a859b26d10cfe19f836b07060f94312813313961d543558a0d13a619fc319857f08ba47e21f2c33f0c4a04cc13583e50786000c38e858f02620e7a38ec62502662bbc347865506ef19d4570433f86d60cfc2ab854f0aa6161c4f9433f867e04cc312906b1d960dac1f283c7087a286c18283831b56098c983875b0266193c2c3833b03261aac38e8ba10cf600c479084ff06ee172c217433f97a21894099833f07c9274e50686458eaa49821b5c36b13a619142d7c9cd026615943aa8a0d0cfe15fc2d7464593a60dac31281330cca3b2c2c78131245a26c432a86450cea292c51389a91bee291a119c1370465274e4e985570a9e154c2b289f293a704cc31283e5078e13ac466436b82662bbc55b89d306d615944ae436b8c4a04cc33286552042191433a84ff247e2ac456d8ec906d5274e3128bd11aee19541e38ad2939719c44e549cd8ce2270c4e5c4c710d239ca4dbc6250c87163c5a5902087cb19941f286430c824a6a496c9cd0aa615544db458f99d61904326938a870f04f41c3443d8b2610f218fc58f063d17762ff85dc82cf0c240b349158cce272a1d2c5510749039e02980e68dcb0b0c372487786f22a921a7c34f153d0c4e2aa831281cb014c07243cf833224b212dc19904b50b9e20883ce859f04cc0f0826b13a60b3c96d8d8906f2193c6c88915103e277c4d887550cfe195443b82e693a7274c96d8d8906f209ac3278d91103e343476589df9566257446649d384d6245696d8d8906f2193c6c885f5103e343448a4951826e254248acb23119b1d5432a481f903e078c03048778fde1fb44e18a39104715fc6ba47f5a0d6287a3d6c9d316262c742818ed08f1715fc30f87f48b5f1fbc6ba87ec8b2b4d845c644c984d63432222c60d192510f61e18002867f0f1c56b426b804a350c05dc025059a090c012843d059a04cc34185890cde19e405d8335088a09ac9e082f10b621a8c19f8a911b1e13dc22884c913d2157c9f7802d216215dc1f387eb119913262c4831f1f023b9c7b784e709da271c22e84c9029221dc6fa433f804a10f409986830fde1d443a280bb0b1219e419a8445098e37ec91682fb02620c44a6c8d9102f20da419f8ab8888b0c141c18b291e4510f601282cd0a1a19e405d8335004a4f042c481330b621a8c2938c91204224ac6c784f72562157a196c78b15061534542432386be4f220f8c2111dad009601280bb0cf2193c19184450a3e0e7c95f90bb066a19840f8832d047a00ac21e44458cf2252c01287252782193c099866f0b2a111405d80250e4a19bc32781330b2a4f046c88369140a2bec59d90210aa62ce2222c9b108890c8e01286790f5a0c8c41185ae864700943d68679122a199409980bb004a1c943d689df0d060c8c5c98b3086471fc419149dfa54a131c16e8d910ace150c1c484990abd1eb601287250c9e04cc33786790b2a38a441e89b10f590d4e1828a3306a5267e07c8da492bf149c50147ada7821116416902086472ce453e8d8b167d01fe585854f164d0096222807f004a02ec099866f0cf2193c2b2859512be0c8c1cf92bf0246052c85d83350cc23d8400f8d348647267c3d686550cea0c8a4cfc9670cca1fc453188fb13bd25f69f1922c888b01fc099866f0c9e15942ca89b10889165618283830d562f542ca806480ff009403f8b890ce62ffc9e0861d0cde48444be8621133d25f66108cdb292225f2501c60b066a3e2a03fc4ff017619e430e85b10cba13a419a807e901b2cdc6cb8a7a84d3199413487ef0cfa1904a0242698f3209a2012c1330cf200944958d4706ee1a3c5d444eb8d261a3c58a402589d604cc33c892b1402203433c892b0d5e15940124a0186ba0e0c9e48263166124ae2b2872a901b140c40683770d261a3c58f480d8a06203449589e58e9a1fe44b3c7550cfd24ae4958621158e52644f2492b95de5264501480d9606188458f4787898236b2357c69b0d5d1c763328683101a0092275c1330aca4f0433c872b284e0dde32a86750ce62b7c5008ecd172d) (ReplayFast.packedGroup 6 0x2d3c13882751d821fcc78d40279dfe34bc02e8463008a022c85186c912d629248ec93170496013c71980570b0a009c78790ff00ba39ec5b68421029a1b744dd8f1a829b056c5ab40279c660ea423d83d9004e285c1e6867709a615f40a690ff0df2069c73d87cd1d4606ec36e85c08b0b38cc02e8031022a047408f8e7b16da3a8c0dd86dd1e361e2478783a908f60f640138a17079a19dc2c285c10df21f32027cc5902e205ac78a8e7b009e3c3c210812721fa00c4094901307d5013e1d483cd0b26361487e40159bb2118c0228aeb00360074028804f1d8238cc5868f190b3228c42db8eff2a12395402186d5002a52ea2dbc463008a2bfc2db876d1e1e1dc421183d109b23c523b6c46301f21efa2dbc463008a0f4c1d48b55079a16dc3b68ccf0eee3c5c50b84f521fa39ea586c0d5010e10b42128f150e2e3c3a57fc47f08fa3c6c6678f1695d70354800463588c618d2551d15d1bb128c606a8086910f33e40a74127824e43f213cc46328663da206acaff021234bc5998f1501b228c458680d501ba2bac06d88871dfe04246978aa304f22482518cb6d02e228c2219c43303612cce2b98aeb81b2036c06e81111e263c5c4148dd915d6036406d80dd105237640878eff04f2036406d80dd02223c4c4148dd9021234bc23e8aa301e650cc3f04b0d82222bac789412d9a5e4c5c0968ec0949329244b54aff8206376213cc27104f209d476091fd1df12bae2318f0c954704447898aa307e2037478683e7081600840418d2e95470444540cf131e1e0fcc7864a7b868a3a8a529c9211caa09c413a8ec10fe71fcc77c4a31a17638ca512cea31e7e39ea4f0cc270d4923b682d91eb09a1167e0db825523fd14ae17e8683244a14ac3fc45058b3e0824476430b86161414409496f91a235aa280c5012091254643380610d5519a633786a48a57082429544e18cd21382074c0e9269d020607480808b4319ac94944e3827a138c2d049398b960b5493e45a98b5233fa370c5250a6104ee25f854d1c3e1fbc3cc87af0dc204ea46cc60d1b91113629f844c90e321c470a479f803e469234ec08f232917a61118c510b1f28942c78aeb276229a22c7ca5315d62a8a1c7ce0104d50d8e1b1921a83630e3c5b58133071e2dac560858f15fe06c410490c30e9a1fe45af867e8363163c57f838f1582000c0d889e116d609ac34e85e906ca486a34ec9e5218517a654085e91581163e00181b113c20e3c5b588d90d3a09ac1af93cb27da06242c7469d836227841af80030cde4f2418286a50c5a4fa48fe4643a78609aa2c7c0af0c56345c2d841b1958206641c78b6b03620cfc104858f12de04dc12191d08b4f1a749cb865483630e3c5b581b10f3d163e1c7813316d506c61c78b6b026606643a58b610b1e0da432181b1071e2dac46c85a7134e55040988aad09ce13fc963868315fe1fbc18293070e224dea321c58f06d215446c88b5c83630e3c5b581b10c851e7e099838f0f3e2daa2c7c38f16d604cc2c7879f96a6155449c458f871e2dac099874b16c206644d381310e962d843cf862b0cde0e3c5b5858f0aa22d7491f875509fe4b0c5028aff25b22cca3cfc74b16c206641c78b6b11b2169c099879f134e55040988aad09ce13fc8e882091c0124e62868ed08f3f0e3c5b5869b16a604fc286922a8e97164c001438f871e2b02282cb0d1e810e3e1c78aff00064dac1c1830514621564327858716ae25bc5ae850516a63ca43b185fd06622ac4942802f0529141626085050a9a4e6c1c38797042240ec5408a7b0a650e3e1c78b5329da25421c7cac1000628c44b7813d218a1d2c3cf8b4109fe24e45ab8b5d259635646c889e116660da4392838f15012d064b7813d061a2d7449c850516ad25465ab896f11b21484560830d0a622d742ac84c1168225444f04b41800628c45998725150209fc5b4436b8f321d147da855506d509fe16f827e8b5b16b4135427f842209fc8a4946e956f2adc5a0493b9276266a5a5ca9d05be293a59ec4f70c9e363c07840858036021259bc45912060eac90f4b2985aa414c18c91b68f770fcc36a877121460ea438483cd0b6a1eea581c133048e2962116d3490459278e4b2943b19cd26ee2e4926a92cb11e422c88088c6f0fcc31b434b8696493a42ac6f30eee13d424388550db107ee9bf81fa929b0a844f1494592ca25344a245a9960616a4594823f137613cc6784b299a3a13cc67745a98b52092c1228e70964705c4994816f1c35253616f894c92cb0b7c4b24b1f876217aa581cb0309e639d46f18cf4893710c42bc849b28410a6614c82f084bf15cc12f8544963b29347248b3c96272a6c58183f51a9d2c36077912c85930b243554b0393763b7257dc5750a612b966858eb507fe3aca56fcdf919a60ffc6fe448b891612247bc4add973e3592569c379065e4b6a012c4a70049157617e90c50e9a1572568cf0f090e3c5a562c5fd0d112ade52882df15412ad62c68aad257d0996132831e95633d74a3586aa86a34a147ae83508b1b18b42c6821d0b612ab632e917b05c52a9633688108ca735a43294a91816a0154a8c4a8fa9c2542c236434395a22c345c58a8f171e0bf41a14a85847200d2541c67515b929f62638671274e4f4211ec23d26fe414a53dc17914c70d749e54a4b842a4d2a523c2df14cd28e6a268aee946b))) (q (q (ReplayFast.packedGroup 6 0x4c2698027009e3c3a0b3c00b1c66045c08c8a2480273da436a86ed01f2010431a80130285030e04c800b1c66010400a89710942115c7f9844d0a52030c751402788f6118c1f9802682b7022c0058e33002a035408b81c321160abc69b40c3801638cc0cd81190d8a1b1c38186d30186060a0a9c00b1c663a8c0cd8d2f01ea00547868f430802014c78940c3801638cc0cd80d5037e06f478b8f0b092e231442180c2829b02dc010844e825710047864123801638cc08c8015023b3c344b094152215013e0278f0d1e2603542b98f1708fa047469781218846021a08ec01508162b8c07e919c8237171c099883f12810256571912112c9013e7868f15001638cc26c8015130d002e08d804f1e1e3c3404a8f150016005462c811d00620484091811f1d4605340ad8d2f007e04ac7898153093e1b143798d9f0991054e247841d202904ae0ad8d2f023a013c7878f0d18b204ac23f8fad1e35053609181210062013c7878f0d012a3c5462c83f1080e10340a6411d9e1a025478a80d5023a0fc420782ba823b3c3404a800b01aa316408e8f17039a15d4789833921be34bc0b3812b1bb211fc9dd8f1b05420184a0f8a0301cd047608e8ea3012a3c5400a80d509e2367c37e90170f561b2c28b84d304ea002c00a897102a6376208ec0950016201c1ee404f9e1a025478a800b002a0fd402784d309ce048c87f8e7b09e653cc3d387770de62154a6288031e2e29ec788404f8016013c6ec81af023a39ea0d7c2c501aa025478a8f0d07ea0f4c2798b5709624304218404f858a025478a8f0d07ea06bc78984b121fe013a162c0d500160dbc6ec81af1e260f4c87f8e7b058a15d456842c58016025478a8f0d07ea0054279918f0efa405c3d488030a363a8c19f811f1a7d06be04a8f151e1a0fd400580d508f60ce407c812b094634bc3c987dd2146532473d404f809e39ea0b3c015012a3c5420a89710d9e1e5436386d301ea128c23f84791e363c4404c8a5315fe3bfa0a6cf131e32123c80a40959e1a02540b3800b0a3e053a095c00b002a0ce457191211011002e0d7800b1e19030e77c88011dfd002e00580f50589002e0cc80d501863c540958949001652747898f0f07e211ec13c412b833200546978f430129030e061811ba1fe39ea061c0c309e613c47878f17034e011404d81991d4606ec08d812b08ae02843688703030614a42ba902508dd04ae75180450332005409580a11a261b52095c45f0299030e0228199002a030c3be86d70b0a0284787845708be3c447f98529034e3a8c0dd812a818700540614585a992258478984c98aea3c5a061c1a7202e030a250c97101ea467a08ec11d02a5127e697801500fa25c441f8851215a37620d7c1af1bb10fae24f80f082bf1ddc37983d70026057a19cc0d508ae118c1b78dd8858b437c697416782ce06c215dd49d1a5d0a7623e88e884eb430469741dd9336178c4d0416781aa0fcc2058f0f001634ba0adc0d5218105369b18f10825b2b8c22c83ab26421b1a066d51d0a31030e4018ea280df54844b8404f89e62d5a00ac06f1a5e013c00a80958aee3c4a037c0151e2646f400a8f13008f15d478b8f151e1a28c4215841f1e323c3c4b087790ede437c8678e33008e3b02029c5771e290056037801501aa31640ad81271a5e053406a806f02b6079404a80c3019a0e3462c8015024e014c78782710ec20a8414e8eff262e444c096415b802a45740298f0f039239ec0e68f1709ea01bc2508d2f1a662db40b58e33029e147c5ab409580de005406a8c5903ba049c6978095029b417c9c88e33003a05ac0b48e7a812b316406a801500de07740938d2f01fa0e340298f0f08f6018c15087611d820a4c14e8094824f33ec6e78718812b3bfc98b90631df101be786801503523a8c0d78e3300de34bc0b88f150ae63c5c01d8053094234cc7878095024e3c4429789e2824f005462c81b30d4a01bc69780fd035e38cc0d48ea3023206640298f0f08f6018c2348ec3129a3be498b8fd923323c2a04ac0fd08f61f3a037d15d0029014e00a915d002a12840378e3300a6402c04a4053802a01bc719905f00a606bc1cb8127120213247ff4127802a01bc719839720be18bc13881af1a5e3c3401f80fd00ba035462c8e7b16da15cc2108f171e3211f40e18761038e072c7518f0b011a049c77f883f0e71049e856828910a20aec84b4095a0be43e41cb406f9a5e3c3420580fd02d639ec87e8f3f00623a8c037918b29c222d478b8f111e3614bc22c8ce7287643aa037cd2f02d639ec786812721fa00c40378015012603541f1816707124582037cc59141a102c1f594030005005600a8f0c809f3c545b6817121fe38ca013c0f92866028200ac0d5002a0fc420580871a5d00566ec846309420054013806f01c2466402790d880df2bfc697846300de09c48e186db0f2a2022037d1991e162bfc697805d01f2022c06a809503323da4368876b05e6448c15782c505961e0c0378ef91e3607040de8f170bee39ec7518f11024a36ca04ad1991e162bfc697805d08c603e404580d510121e443c7878505e60abc16282cb0f0601bc77c8f1b038206f478b85f71cf63a8ca618f10809f3c2c04a809701320d547518ef908de0ce44564027802a34bc6ec8eff009e1dc400a8d2f1dfe3764013804f88c61b543c987e11caa) (ReplayFast.packedGroup 6 0x5406a81e51e7e2a7c3458ea30a9223f44978a7f02fa1442050c0a10082013c788800b1c66005487e8f3f003a04a42b98ea31e2e152c2bb90030a5e34cc4b689330a3e096a050c041009e3c440058e33002a06640508d2f007602940b38f3f1d4615cc2bb8f171e2634cc0df852f01fa5202052cf15001631640528a0d1ff613a441e40a581423c3c78a84ef1e2e15d421840a1a35e01067878e7b008213d42798f170ae63c52020c0b50236002c7198e7b022e013c7888f0f075a12040318091023a531409186f50f0a1b4c50e84430a52049478b852f1d4604ac0cc81a91bb2010405080f7014a1adc77f827103ce095c9f58ef88257071c1f88efd03250496787804f1e2239ec08e94c50aea15cc78983fb1e29048e73d800b1c6600540b0411d801638cc00a877d202e058205ac00b1c6634bc73d8117009e3c447878481002a3c3496880b51e2e04742ba8f12823b013c7888015016f2b8c07e80b68237002c7198e7b022e013c7888f0f0902005422b811b1e263c3422f8dd9023a4b4405a84c8823b002c7198117009e3c442408015009a33ec407900703323a8c78a81bb07ea13cc885815f0dd1046e0278f1108b23c32082c46b02fe48d2066c48f2289030e08c8ea281831d2c1e640b78d9e1e54481404f809e15dc786804f0132005406a8f13018234bc07e8167016e3c3c24a94e12016108478c80c31cf6033407881b920e1033e2948454819b035400a8099009e3c4c06080b71e1e1254a70900b08423c640618e7b1e1a34bc57186c901d63c4c69780fd00ba03540678f0b0382033457f889f26ea3be2066c0150199033e00a8843019b20fc49f40c3a2c2149408d40b7802a3c340608d2f15c61b3c3ca86c901fa017405b8dd901aa030c73d90fd1e7e072400e8ea3011a03340df81bd1e2e3c2c1c48252819b11ec786809901aa429c15780f109323c6c34e82b71df218dc77f84570209030e0278167002a3c340608d2f15c61b1437986d90ae63c5a060caa3016f002c0278e33016e3a8c0cd8013237a054a05bc08b1e1a013c0058e33002a3cfc73d81170ae63c5c0e180b70e4e0abc0608f0f15a21b6427a86fd21161e0407a80f7231e34bc77f83f7068e3c62060d467009d02de0278f3f1cf615cc78b81c3001638cc08b805f01163c34024801501aa3c4c00980f9033202dc23e8f0f092a402c69b83f1084610841579061093d02de1f9847b016b1b6427a86fd0f02463a027cf0d009e066406680c11d4602d478b800b1c6604640618dd91e2a005488580cf0dd1013e08e80c31bb20334026800b01aa02dc23384ed009d033e3798969019d04760618dd9019a013405a8f171e2a002c71980d51e1e13bc08e80b708ae119c7898f0d142e4e74a47411d816a3c5c78a8f0f001638cc0608ea3023200540cc811c819b02d478b80c11d46030c6ec8f15087234bc0a1812b01f63c4c77f846710b20a5c7878403019a066409140cd89de002c7198015067e3c3426c80cd12c1033e83a8e7a816b033c0618dd9016a02cc23480d518b2419205ac00b1c663c540618dd9019e3c3426c804908ce3c4c20384ed08ae03047518119002a035409280b50332442c378877507a2164c111800b0186376406784ed1e1a035471980c11d46046422b84671e26049405a8199002a3c5488586ef0d962b8c6978049080e13643788775291e3c3c1e88ec10b323c642128a30824b002c7198f1509b201242038015009a01546978ec115c61b1c3b7906d07a24e140a240cf819e008481640cf9e1a14ec24b800b1c66030475181190186376478a801501aa316405b819922161ba43818451076e14a40c181bb037a39ec1928f0a8183030478b80cf03320aea067c0cf1e263c540608f171e1a002c7198015024a39ec08b910b0dd21ddca648d831e1d04960608f1703a614fc24b809901aa04940cb837f27fd03060618dd90352030478a800b1c663c3427684d913f103060618dd90872033c789812b009a3c5423e8099001638cc06a819919f6115c786804909b2101c06084a30f26428c37b877112c225a41e58f0f1cf60e9c24a91cd11ae374a060c0cf1e263c540618dd9033210e40958cfb1e1a101c0058e330092115c38c847d02f2005406080bf01fe3bfc13a8289215a39ec77c8ec109e207ac41584c3074904ae69780fd0285033e06a80c31bb2119c246814d018606a46ec40c39e2a002c719815b1a5e03d40618ea3033604aa061c15b087206bc78b85750872056c0d78f171a5e3c540618f0f080603d478980130332530c14e40c38872056c0d78f171a5e030c6c18ea281870ebc0058e330336033c061415b858a0ebc7f882c5092a3c540058e331e26004c0cc819b1d4609d473d815b1b063c5a0adc0f908fa13c40ad42c594623c3c78a800b1c6600541f882c508563c3478c84d90aea3c5c27789610efa1ea40998518858b3c3c0058e331e26004c07c819903363a8c13a829d9cf6005414e8f17057714fc1a2803120110a7623d8855220509d6a618578835f34bc07a81439e2a3c440058e331a5e00ec00a8143053a3c4a0a1cf151a5e050c2588f0d081e06c20a1cd2f1e2a002c719803b002a3c3420780790d8a1ddc4b093631e1d004e789800b1c66010400a8f0d1ed21b54376801307e63c3c0b3814309a6013a009cf131e1a00540058e330082)) (q (ReplayFast.packedGroup 6 0x50a034c133066a236a024c30d0a4e0fc42b385471e7e14a4237863104e20124099806f2046056c5eb8cdf027a0772024c15d00d2398c7d98fbb1c1601244cf4069822e00047108e6d00d239a208bc04902c2045c74c8e9b133e36ea08bc11702bd05867e28e17133e3f220afc4f522ea426c2ad415d9f3e3eac72e8e911ae63e720adc133175905662b3936b1b69054e1868577061a14940a98fb91d4a0bbc0d84153861a149475286851f721fac0d8414d835238720a2c8fd028728fc71e41418ada1264909413b86ba21ca096c45707c904ae2638545245a4e9c98841298bfa1a1a06bc39f0a3e015c06b41278962049623a915d1379048e8468f290d1219b42c48ddb024240a48f5905b09a22ca49ec41218c5a481a074d36b07060c143ad8bd50ad21aaca118f3f01b60b44074411d8056006c9608220823719842658a3282330c1433d4113969a2afc57e87df0cea2262082cadf15ca066c73e40f78c521f92079c3350fd503a61bf93a2819b155476840c384c603a205ad395118604ba052c13315de030c55c80b515ae0334573854d097e03cc05089c902fa0ddc33f87ef0ea21ebc8f885330c1e1564052834081e702d456b80cd15ce153434888cc81ab04cc33f40c395de030c06a862d06ba19a406140d5826602d456b80cd15ce15343488e7f11990336577868f019a2ffc09980b515ae2b3c2a988cc819b02d456b9269016a030c06680d50f5a2bbc34781330cde40843948e7e81ab1c949f340cd95de02d40998683019a1eb406a8e7f0ff21da4061862b0cde406c55e92051b210356577868f16fd033655c8aef01861c945338259014204cc34187ef0faa1ccc315866f1fda2af406a84390199035630b863305b903363928a670c5611cc04d94130501030e05a8ad70cca22744508ae915c2140c25e86751c3e1fbc3f687c50f321f540898acf0266033429480d515de407c061868f0afe4d845be83c9077e1ae453393e703da2ae412c828d0606110430c40d595c202d456b85031c3e1fbc3cc89c92596255a066cae915c202d456b85031c3e1fbc3cc8113159e2b9c50986910a9a4e7c533813b04c1030e57780c18266498205acb6501822b9c26380b502661a0c3f7875110d253646c8858702f20da46fd94eb1571030605a8acf0a9e1a443aa8bff275902d605a88a301822b9c2258206818303045748aef026602d4338881114ce1f6c55c88a304b2030c06686330d560e241c583690d52156455e88a1159a1d542b48ac128a62b8495c926112ae03c41dd86c1098213e4025820f01e60b6c27d848902b1033614680c58fae1fc44b340c39b1228d4319891a816b0304574867102662bbc05a8abd10720d3c6c48a67157218cc12c8a351235030631580c10152228c09793950cf224c459e860a818303045b287550266030c822867c818739e44d381310c56272450d931b01360692060c0b51ab22af205bc4ff247d02d605a8e79061a159c09984ff17261ab205acb6515c21d544e48457113a228482090ef0fde1fe43d7876907220da415a86ad0ab2159c573869109824ed49d6853309f212041d6861d02fa05ec8288ab906ba299c73f82e10dbd02961b486ac81432bbc80f87251cfd02561b280b30b3e07f2037caed15e5014e07d924d007a44a2027c223009e2a84574833500dd013e04a8053146a013c53393bf2691013e0298095014228d411182f1014a2af4523804e814b014c04a906a81431fd451140958266014a037c2f1156e07c4528405385e228fc111858f009f0cd476b40479d3e010675f8ecf1db2057473a403b8ace527c16e40159a063a741228e9e8027036c165952e80173c340298f15008e0fc40058e33008234bc01d8013009e3c4400a8c59075613640968f13083a3c641738ec100de1b1c4b8807d093e376441f81b30e760a5a037c00b1c66014c78a84d9002a0104697804f1e220eac009804700760fc40968f13083a3c641738ec101aa1dbc83683cb08ae117c6ec8b35033206a4061910a80a7011c1f880411a5e004c0278f11002a106c78980b71e19011e023806f1e263c340208d2f081e014a023c06f1e26004c02383e70042002c71980411a5e005406a8c59012a517c4b880fb1bb23bfc08291b505364e4204ac04f1e22025478683ab001638cc0208d2f00761b1c3b780c0812b01bc789801301aa0332037c04f1e223c341d580411a5e005407e840b08b21d2c9a040479e1a01046978013009e3c4400a848f012a3c4a020c0471e2a01047898013009e3c440058e33002a3c3402483ab080e116426c83cb0ee61ea451884251e3204cc28e4047802603540904041a37a011a009c00b1c660054050801300823c348de8f1509da13644bf40419a5e4b440058e330076004c05281990142013c7888f0f075a018c048801518b201bca6280c51bb21e0483681a90d9e3a8c03e945f023203ec35b81411dfe082c8da8ec100aa3caa009ca81014a06640098dd91e26010407b80fd016903de0278f1101423c3ca6287810d9e02940cc80131bb201040058e33002a517c05ad0751a5d02960528f13014201040e48f0f009e3c4406a8c59016a049c6ec80f908b63fd41f88a30816b029478980f71a5d02962bb80b48143028405240b58082316450680b481ef013c7888015012a3c3205ac00b09d23c540e4804f1c66) (q (ReplayFast.packedGroup 6 0x10c4111918b00424ba49c8819903c2002418b804703e233fc0ad4047844602ec49d804683e3016c0ad41eb9aa23a148004125886e4574711842e81a7034c0f584b10d46149409240d383d61a8458f86a30c0e12c4118915d01a507ae32781eb03e21a943178591009e0de45ea41f183d607c42f986071926073c19a41f1896207c434f82070c0e10da103d15d08e907c62588b1f0c0e10ba0f5c4b1006a19b4846852523262c7c2b481f10cc6488c0f541f18cda12c42929193211a2c7c1da81eb9aa210c2035c15b04c201aa014ccff028e16a428a87a70eee5314014405b80d62c8c0f5816d00b501ae0358cdd0496091471341ed9eca3a5c7af41eb96464c9a0f3cd4d09be0cda0eec2cb05910746409815a838f08fc68d41b5853e06d49dd414d829a06a446841c3934e35fc0dfc057139506f66c6862b09da4c6c0da921a83733c9c0ad41b3842a056a0d7cd7f04d5066e1b08eba832f1484298856b0ec615a44a1855f03270e245ea41918a4a50720c5cd870c5a49642d8415da7aa05720c1c65910bd05360e3814c80a7092c0294039807212820bfc8c31d1905f60528af282f707441a541678cce224a0b0c3f1104d057ea448da682bb40942ee415b927e288c0a189af02b628bc09b815e804f01140134143806a293c0a1886b03be24fc0ae81b102c239847fd8689149a291427f85730bc213042a686a90c9618cc52a8a570cee0f542c185bf0f9a1e649cd8a2282c306c449f815b145e29643aa851320821fe43b4839106d205842b986ac82c3296449f81b10a2621ac59e81331c81057649f81df006a293c0a1815b145e21ac5268d7b14b21d547e98a230ff21a043b48391148a0da428f8a27167a250c355946b0651050e0a18a4502ba288c49f8035149e153452692a9044905760b38143148a24fc511872514a235840ae8aa51475057609e8553078e13820a1c16702ba05840b38a571e521784511852114a205ec51d817d09da29342638a4f0cc212ec2bf868f14460d9443581310292050c9b09507041206c42918a5502fe1574515417f8cc23b1c6d741438f861f2c81d87d30e9a3f5c0a190c502f2095480e8a2a82fb1484273417b94ae29442bf8d6106ca19c40ad85051fb61acc3e5877b14561d3497a416782b60cd20b0c15b143e288c19a8f290bc205745288a35127a058451d8167026248f452786910a9e17920b3c5a3062a0f0c3a481b10f92148c9208a5482c33ca42f086710fb628ac17e886514ad057679485fd0a42180c7dc81b102ba1fa48c481ee82bb21ac57d415b83c224fc0ad815c82bf05744d7815f148a0584515852110d600d43438531149e15642b58305070633f43b186ab02f20cc42e5928506b10586674816082bf26bc0af8a2b1302058601a8a4e82bf26bc0b087650aaa057c1c38a4c82c326bc3cc92cb1499057e4d7839307220da452685552596439c01d87a105f609ec38a89dd143d05764d78a59144604dc0af8a450266057452c81610fde259a0b0ca2f135e288c52c87110e8a0c5418890c504120bec3238a2b067e19fca4984570ff20da43b48393056a35240ce8179260e013c38e8e0082bf26bc51185f114b105764d78a59149a142c3aa81330cfa288c3f781371a961d143cc8a2b062a4b2c1ad8209148a0b3c504921b146a29420adc9af29da063c5228a2b144615549548a4c82b3082444c41238bfa048a0a9c6650b4d051630f8b7c82871884956414187aa40f208bc35b06ea192418280f9a81a0d4a05dc945127d01be1bf8d1880b3082419f403ba1ce1934402403580de48b407c82610076356408b8035061a0164a6c852727aa013c01a8d59066a02ea02cc1411ab2159c01d8133061a13fc356836901f24adc08b8a050c9e13dc16e863d10522cf4087936b109227ac40d806f02f215040c8909d280600bc00e8059277e08a44388a5d13661bac53b4141822e03e4037803500760b7431e85670d5a0c3427b8d59256e0504a6c817903a203c4087882911fa050c2c3825f06ce08ac017801d243608a450a887114e229a44aa8a968287045c2b3814100760b7431e92b70d5a53640e8890509ee20a402c4141806a0c340a081430a4e02ee08b84cf00764adc4ef90fd0175050e0a080f900de00d401d82dd0c7a13dc6ac92b7028615bc078810f0289050e25d80f9006a356408b85670d5a0da418684ff06ce486c50a88fd165a4f7c0a981430a5a2a5a0a9cabb0d622b620a1cb2d02a6050c10b852d174d054e2968b1882870bf435f87430e9e0cf45d583131781050601a8d590669045e2b280f99a1e00ea05dca851ad901be2b3936b0ace00ec68791c5110d00d601d84f7256e2054103814f00760b7427b8567256e18f432786ad002220a41038565006a01663178474806b00ec95b84f7040e159c2b293cd0c9e4dac40d82dd0c7a03c408488290d5a0044336822b04460c7c2e78059006901265fc8cb507f232aa01dd2b70ace01240ac81df034e151c01d89c7040d012695b8049040e0562024c04902a60b74319830d0aee159c9b58d59093223442a38543031605e40d4866108de0cd43038a33111a1c9405d834280d303e413c404982a60c342bb82dd0ace193c95b8159040e077c23b8499028212742a381ab035234842b385430cb21a942a38f3f1b224dac6ac80490e4a08ac03494c1066a) (ReplayFast.packedGroup 6 0x115c33681af0d461c740d187db0371068e35181a310f506be0a1866d236a08c20a1c8a10386081c8dc87370cda050c0d781bd03d6023404585530a9e21ec47988cf11e2085c1e1818d1d4207e46e241bda43606f20d7c66d03e206bc90d923f11ce153c48841af922e19b40d787db247e238c045808f10c61cd43e3854f11a636e442e41f18fb621d491f854f1101050e0e1820723721cdc41d81f1040a050c10741f18aa607c2103c35f040e0d7c102820b041f0224046809110fe21bc74a817b0eae04c43da923d11022d1c906420b86be050e45f808d011e410c1088142838714840e1835f040e08144484207914220ec09e817b117d070e29091b90e6e22840e182050aa606e60f8881d104a486c0dc41f1827a05ec43788ab243607c2102c08d011e21ec45790430422216a0dcc1b903e3022c047813d10c205ec45b41c3a3721cdc290866d0386154c0f5c7db11cd070e8dc88a10e6e21ec0d188dd0a9e00d447841bf8cda46e44088737037b23e42a988e6831f249c3458521031e23e20d1d21b11ea06bc479418f91421a2c27f81a3031e078440b41b9906e06bc41a418f8d1613fc0d1813d02f607840c78846834715540418713206e1e6c0d1813f20f1068e4ab92cb1129020e2aa808d0116298404181a2835f022c047922f0e62218a0bdc7531d29054633c804e829719e4099906b02f904e600d8d14824b08141c186aa823f0ee446b4113983a1a92082c1cd07d5040e0fa828681bf037c8c340f390e237a40b6848281cf19b458f40df8c02462a06bc211042a2a82060c2150bce1aea05bd15d22da0ab2058cd8524b1021e66885b9081e100c78e40838272255a00fc84316cd0066351946d06ba007c2b98019098e097c67c811f245900661b086a328da007c29080190a3e54ec2bb913311a225bc8f3808307ce333404386c30361021e1b0820906ba1784079888d02262d5a041c6a328da286a00fc4ed0d4651b40df80198d4651b41b0844711a20d7405b801919f215cc6d040198d4651b41ae836111a2111c05b80b1018225bc19f80d70a3e14846c981b1003e043c00c802107ce021c0794019821e079406f85210a3e23440418103003209dc0734103805e00cc0a583e7066a041200fc5210a3e234422382a304de007c019808301cf0f9c07940d7818202c4351946d06c2111c1ae8d2b1396043c00f8cca818302c4351946d06c2111c1ae85770aea272c4ac801f04de438415140b18d4651b41b0844711a2024c081882922c2072c0608ccd01ce286c058845501ad039e081836f045d035e351946d08da15dc4e540c18d4651b429084ed139635741cb40b79a6e09740878c0080b3090c07380c1173224c406b817b0d1e02dc099815100b204920bdc9790c42142c5ba415182a2035c060868f01ce2e6405b813328da18740bd415181ae2e6449880c10d1e039c05b813326ee054419f817b8caa19d45db89071af90546104812582a62a0c32a40d7973224c4060868f016e13fc0998679035e082406b87252782054c0be40c181ce2e6401a80b709fe04cc4c681c3018206c434881af09da0824273865d099624c457780d703164f040a940e781ce26340d88b99126200d40e18691016e04cc092850b0cea05444bd412581ce2bbc4c681b1173224c401a81c30d2202dc09989b716f1039e30f868f016e034e09988cc81832ee42858998816f2e6405b80e701a603042a7812509fe1a6c0bd850b16f215fc2768131158e0db451b417b92f615fc276813112ae0db40ad40e781a6049427f80e702662b346c681b10a262b0c4ab906b128d034e09284ff01ce05ec56681bd01a505ee060854f0fbe03042a7812509fe039c099817b035e13b4104813103720c543a687f90cfe19d433988e11afa2ec20dccb49158d05ee060854f170d030609280e701822b340bd81330eaa19fc3f787d50f8a1a6c0e18b7d0372251a060c17b02661d5409281c3018219fc3f787c526c2012c33284ff0fda397c2bf87d503e2142c56d8b7311fe41ac0f541f18f8a4d84025857f0faa06e44ab882f12ee07ae6ba830108ba0ef20e1cbb30a1626520bdc125026605ec5d7850b132505ee3aa867f0fde1d1427f81af041213b4098831516922b6a092ca7f0a9e15340928b70824f18543524125824a13fc33c8983107a18ac9ea8126824b2614099812509aa1912092c82d0afe039c34d8133024a2e6c33a867f1fc21fbc10487d50b3904960998a9520d60292073c035024a039c2d789aa81cf04942c9803509fe04cc33c866502f6142c33a85070cfe1fbc3f687c5038624d472f936105f6082419f81b109ce132c276867109621c7487c8d9d204a12ac073842f2756181a0e1c5510a16265a0bdc03502f615445da417b824a2714aa189a8824b00d427f812502f607ac4fe89ff0a9e070c56a41eb82f6155c2a88b7303862eba0bdcd6313e1049601a84ff0a0604942a88ba30aa227a40e18bc6824b27e44f481c31421034e4c581b0808f286c4f34009873e12c41f88457006a193c069865b0cbe019400486ad0d52464c0bd9199062e0b5c2f986071d6e3d5c7438f891f1a08f407f805f08fa002c25182b3057e1e3a004c0d3096215cc09286071af6002406d83171661002606984b10ad215cc09286071af60c64327865b0cbe019401a895103d63994237846d21f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d343fc80d481d71d544898b81040218a41358a9d04122ad4392813301d5062e765815a82cb04640b2800315ce2c9c59f81a105fa04cc4988ba30316283c5ac852a831704fc557416582322b9c59381b105fa4f545e481330ce64e2c33f81310fde1d148618209094e2f2c5d1929d0fcd04660c7818b02ca1c941ae81b127aa16341c1830506a204620b2c165031f063c0d0c1330311063e0c581b127ce4f545e48673026619fc3f7866527c2509c3e0871d1065062e0a6815104d608241c18305153a2e0459f86290eaa193c06a87ef0e6647ac5a5942f052906265738a9d20d62f1a0b2c35d02660e0c9e486ab04aa016431986830fde1f545e3942b1795053633c813a81d719fc3f78745218627440758b10828719bc321826b0cbe162c3f184ab111d04ae06d80dd0abd03be9f3834e81db1ab45138ab1065d03ae09f89e50629032613580af160a190a063c1c919ed03168979258812b4f0c303409183de10c40d8408f8c9e362440f92da811b308c5ee816f1829022e2f39370811304c404a404d8f3e015c19a878d044100c68e8817c805f13942b8862b0cde12d425686a5036a00bc05a812b07bd00be31584730b4a00bc018812b263500c60d68882805f00c450d818b20b5000601780010266248c062922e805f023404780890fde1d44017836907060d0445f402f805e247404487ef0faa1d4404580c7009a18cc355408b805e247404487ef0faa1ebc3a887330e22248c45081650286160c44486150f390136048808f01d900be04487ef122e03240268305280603bc075808b060a3e4c92f8331005e3ae2075c305280612ec3d7808d01221ab42ac853d0a722442045c30506460d6477986ac809b0004026838d0cf203aca01833528c2432404540ef8b1219bc077863d047633942ef85ff08c903ae000804d071a19e4184814d21922f3c075944a829b0004026838d0cf20cd4045c04d071a0234045808f02990326337804d071a0234045808f07060e240649403278e0c5c0a6cddf029a3a9a064c38907160e0c2c480c9000201341c68679011a023c321947f20f60cd475340c9870600d4064417b8b1a51da0a1c08d0122022c47c8923114205948f88a611d2a2224488884f117e063498440cba0b61152026c00100c2231c3f787d5009a0be2064c7af0ea2023404880c902863a5406541438f5e1d444578e95019101360a187ef0faa1d1439987110cde22844918165111218b40bd8209009a3fb4427404d811a0244045808f14c20c3c18a88f90ca204c430c817f009905ee1ad8001243609aa0b2c08b011e188c0418282828722fc3f787511d2a029400040ed8b06186a065d1f1116503260468091112247c444b40c795de3a5445d40bf829e19c4a2e40898002018609989668003063c463806100022222030c0611142020e108815a80c3228403082df02b50186030808b011e09f439a9037062a04dc41d4001806a000404180bf0112031c426854d1095031e2a8855511e102fe44b8551108902260448927010614842988559006a19b400080bf018e1ca44f440c7908e154445940bf924e000404680911d2a05ec3ab81310f6a1dec25d8539018e2132041c927006a19b40008089011a024439b80830a4248442988559017e1edc29a884d112e22cc0bd80c7826e20c205fc737124e19b49088001011a022c38a8759017e3a540d08844817f023404581a1108d020e046809101061c3c81d874f017e249c01a866d0002225c74a88b306ba0e143af93cb27924dac6f68ef316520492041c0010106213a05fd1f10a6e13044774083810623e2030c001109d013631088e680030004493400f862e1aaa000c08d0122023c026836523720004149800f03523ab2007c36523720a4c3368811114a02340479363001e5064228941708a603b42bc8031035205a42928eab1d5239bc046808f29ea3abc92283f31a0e2084465816f11aa3ac2007c3652372076c69c923d037d00063368811114a022c0478001121a368c9b18b01001e14fc6f58f3f1b6213d4485400f9b464d8c580808b011e5064a0b8de11bce15e41f9852511aa232a006c03527f500061b280010a4206fa000c0890a62022c048814306ca46e41488dd1051637c40008e0502b60244045823f049609346ee8cd90e3e3842000c7ff01160244707800d1bba43240c487ff017e032c06380c90122022c0d38575220200047068db707f605b417a400d847e1ffc0e9800f001a024404581df0aea01847068e1307f653fa0a1c36523720a44145866d10220034046808b26c6050c6e18dbd1b8e076c0ef8165219236fc11f81a30ae601846e58dcd2a0637120d1c66d102206ac3f481a28357505c9b784cd0a89068e1b281be82cb077c0ed836504c6094c692816482870d94336881102860634a0c941702cb1fa40df4143828615048e283650ef606fa0a1d27925f6415a026c18f028614940d181ab0e6e06bc2bc886d03be01340b28d390ffe14ec81692bf25e1013629281df0af21a8ca1c84ed0372501c0db8021009a1d020dcc08b029a00040dc92e3089a4e4c21841b98122022c7078e0d1c06135c23088dc835f06bc0a141ab828650e429281ab035f02242ba86e0835746e41af891d0cda0234045808f0af221b40ef91b5035637043ff80611dde37346df85bd29c2371a0d1c8a10286) (ReplayFast.packedGroup 6 0x2520aac12f0c8503de0998152815f191c18786b480ff0a9c022813300b24efc4d8902113ea26e43d982130459011603087ef0e8a19bc2c480a500fe0c1433180af029209c4022819704d6082418a813111da03dc1af818d07d21b9a07bc0610fde1d141358209061e19343f881330cca136c07b89ed019a2dc2022c58902aa4e540a48271008a05920aac07f0b120c1432182091bf6052413880a502664f9c0aa89e902a5055613893c0829301fc3378589060a198c0ac8155117205245564155808a01fc05781170b12190c0998679066a06c40aa953b1f1615dc20b415982b2065e05c80452812059603f81170cf20cd40aa415981720114052807f022e02bc3378589060a198c03087f90ed21fbc3cc813304d608240ac816510fa2a4c066905b23d613446eb89b482cb24b46eb832c82b329d453b8a79078229ca0aac67902aa05620a4c21d04c902e603f866f0c5a4842057c4ff0b12029403087ef0e8a02bc3218209286902be022850c80ff02e43158589014a01843f7874500fe48cc861407f815e1c94537807f0106029203fc0a500fe2c5c03087ef0e8a059207cc623165502e605280610fde1d1405c826b0412430c58540b9814a01843f7874504d60824861807f008a1e6458b8b21078206c2057c07f014a01843f78745017209ac10480ae817318ac2c4923300fe029403087ef0e8a02be86189d480ff02942c480610fde1d14321820900fe02bc187831505f604c46fd89a700c21fbc3a28209218604cc58481a280ff01fc057c5890c86087405280610fde1d1410490c311822ab42c4866f0172198a03fc0a500c21fbc3a285890c86082433c807f1d1218ac53e866f1fda02ba03fc059014a01843f787450b12190c10490c3161203e403f887c81f337ec05cc66105f64ea2022c0a50b1201843f78745026619e49ea8643297a03e4453861d0352069c0228661060e48641104045914e1a8c2c4804527aa37eca0184cb01720cd40a48196834f190c10490c3061e0bec6fd81a39386054a07cd4bd034616243218209008a4f5405280610fde1d140d38305280603e482d91eb09a206ac815818d061e19344ec80610fde199440687c083571a8c45341a9808a52f487680f9860a0dcc1ad80f8834f01843f787450412430c0d48511034d06a68618a6b15ee2bd457c830f0c52193410641a780c21fbc3a2820921860c3c4b18647273208248618315079e07844e741a3871a43b40224197a3d6416c951822111ae08e443b418f843e52ac1354165a1860c5409e8962815f4a8c4d38335015e281a0a9c1530c821934859415d864216ea000c0010ba5047600085d082030004372407380021b7200bc001002d01162c485930b6a0fc49ea85ff00e6001c09982cd29c616ac3518ac5023a51f4454815d00164c549b18a3f05323d347988f511a8a0eac38d87230ede1f442fd883f083e04044468def008a0f320aec5890bfe16ac3518073000e22a416694e3158a04cc9ea823920b628fc14c82211e9a01546f781651ea20574262844e82cb117c5c8411d8b1217fc2d586a329c64eba039c2cd0bfe01cc0b2818f0b12176ca7185ab1c8a1a8c3448f57023a22a451f418f8b1217fc03982030bb501ce2ff8165031e4f549b18f8300e63e242ea8589032e108ca718f7108b22b1451e883f15a60bc20cbc5ff0d1a05940c793d526c63e0c0398f891ee211645c840738baa17fc9ea83f10b12164c20d841f0d1a359c81494e31ee229b46ff933f08be20fc475912300e5063e0b285ff27aa16242ec8b6326c6063c20d868d2052538c7228a6d19aa4b3c6888aa8831f17fc7c485890bb24f549b185ff1f064f542c494e31ee2335422c8d11158a2e3a0b2c1650b12190c2ff93d50bb6538c7b88e431c8a29b466a92cf1bfe416c9b795111f0505962ff93d507c60f840b28f8900b20fc42c98f8b08463dc46b3844f007e03f459b8f8282cb106c02c8f8a82b31624182866f1e1105560d881590c1a0e3c0aa41598b9a41643f585770b7505560d88aab060a4e0c0be8a3f009e19bc178815b04223b5c82c81e682833dc47158f7a800b00140c08059129d048e2b489508233055491640ed8d0a1faa03ad3c726fe09ba00cc019178e01d437d80d586660de40764075932e022c527807501aa2b9c1f88b3f02322a741788b4b04222ed42848387174614847dc8d568233265c0458019178e293c03a80d515ce2ed42848119164e048c500411985fa4aa45d18d87141e04dc81f831081ab265c0458a4f00ea03545d18019178e0fc429081291f722ed45e48ea50281035600c8bc715ce134c4d28833114a0d8c9e98a9d167e2c9c527827f17950066573808b00322e8c1e289970a1e06cc27140198a422b9c0d98bb50116265c284859307e2293c7dc80751a4600645c083c31add006611180191411022e06a8bcd036204645d18ae703222f1c527821528722f2448989971262065c1008a0f011604dc9c0411995ce06445e394391792293c10a8997027a046418a869b0e921f24045411995ce06445e38a4f042a265c1c38bb481d70024498814e81ab03540d8808f02662b9c0758b270eaa265c5da850b0466293c44c8a0f04223a4c54e40eb964e1d545738133176a265c167850b02b1035608c816515ce2c9c0d8875501d603545e3818b15cd035613582092186)) (q (ReplayFast.packedGroup 6 0x2f72015c1b12a4a00ac337848f012724ac1f34077990e004c33786570cda24ac63b8be90126324c3068607083a109c1f885b51912323c07b800b0bbe2c3c2408c8b096201da07bc01318ee03ec350869f1272035464a8113091205c478240eb848a0acc47b91968127004c63b801b84a2056a009c01b0126004c337866d072a086c5fc40938036024a04bc419081e32aa049c013036219b4338883d0a4e329c2088cc2809300fc01e8c468057012401587a517dd00ae1fb840517d9006ea9280138026006c04b802b01263ef494440d580ae3382033cbeb1e0a325a01ccc9d063a323a009c6a10ce21a7c009814f00720e8c13081128073043c1d94013802607840338199021e0fc43368335110a454464a8039181654ac48c80d5191e10842138c89191a03f469d90d300150356337866d0ce203544d0895702b608544c140398cda0cd42f083f10cde19c40758c8f01aa26844ab815b00721ff44c182112a6503ae1f88421084e15cc2458c8d00d2321a06ac6a10d3e05bc0b88c2f21fe044a033c6a10d3e409c1a384250856437c8ae81b708ea3cfc679806703c219b419a8925123e54a464740678cde1a84336869f134224ec16780670555004e33690f1002604cc64940138cda043c33780130b1e035417b866d134219bc32d86a10ce21a7c1d1839b1926490c5d6813d022643fc19540138cda2684087866f0d4219c434f801301aa0bdc1d18c931886490c5d68d8501d5035633682c705d60cd406a4013821e004a066c5db0be5004e33786570cda448c89882f3019a004c2f940ef8cda2e42076c15f059d03ae92c813d0225035632d9108819b19bc33685e88197163c60b40b992b62b0a050c18f0cde000c3218149043a182c17194851a3d020626e87c080ff51bc0ad4003800a00d403f80a106ca1c9495880cd0266018432787ef00b2000c6be80b90d3e196c09580d506d20e2407885690d52126404080ca81ab0d9432787250d5650945988bd505a23d049aa81688173028403f881106ca4ac46be806100b21fbc3278133019a1c9401a80050b2202e4a1283690197032c5028b3a8197153468680ca8173028403f83652562193c09580050cf203c4386838905aa511a001c07f01421c9405c8002819b00d4045807f01421c9403087ef176a02945e38ba30f32056caa191a0817301fc0508365256204ac59e83f100fe028439286790c0a0d9495885271d4a14c42ba83fc814301fc03087ef0f5e02849b5835f279615640bc80b9019a14cc2b184bf17350336050807f006a01843f787990266022c0c48ba3176a0f049e98b808173029403f80a106be04cc01a882d0172486c0d0906b0a9a2e92050c061006a001405080b901aa033459f40d580c2153459d80cd9ca2056a05cca950a9a2a72050c0610fde01fc01a866501722acc05087c08173033406a80610fde1d14099826b041202e206ac035136201843f7866501aa29bc07c87c081ab0334315803513621d5403087ef0e8a199486182090f821fb4a00929d0af636b2066c00502a1032e33287c104d22f141e3940e80ff01843f780350cca03b403f89f902722e8a03fc0ed01d6032c002807f01aa486c1b3936b0ab2011403087ed0f461fbc09980350cca49d405280cd01de1a44a4140ef811627f42808a0a8197001403f80d524360d9c1c19425006a050c06587e281db1a6c03f80a501da188c5d480a5241224dc05280610fde1e6409f898e81db2a5454c8de5137d03ae03087ef00fe03ac34a869b014a166c21d862706d62a52075c07f00c200d43f7866510661f0434881a081ab029403f833f041203549e080f681ab00d45ad40b982b2054a03fc05900fd02565ff90c319b501fe0028047006a26c403087f1026619e403f80b9012a257c01a8e390285025633c86650e561abc3f2407f808e00d44d880610fde19e4332807f1a1a1cac3e0407f80fe18bca44805501d501fe03f862f2912015432780050cf2035407680dd012903b631780350c7e03c422486a881ab19e403f800501b602562938d2a80ff18bca4489eb15f5015627b8d8f0c5e193c01a8b3d120a02ac8f38470808f00140a6403181da0bba012c0d525b6009499985cb1b1100961998379065d001603f878d00fe00c402a8005012a16b2002c047006a01fc018836300aa00940778e5713ee04cc33c85890b2e0de46c48b311e82050c06d860b1522149c00281b0808f01fc0188363006a01540a780258c561cb432180470049015603f803106c647ac02a9115134d015682d807f006218ac337803503f6088402a931a82731a44a68403180fe09ac1048679026604e402c81e104c200c209cc07f008a0de41358b311b124b6c1bc80e105aa416c8f58d990cc24e9446b40ef80fe19bc077407f83c201fc09981a7034600d433c837d032a165c1bc92db1b122cc47a080590c0e03ac16880db067e2cd43fd8573030101fe1bc86ad039a1aac03f83610272078c31d4139a5824a5c4f78e8a80ff34b43568035027215cc276807e834f065c6a941a383463a94a7b8003039e3ee45a141a3806a068c15389f71cae4b6c1bc813329ee000c33c8d2d0036024c94481390ae600140158228834713dc1bd83610c9e078c07892c113de4a7a0cbc4f706f60dd49f283551775059667182ed0ad634120acca6521862c2204ac679008a) (ReplayFast.packedGroup 6 0x56c011c03d00462f841228c3a8047092c011403d80262f9c61f824118ad009e00d80130cde19b430385f317f2320c633824502b5006e009866f0d4219b434f801b0c0e17cc9428bf91906009c01e8c51054a092c50f403d802619bc350869f03ea031a013c66f04e2088c0098c8318a209cc639401b8cde19b402980270446006c5f0802b82fa035c0ad401b8cda19bc0298027044600ac00d85b50022012c2e5860d00920fc401e8cae809301242da866f0cae19b42eb860d07e2019c65b8cad18a61c248a6809880cf056c1258c4900ce311a029c02b0036004433785cd0baa2fe465e8cc900ba056c1258c9318a235c4081831d064232ac6088c9f00a630e2013c02b003616d4008802717f2172c5fd8bf317de2fb4033c7090efe1ef431c40278056006c008866f0cda01740138caf196a172c3068cb707e2056c1258c891892040c18e83211942303c64c8c3300a7118c0e08072804f006c00880270b96012ea9b8432804f09c401585b5002219bc32b866d0bae18341f8803d004e32b401f87090ef21e0436986cf23860264609810318a5009e23d8013002254c401585b50cde1a84336869f02fa056c125804b1886321c08180d51e0a302c0138112809709c423d866f063a0c840258c291862040c06a8f0518063054013c137004d012e15b847b0cde012c6228067192e040c1ce8c0c80970adc02e81c1020201cc08e8001101632a422b83a7205a328a01ec0132a6232fc65282b70002323418e83211936070461a402b803616d40088013190631fc5f385cd0b9603f463e8c8507fe31dc18e832118f230b416181c1000231ea00dc011002619bc34f801b18fe00f40818c7b08ea00ac603403d8026006c5f38c3f049e056a00dc01b00222fcc337869f02b609345f0810308ea2f6c5f6802b88c604cc0774011802600ac01e801100a62f9c5fa8be10096093403d4053802200f4015801300a6320461f8c7b049e01f62cc807b8cde19b433888e480a7006c01e4011807a19bc33680110435012e5f0859917d90046029804b007a001c00886ac80a7106c01e85e10cde195c33680528097106c01e85e10cde195c336804b00a7175c2f9404b8836012c01e800705aa0d5a025c03d0bc219bc32b866d019900f604b83f1007a109c5fc802b0092004c6418c5101321b143bb80c50ae2106c2138cb519560ea41f886a10ce21a7c663848707b20f5c27a8c3903aa42ec4f0804b05ae000c429833a80970c9c04f403d807a124c24886a8807b025c015866f0cda012c6618c4d083a00f4303404b81d6025c1f880c50056004c0258053009201ec07b80d10d8a01f461f9197187501f61f880130132315c120807c81a3004c3bb907d01ca034412580fb0132547c36681f318a903960098c3f187630f4122909e81a331f462b8c7b07520904068407b8056025c06280eb0096014c02480f705a60fc400986a10d3e0a9403d86c501ca19bc336869f039620a42c780ed009d026612594be80f7004c350869f054a0b4c1f88777013201ec6368c6f12c20ea463883d909121a9c63a409987e2312462394f112c2312c04c8c4e80f71ddc1f8801300f631f463d83db09e60c9c616407b87e219bc336824b01f60ac4139807b0d9a1cfc172838d009d014e02580eb012e0fc4062802b002610746418c510092092c07d807b0d8a1b1c83e86d32a3e319c07b8c7300a632cc07a8cc90c2232e207bc111118903d6009841d1906276c42c84571caa3042025c0eb012e0fc4062802b00261a8434f85b5009610745ce8c8318a2012412580fb00f61b1c3b794e107de32e401083a701ea278426c83cb08ae117c6088107246a072c43382a481eb19c4978404b812e10d42da804a81d719b43378bf92a6a025c5fc841d17de2fb40158be117ea004c5f380c50cde195c33680eb17c6242416b80f5047e21e207ac3f129e225845f88bf7096e076469240eb818a0c745f440978cde19b42bb860d17f2025c661409981320d5a072c013187e03ec8cb8079187605bc6218321185101f61f8801300f601f4075817101ca306a01ec3f10b6a004c6618bf5190232c401e824b01f6329c03d83a90d8a1ddc83e83d9091233142e58c6301a307a40684097812e06c2075c01301f603d460340c58aea1ab2025c66f0cda181a024c04917da012c5f0409f91362a3203bc0130492091c5f3402b80ee027c01585e10aee10d204fc08d00ee00ac20d8bf50026006c6404077805601dc20e841b198602363368671129501de01583f100ee1a8434f80f7011a10d46558cb5007e0ea404f89e101d630e419080c4818f237c11140c58026320c07d8cb518ce09141608cc9018e45c4639409f8026320c07d866f0ce24794062814f18ce49641388199232e045436385ed0da631cc04f828f182103ae0098c8301f632d40b5945f0d8a21542b88cc6811b00ac1f880770cde19b43388427252e361430385b501d6055c19a9259011a196c1cc8d4106ad02360ab88c901f2023442b8c2481f305ac42b8a41198103ae3378671016219b433780770c0e16d401583f101f2307c60a803f0026306c19080eb183103e63378d850056109c87e866d0ce230dc61884d902e201644c440f7805619bc5f78bf9084e36145fa80f717be03e45ee895309de44045fb40f98cde19c405840f78cde19c427989530162))) (q (q (ReplayFast.packedGroup 6 0x2d144b9402d803200d44168d01152a2a648738a66804b0bc476d8eeb1cee13cc58e40239dda37547788ef508f601a200dc0190446006c01690cf0121006e00c92a315f5006600c801b0aea1aa200cc0230036124c00c8575294214c494b81290c7d006e012802300321a1c016892b01be006c354402d825206447524025804a008c0484025a19e0062011c0190a4a54ec2bb852500463a9409080190a4a008c75284f70125008e29280310361006600c810f00320774011868b05ed008e00c80250ad2008a012c52503620774012802d010a0f9c02984b90061014e00b82f6804b0774078816521c1008e8cc86ac803300d44e980230546006401286e10a621ab435494a1036214840298493093a01949f2835d069a23440db949d0061014e01182a30032009446286ac804b15ac09140198212006425b80250d0e008c15189d301b6036406e8ffb0a62014c5008b3102f61822029c05300a21a9c18e818300b9014635585c30b9601441984053806a0c1c18b81ff2615006601289d301b6210401182a300324a14029843100ae17ac4a192f100d5014e0d883ed03dd00960118035004a014c29281b100460a8c01a80070aee15cc0ef86ad0d5201b400680730d1226ec56e8ae50a5e3dfc6af83ff1ee501ce342831d03a1014e2928fb8804b12d415c8226803350e40d884f70d0e07bc2e485c50b9a1aac0c183490031008e4e9802300a6193c012917c80a714949228725014e15dc2928b3d0362182475282ee8047274c298856b0ad220a406d8b3d22ba274c29885690ad620a406d807512a207f400680ad0e4a1a1c3048023083a014c039402380ea1c944e985310ad215ac41480db12a207f434386091a1a3fec02b805300460c64191815b19fe016c4ab8963133636544ce4077810e33fc0a38b1315360fd40e3407593a61a2c57d89c080e7047c0c94071a1864314104808880cf00d4003400180024f42032c00100e90176000812480af000424d405380021642028c00100c9012e0008464809300044084043800246d201fc001242100f600092d8807300041d8403780020a82013c0010741008e000872e803300043314017800220e2009c62b1031002e000830527ce02cc9f680b8800f006400b8bcd0016004c00383650c5a3a3c138808b00060fc409780a0802f2f34009800b00b2022c03087ef0faa1f140998bcb178e187c91b878b0afe38645c0401395ce2a740418001179a2f2c03087ef0faa1d14005830f21861944593835f024d002e4cb808b00322f345078ae7026e1d54289801300164cec3b390ef208252449628209056a1fbc3fb82ff060204b438887450dfe393c0b98043038206740c2870b0eba0dc2005c00b167d004e2898755141e2b9c09b85ef00c2352c3f787f70f8a1c443a285f926ae1bfc09a92f904120864096817502ee05cc0388013002e160434d81a5033e028c0dd8b1b0da1004e36a87070fc206740dd818480233ee4676400b804a001e0028bcc800319c4000866d12950006337866d004618340118001000e004433786570cda10b421286070bbe0c8464740018cde19b400580010026086c6614013aa4a00061f88007001633140098c81056e30dc008866f0cae19b40118425085632c46538cbb01fe181c2da85df0002070401c4023801619b4661866f0be6001c0098c811986004432b85d920b23134126815a801715cc3548007802219bc350869f000e014411191db03ee0aa2003c00b000e54f2005c01121be1a7c00986a100160ab4003866f0cda032a003c00700220424009866f0d4219b434f808d004604cc05b915d066a22f423a842b0852330a011cfb90021002e8ae8010800f008c64680070362002c2048c868017001c337866d0889001e0118c8d002219b40038c93084a10b46448c8f190e002c4d0871722ba302a005c6710005001e0098c7700463234008866f0cda001c2118c89190e1c840059059188616640998bd2800f004c63b8023000e004433685790212041416a8b030015008e008866f0cae19b4011842b083e324c0668011004610ac6498c870852323c0098c7720b2310c126807c804719bc33688d8803712748bf401182b600dc013801b0022008c01e803f17e62f8c5f282b301fe19bc11182710b6a22141c68d4521721cf4174403f802619bc6c285b50cda19c402e953104a209146308c6700163154306803f01620cd460c817102d6318c61584210732440462e8c5f18b6319423d8709038a381a01fc3f118ce16d462e8ae30d8a1b3c3bb87950e12317c2e484a918d100f601b80130cde006c0118027002219b463f8be718d6315ca9880771906183463d85b5002600fc01e8c7d0e12058c3bf403d87e216d40098421190200f403c86c520fa351201ec0130cde19c40b880b1183500de00d8011002619bc336803d044607dc87b827123b600dc02b815b009231fc5f38c57180e31ec60d80772386118c2058c830f7606c44908c7d02e21084640404982b600f40fb91db00ae00dc337822304e243dc013801b002219b40248251048a31846028c5d1832319c8e184630816183436d87bb12421e5462f8171169e17242108cc48093004401e90f702b607dc8ed80370cde088c1388027003619b45f98be317b62fb403b91c308c62fe436d87bb0c1a1e545f783f1169e17245fd403d8036) (ReplayFast.packedGroup 6 0x399c0068457255238243d887970f4210e423c903b0e021c543a687e30ac605cc0bb800301fa4de425287910e0a1b4c92b87e10349003e31580431649001e018802d00ce153c0be866b000e1a4c00a87470052003c0be807f000d00a6033800702fa00b40148725004e000c21f8061218a1d243a187d92076184ca0d8b5080c300a40138725000615fc00a80670982001c0be82fd005a00cc349813103be017409e800d167a016c2f98677122a0e7c21e402980ce00b42a7800702fa0054022928c800f001c012802d022e002c03482f1001e05f40ad80290cd608441428061017a3102034c08f0095001e0128007006a05f400a806914c605e49dc819f005101a6003804480c30274178804b18120a12005d3e7000f002c1af93cb000e05e41c187250006009c2bf806126d5002e317800a80c31aac2ac863300c101962a6800c80c34bb4016405380a6005c2f9805b00060184028806480a7000c029815b00b60184060817c80cb15f4007945102f9018e0a78527107a392a030c1e104c253b40f0804480bf102c0d84007831a001a02bc653036100d601a80070aa200a2026c931036218ac2d98561009a058200ec88b004d006e00d8259003900fe02b817d0c5e00fc86280248007000c5e9405d8006268202dc00317ad01660018af080af000ca1e405580062cb2029c003082501460018d288097000c51f4047800623f2022c0030469010600193de8073000c7624033800624a2018c003178500b60018b908053000c50a402780062f62012c003165d008e0018b188043000c4eb401d800628b200dc0031441006600189fa802b000ca45400f80062aaa002c9310c164e52001c003004200740028679009e006c1b2890f001e00d4003804900c21fc43f680190cca04ac47d8b3d160e2e145658b7517060052010c003003a19e4002804f00b2006c03087ef0266056c01a813b004224c431790510c1a234401a802300aa193c078870d05960b5431982d1004a0a8c6b586e313d6356a012c29f248a0c2a011c0dd015612d46b540218032199468685f50101007600180230042082400e8025006a001c348800300c21fbc3a286790cca003c04a80a5218627343e04025803a000c0118021041219e453e805902fa011403087ef0e8a02bc4f480070d224f049b340218cf2008419f40238006008c06492a502a9008e00180050cf201143928335023600069d28000803b000c002801c804318ac4988974803b24c43158679260a04340d88133008a2a3c30583350281006600c86250316029200cc01d00320cfc099806104121fbc3e285948033006400e81e11671006600c8679071a04ec01080a5003a000c03087ef0fda2dec5c6867510450086585801d803a011c00c401d804206c405280610fda1e8c3f787d50e8a1f14099801904e20094013869b0b024d241048219003a15fc2ce8023005248b408c84b300b204c421c83110c8e0c0415e805f00c613f445840298046007403087ef0f8a00840d88f91162d008e03087ef014a00943a290c5026248b4001401d814a009c099869b269201843f795430d2e1d443a28019003a008c03087ef0e8a029459590c5026248b4012401d80e20072013c029004e2efa014c0611cb21fba013c02700c21fbc3cc8021036246842838025014a1a544be84ea804f01843f7802727fa187c595402780c21fbc3a280a5218608542c98d610b41009601280a500c21fbc3a281b3218500960528027042a000c00c80610fde00944d880291452187c0694029800e15444d14027826601843f787c526c22caa012c62f016600946f9931a804b02cc1b2862f02624d5c1048e3100664c6a011ca4306d626b2010c931014a01843f780190c5e00840598023004a04c49ab820903fa098c01393090702057a013c18d12b90096182836512624ac405980610ff21da43f787af0c5e06dc7a28179030e001c013810f004a01bc8f884ad1321009e0c380c325a9008e00c89310042029403087ef0ea21d1403887d50f8a04cc4b1814500464d5c09e8b14804b0b6401383931675008e03087ef0faa04cc00c8021014a1d443a280710f8a051400e40219262098405280610fde06cc9ab401d842a28a200dd29719ad00660a580610fde1f140998a3526c22a9a00ac6750f0d003e002813a801b000c5d64009801215cc35486ad001a002429281b1001e3ee4018400f93764f5c3448317007100362bb80099ff61a1c0068009001e3a92004c00d02b6006434582f11ff6193c004801b0d0e00d400386030c02039c2f5866106120c1c18c831b062e0c14927802109ce4bf41368cff00b624ec4ab8963017600544c38981008100360ad80190d160bc4327800900361a1c2f08679012200340d886030c0212dc257801d0046038457d4023836212bc25b84b10c9e00d400386910676454c69285a900522ef447089070a9a059a007c4f70b92003c025401d956208dc970400d9ff61a1c03b815d063a0c640288bd480130024a8a868680131a1c00d868b003200d4003864f021245747dc90df2006075c3dc81e507e2180c3008009073e0074074819910820bc45458169001a395c0c982fb004624ec0798a5b004a2a2450c8a871b2a297a012c68b05e2121466f816d03da2adc54a82671471008e00680190d160bc400d8023004a00b42418d9b10e2)) (q (ReplayFast.packedGroup 4 0xc315893100021cb40258013021a0bc402b80e308e612340674005801a000c3158931151e182c002400f801e009401a8003001a001c0be8e2d0412430c3a1803105fa1a442608007000618ac01a80a911861a6459e805b2362009a007c00702fa009434882fd000600348068e4d1591000e001800f0092001a001c0350022000c333803900aa05f43f29037004a0114862401193e6000419a400f809e00060068001000e00540078010802b16241b1862b134e3f8c05f4011800e003400b8e57004e24c4111802b0436183476a801b004e001c00680170056000c498821b1cae088c3068ed500b2222c0124005801a02d4026400180220034003862b000a24c40cd865d00024c12008c011006a17cc0be800302b6292c01340118be605f4001800b02b60074012400d82fa00c403380650019003e003803d032e18ac029400d801a149c00780330a61003e4a5800f03c2001c02485270ad215d4966801f0d7a012c7aa400f8a4e011c0a78063001e15d4733801100be396a007c6ad2a0a072c840400d800e01740068047002a15cc00792a91c121e8438a874d0042069418a809b003200fc0014021a6d6008200cc4b11649003e033801919d24dac011400d800e12c4024800f00a200ec0064015800e12c42bc855900ce252c02e8047029e) (q (ReplayFast.packedGroup 1 0x340008ab5000e55040bf8e01155a00dc273802f164900060338041000e003c0058003001a18ac0008011000a17845ca8da9021623440674011801a) (ReplayFast.packedGroup 0 0x480330006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30948 : (runProg 6 (evenMask 217) (s30948,get4 s30948 0) p30948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h107 h110 h112 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5024 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z6031,Z1826,Z1826⟩,⟨Z2700,(R Z7009 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4223,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1100 u30 30),(R (R Z5255 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),Z6518,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7250 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4590 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z5530,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2244,Z6761,Z2244,Z2244⟩,⟨Z3439,Z7581,Z3439,Z3439⟩⟩,⟨⟨Z620,(R Z4860 u76 76),Z620,Z620⟩,⟨(R u91 Z1591 91),(R (R Z5729 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2515 57),Z6871,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z7755 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4003 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5071 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1852,Z6142,Z1852,Z1852⟩,⟨(R u62 Z2780 62),Z7051,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z269,(R (R (R Z4303 u56 56) u90 90) u120 120),Z269,Z269⟩,⟨Z1121,(R (R Z5300 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2030,(R Z6602 u98 98),Z2030,Z2030⟩,⟨(R u126 Z3206 126),(R Z7312 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2280 112),Z6801,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1646 80),(R Z5764 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2585,Z6894,Z2585,Z2585⟩,⟨Z3715,(R Z7808 u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4054,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R Z5151 u84 84),Z973,Z973⟩,⟨Z1893,Z6359,Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z7128 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4412 u56 56) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6690,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,(R Z7491 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z461,(R (R Z4766 u76 76) u84 84),Z461,Z461⟩,⟨(R Z1471 u30 30),(R (R Z5640 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2339,Z6817,Z2339,Z2339⟩,⟨Z3551,(R Z7660 u98 98),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),(R Z4941 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R (R Z5812 u107 107) u117 117),Z1723,Z1723⟩,⟨Z2635,Z6920,Z2635,Z2635⟩,⟨Z3763,Z7828,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5198 u90 90),Z1049,Z1049⟩,⟨Z1935,Z6430,Z1935,Z1935⟩,⟨(R u121 Z2963 121),Z7154,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4520 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1196,Z1196⟩,⟨Z2161,Z6736,Z2161,Z2161⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩,⟨⟨(R Z517 u27 27),(R Z4821 u76 76),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u126 Z1541 126),(R (R Z5695 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6843 u28 28),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3611,Z7713,Z3611,Z3611⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R (R Z4999 u56 56) u120 120),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1794,Z5974,Z1794,Z1794⟩,⟨Z2666,(R Z6974 u98 98),Z2666,Z2666⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,Z5030,Z864,Z864⟩,⟨Z1830,Z6059,Z1830,Z1830⟩,⟨(R (R Z2715 u84 84) u120 120),Z7018,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z194,(R (R Z4243 u56 56) u120 120),Z194,Z194⟩,⟨Z1105,Z5263,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z6542 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u123 123) u128 128),(R Z7265 u98 98),(R (R Z3119 u123 123) u128 128),(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5538 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2251,Z6768,Z2251,Z2251⟩,⟨Z3446,Z7586,Z3446,Z3446⟩⟩,⟨⟨Z631,(R Z4866 u76 76),Z631,Z631⟩,⟨(R u127 (R u91 Z1597 91) 127),(R (R Z5744 u56 56) u120 120),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u121 Z2535 121),Z6878,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,(R Z7761 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4010 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z5111 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1862,Z6178,Z1862,Z1862⟩,⟨(R u62 Z2792 62),Z7083,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z288,Z4376,Z288,Z288⟩,⟨Z1126,(R Z5308 u117 117),Z1126,Z1126⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6618 u98 98),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7335 u98 98),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4724 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5573 u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2295,Z6805,Z2295,Z2295⟩,⟨Z3519,Z7622,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4912 u84 84) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1663 1),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z6898,Z2599,Z2599⟩,⟨Z3729,(R Z7813 u98 98),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R (R Z5159 u84 84) u107 107),Z980,Z980⟩,⟨Z1898,Z6374,Z1898,Z1898⟩,⟨(R u57 Z2942 57),(R Z7132 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4460 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z5365 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6710,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z7497,Z3353,Z3353⟩⟩,⟨⟨Z484,(R Z4774 u76 76),Z484,Z484⟩,⟨Z1484,Z5655,Z1484,Z1484⟩,⟨(R (R Z2346 u110 110) u125 125),Z6823,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3568,Z7672,Z3568,Z3568⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1732,(R (R Z5829 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2645,Z6926,Z2645,Z2645⟩,⟨Z3780,Z7846,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5206 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,Z6446,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7165,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4544 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2186 u98 98),Z6741,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3412,(R Z7529 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4839 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1553,Z1553⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z6856 u98 98),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3619,(R (R Z7741 u28 28) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),Z5006,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5990 u28 28),Z1814,Z1814⟩,⟨Z2674,Z6978,Z2674,Z2674⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3939 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R (R Z5044 u56 56) u120 120),Z875,Z875⟩,⟨Z1834,Z6094,Z1834,Z1834⟩,⟨Z2735,Z7025,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,Z5269,Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R Z6555 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7270 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4639 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5543,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2258,Z6774,Z2258,Z2258⟩,⟨Z3452,(R Z7591 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z646,(R (R Z4874 u76 76) u107 107),Z646,Z646⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5750 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6885,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,(R Z7769 u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4019 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R (R Z5135 u56 56) u84 84) u120 120),Z940,Z940⟩,⟨(R Z1866 u98 98),(R Z6202 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7096,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z292,(R Z4385 u107 107),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 Z2067 112),Z6638,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7339,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z440,(R (R Z4742 u76 76) u107 107),Z440,Z440⟩,⟨(R (R u91 Z1393 91) u123 123),Z5590,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2316,Z6809,Z2316,Z2316⟩,⟨Z3527,(R Z7633 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u80 Z690 80),(R Z4921 u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1700 65),(R Z5791 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u98 98),Z6905,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3737,Z7820,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4112 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R (R Z5180 u56 56) u84 84) u120 120),Z989,Z989⟩,⟨(R Z1921 u117 117),Z6394,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),(R Z7136 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4480 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5371 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),Z6719,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3372,Z7507,Z3372,Z3372⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4785 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1495 u125 125),Z5666,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2358 62),Z6832,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3591,(R Z7691 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),Z4971,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1738,Z1738⟩,⟨Z2652,Z6953,Z2652,Z2652⟩,Z3800⟩⟩,⟨⟨⟨Z159,Z4200,Z159,Z159⟩,⟨Z1076,Z5233,Z1076,Z1076⟩,⟨(R Z1974 u110 110),Z6482,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7202,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4559,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5413 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2196,Z6751,Z2196,Z2196⟩,⟨Z3420,Z7548,Z3420,Z3420⟩⟩,⟨⟨Z561,(R Z4847 u76 76),Z561,Z561⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5714 u56 56) u120 120),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u112 Z2485 112),(R Z6860 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3635,(R (R Z7746 u28 28) u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z825 1),(R Z5012 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨Z2681,Z6986,Z2681,Z2681⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3978 u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,(R Z5062 u84 84),Z884,Z884⟩,⟨Z1838,Z6118,Z1838,Z1838⟩,⟨Z2744,Z7039,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z6574,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3189 62),Z7281,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4684 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),Z5549,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2266,(R Z6796 u28 28),Z2266,Z2266⟩,⟨Z3498,(R Z7595 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z652,(R (R Z4890 u76 76) u117 117),Z652,Z652⟩,⟨(R u80 Z1638 80),(R (R Z5757 u107 107) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2576,Z6890,Z2576,Z2576⟩,⟨Z3708,(R Z7799 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z958 91),(R (R Z5144 u84 84) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z6226,Z1871,Z1871⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7108 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z296,Z4404,Z296,Z296⟩,⟨(R u7 Z1141 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),Z6666,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,(R Z7370 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z453,(R Z4749 u76 76),Z453,Z453⟩,⟨Z1461,(R (R Z5605 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2321,Z6813,Z2321,Z2321⟩,⟨Z3545,(R Z7645 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨(R Z1706 u98 98),(R (R Z5803 u107 107) u117 117),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2620,Z6912,Z2620,Z2620⟩,⟨Z3753,Z7824,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4148 u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1032,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1032,Z1032⟩,⟨Z1925,(R Z6410 u28 28),Z1925,Z1925⟩,⟨(R u121 Z2952 121),(R Z7147 u98 98),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4504 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5380 u90 90),Z1182,Z1182⟩,⟨Z2151,Z6725,Z2151,Z2151⟩,⟨Z3378,Z7513,Z3378,Z3378⟩⟩,⟨⟨Z497,(R (R Z4797 u76 76) u90 90),Z497,Z497⟩,⟨(R Z1499 u125 125),(R Z5678 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z6837,Z2401,Z2401⟩,⟨Z3596,Z7698,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z751 71),Z4980,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1788,Z1788⟩,⟨(R Z2661 u123 123),(R Z6961 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3806⟩⟩,⟨⟨⟨Z163,Z4214,Z163,Z163⟩,⟨Z1088,(R Z5238 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6498,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z7216,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4579 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5512 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2210,(R Z6756 u98 98),Z2210,Z2210⟩,⟨Z3427,(R Z7568 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z4853 u76 76),Z599,Z599⟩,⟨(R u127 (R u91 Z1586 91) 127),(R (R Z5721 u107 107) u117 117),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6866,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,⟨Z3644,(R Z7751 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5018 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z6022,Z1822,Z1822⟩,⟨(R Z2689 u56 56),(R Z6994 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5025 u107 107) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6034,Z1827,Z1827⟩,⟨Z2706,(R Z7010 u98 98),Z2706,Z2706⟩⟩,⟨⟨(R Z189 u76 76),Z4230,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1101 u30 30),Z5258,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),Z6526,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7252 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4592 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1254 57),(R Z5533 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,Z6765,Z2245,Z2245⟩,⟨Z3441,Z7582,Z3441,Z3441⟩⟩,⟨⟨Z621,(R Z4862 u76 76),Z621,Z621⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5738,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u57 Z2518 57),Z6874,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,(R Z7757 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4004 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,Z6154,Z1853,Z1853⟩,⟨(R u62 Z2781 62),(R Z7058 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,(R (R (R Z4304 u56 56) u90 90) u120 120),Z270,Z270⟩,⟨Z1123,Z5301,Z1123,Z1123⟩,⟨(R Z2052 u48 48),(R Z6606 u98 98),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 Z3208 126),(R Z7322 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1378 91),Z5560,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2282,Z6802,Z2282,Z2282⟩,⟨Z3506,Z7613,Z3506,Z3506⟩⟩,⟨⟨(R Z677 u30 30),(R Z4907 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1649 80),(R (R Z5765 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2586,Z6895,Z2586,Z2586⟩,⟨Z3716,(R Z7809 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4058 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z5153 u84 84) u117 117),Z974,Z974⟩,⟨Z1894,(R Z6362 u28 28),Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R (R Z7129 u28 28) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4452,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5361 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),Z6694,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3337,Z7494,Z3337,Z3337⟩⟩,⟨⟨Z462,(R (R Z4768 u76 76) u90 90),Z462,Z462⟩,⟨(R Z1472 u30 30),(R (R Z5644 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6818,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3563,Z7668,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R Z4942 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1724,Z1724⟩,⟨Z2640,Z6921,Z2640,Z2640⟩,⟨Z3775,Z7834,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R Z5199 u90 90) u107 107),Z1051,Z1051⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7156,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1199,(R (R Z5388 u90 90) u107 107),Z1199,Z1199⟩,⟨Z2162,Z6737,Z2162,Z2162⟩,⟨Z3386,Z7518,Z3386,Z3386⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u126 Z1542 126),Z5696,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2427 u63 63),(R Z6844 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3613,Z7714,Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),Z5002,(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1797,Z5978,Z1797,Z1797⟩,⟨Z2668,Z6975,Z2668,Z2668⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z866,Z5031,Z866,Z866⟩,⟨Z1831,(R Z6062 u28 28),Z1831,Z1831⟩,⟨(R (R Z2717 u84 84) u120 120),Z7020,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4244 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z5264 u117 117),Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z6546 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z7266 u98 98),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R (R Z5539 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,(R Z6769 u28 28),Z2252,Z2252⟩,⟨Z3447,(R Z7588 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z632,(R (R Z4870 u76 76) u107 107),Z632,Z632⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5745,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R u121 Z2541 121),Z6879,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R Z7764 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4014 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1863,Z6182,Z1863,Z1863⟩,⟨(R u126 Z2815 126),Z7084,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z289,Z4379,Z289,Z289⟩,⟨Z1127,(R (R Z5310 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2057,(R Z6622 u98 98),Z2057,Z2057⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7336,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4734 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2297,Z6806,Z2297,Z2297⟩,⟨Z3521,Z7623,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z681 80),(R Z4913 u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1666 1),(R Z5784 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u98 98),Z6899,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3732,(R Z7815 u98 98),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R (R Z5161 u84 84) u107 107) u117 117),Z982,Z982⟩,⟨Z1899,Z6378,Z1899,Z1899⟩,⟨(R u57 Z2943 57),(R Z7133 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4471,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),(R Z5367 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z7499,Z3355,Z3355⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4775 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1485,(R (R Z5660 u56 56) u120 120),Z1485,Z1485⟩,⟨(R Z2347 u125 125),Z6826,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3569,Z7683,Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4950 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1734,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1734,Z1734⟩,⟨Z2646,Z6928,Z2646,Z2646⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1073 u117 117),Z5222,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1966,Z6450,Z1966,Z1966⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7168,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4548,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5406 u90 90),Z1210,Z1210⟩,⟨(R (R Z2187 u98 98) u110 110),Z6743,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3413,(R Z7539 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z548,(R (R Z4840 u76 76) u107 107),Z548,Z548⟩,⟨Z1556,(R (R Z5705 u56 56) u120 120),Z1556,Z1556⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z6857 u98 98),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3620,(R (R Z7742 u28 28) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R Z5008 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),Z5994,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2675,Z6979,Z2675,Z2675⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3962 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R (R (R Z5051 u56 56) u117 117) u120 120),Z877,Z877⟩,⟨Z1835,Z6098,Z1835,Z1835⟩,⟨Z2740,Z7026,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4278 u90 90) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z5273 u117 117),Z1112,Z1112⟩,⟨(R u71 Z2013 71),(R Z6562 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7273,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4640 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1312 u28 28),Z5545,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2262,Z6793,Z2262,Z2262⟩,⟨Z3454,(R Z7592 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z647,(R Z4877 u76 76),Z647,Z647⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5753 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,⟨Z3691,Z7778,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4020 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R Z5136 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1867 u98 98),Z6206,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2825,(R Z7097 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z293,Z4391,Z293,Z293⟩,⟨(R u7 Z1135 7),(R Z5332 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,Z6642,Z2069,Z2069⟩,⟨Z3317,(R Z7355 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z443,(R Z4743 u76 76),Z443,Z443⟩,⟨(R u91 Z1427 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2318,(R Z6810 u98 98),Z2318,Z2318⟩,⟨Z3528,Z7639,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z692 80),Z4924,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1701 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u98 98),Z6906,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3738,Z7821,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z996 u28 28),(R Z5181 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1922 u117 117),Z6398,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),Z7141,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4483,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z6721 u28 28),Z2136,Z2136⟩,⟨Z3373,Z7508,Z3373,Z3373⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1496 u125 125),(R (R Z5669 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2365 62),Z6833,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3593,(R Z7692 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z746 71),Z4973,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R (R Z5860 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2655,Z6954,Z2655,Z2655⟩,Z3801⟩⟩,⟨⟨⟨Z160,Z4208,Z160,Z160⟩,⟨Z1077,Z5235,Z1077,Z1077⟩,⟨(R (R Z1975 u98 98) u110 110),Z6486,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z3020 57),Z7203,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4567,Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2198,Z6752,Z2198,Z2198⟩,⟨Z3422,Z7550,Z3422,Z3422⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4849 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u91 Z1580 91),(R Z5717 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u112 (R u80 Z2487 80) 112),(R Z6861 u98 98),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3637,(R Z7748 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z827 1),Z5013,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,Z6010,Z1819,Z1819⟩,⟨Z2682,Z6988,Z2682,Z2682⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3980 u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,(R Z5063 u84 84),Z887,Z887⟩,⟨Z1849,Z6126,Z1849,Z1849⟩,⟨Z2745,Z7040,Z2745,Z2745⟩⟩,⟨⟨Z247,(R Z4296 u90 90),Z247,Z247⟩,⟨Z1116,(R Z5283 u107 107),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z6582,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),Z7285,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1370 91),(R Z5551 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2267 u48 48),(R Z6798 u98 98),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3500,(R Z7596 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R (R Z4891 u56 56) u76 76) u120 120),Z657,Z657⟩,⟨(R u80 Z1640 80),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2579,(R Z6891 u28 28),Z2579,Z2579⟩,⟨Z3710,(R Z7800 u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z961 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1873,Z6350,Z1873,Z1873⟩,⟨(R u127 Z2868 127),Z7114,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z297,(R Z4407 u117 117),Z297,Z297⟩,⟨(R u7 Z1143 7),(R Z5338 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6674,Z2083,Z2083⟩,⟨Z3322,Z7379,Z3322,Z3322⟩⟩,⟨⟨Z454,(R (R Z4751 u76 76) u84 84),Z454,Z454⟩,⟨Z1464,(R (R Z5614 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2332,Z6814,Z2332,Z2332⟩,⟨Z3546,(R Z7646 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R Z4928 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1715,Z1715⟩,⟨Z2623,Z6915,Z2623,Z2623⟩,⟨Z3754,Z7825,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z88,(R Z4151 u84 84),Z88,Z88⟩,⟨Z1044,(R Z5194 u90 90),Z1044,Z1044⟩,⟨Z1928,Z6414,Z1928,Z1928⟩,⟨(R u121 Z2953 121),(R Z7148 u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4508,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,(R (R Z5382 u90 90) u107 107),Z1184,Z1184⟩,⟨Z2157,Z6726,Z2157,Z2157⟩,⟨Z3380,(R Z7514 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z500,(R Z4816 u76 76),Z500,Z500⟩,⟨(R u126 Z1530 126),(R Z5683 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2422 u48 48) u63 63),(R (R Z6840 u28 28) u98 98),(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,⟨Z3608,(R Z7705 u98 98),Z3608,Z3608⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),Z4981,(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1789,Z5954,Z1789,Z1789⟩,⟨(R Z2663 u123 123),Z6964,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3821⟩⟩,⟨⟨⟨Z164,Z4215,Z164,Z164⟩,⟨Z1089,(R Z5243 u117 117),Z1089,Z1089⟩,⟨(R u7 Z1984 7),(R Z6502 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3079,(R Z7217 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z340 7),Z4582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5517 u117 117),Z1235,Z1235⟩,⟨Z2212,Z6757,Z2212,Z2212⟩,⟨Z3428,Z7571,Z3428,Z3428⟩⟩,⟨⟨Z603,(R (R Z4855 u76 76) u117 117),Z603,Z603⟩,⟨(R u127 Z1588 127),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2507,Z6867,Z2507,Z2507⟩,⟨Z3645,(R Z7752 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z6026,Z1823,Z1823⟩,⟨Z2690,(R Z6995 u28 28),Z2690,Z2690⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6050,Z1828,Z1828⟩,⟨(R Z2713 u120 120),Z7016,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4240 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),Z5260,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),Z6530,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3117,(R Z7253 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z363 71),(R Z4598 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5534,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2246,Z6766,Z2246,Z2246⟩,⟨Z3443,Z7583,Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z4864 u76 76) u117 117),Z625,Z625⟩,⟨(R u127 Z1594 127),(R Z5739 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2521 57),Z6875,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,(R Z7759 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4007 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R (R Z5086 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1854,Z6158,Z1854,Z1854⟩,⟨(R u62 Z2789 62),Z7064,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z272,(R Z4306 u90 90),Z272,Z272⟩,⟨Z1124,(R (R Z5304 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z2053 u56 56),(R Z6610 u98 98),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7325,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1379 91),(R Z5562 u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2285 112),Z6803,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3508,Z7614,Z3508,Z3508⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4910 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1654 u128 128),(R (R Z5776 u56 56) u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2590,Z6896,Z2590,Z2590⟩,⟨Z3722,(R Z7810 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4059 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R (R (R Z5154 u56 56) u84 84) u120 120),Z976,Z976⟩,⟨Z1895,Z6366,Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z7130 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4458 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5363 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),Z6698,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨Z464,(R Z4771 u76 76),Z464,Z464⟩,⟨Z1475,(R (R Z5650 u56 56) u120 120),Z1475,Z1475⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6821 u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3564,Z7669,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4943 u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5824 u117 117),Z1726,Z1726⟩,⟨Z2642,(R Z6924 u98 98),Z2642,Z2642⟩,⟨Z3776,Z7840,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z5204 u90 90) u117 117),Z1054,Z1054⟩,⟨Z1953,Z6438,Z1953,Z1953⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7158,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4540 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,(R (R Z5393 u90 90) u117 117),Z1203,Z1203⟩,⟨Z2166,(R Z6738 u28 28),Z2166,Z2166⟩,⟨Z3388,Z7520,Z3388,Z3388⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1546 126),(R (R Z5699 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u112 Z2429 112),(R Z6845 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3615,Z7723,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5003 u107 107),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1803,Z5982,Z1803,Z1803⟩,⟨Z2669,Z6976,Z2669,Z2669⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z869,(R Z5032 u117 117),Z869,Z869⟩,⟨Z1832,Z6066,Z1832,Z1832⟩,⟨(R (R Z2718 u84 84) u120 120),Z7022,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4268 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R (R Z5265 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u71 Z2007 71),(R Z6550 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3121 u123 123),(R Z7267 u98 98),(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z5540,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R Z6771 u98 98),Z2256,Z2256⟩,⟨Z3449,(R (R Z7589 u28 28) u98 98),Z3449,Z3449⟩⟩,⟨⟨Z635,(R (R (R Z4872 u76 76) u107 107) u117 117),Z635,Z635⟩,⟨Z1606,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6883,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z7766 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4016 u76 76) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5113 u84 84),Z917,Z917⟩,⟨Z1864,Z6190,Z1864,Z1864⟩,⟨(R u126 Z2816 126),(R Z7085 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,Z4380,Z290,Z290⟩,⟨Z1128,(R Z5329 u90 90),Z1128,Z1128⟩,⟨(R u112 Z2058 112),(R Z6626 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7337,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4737 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5582 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2304,Z6807,Z2304,Z2304⟩,⟨Z3522,Z7628,Z3522,Z3522⟩⟩,⟨⟨Z684,(R (R Z4917 u84 84) u117 117),Z684,Z684⟩,⟨(R u1 Z1672 1),(R (R Z5786 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,Z6900,Z2608,Z2608⟩,⟨Z3733,Z7818,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z983,Z983⟩,⟨Z1919,Z6386,Z1919,Z1919⟩,⟨(R u57 Z2944 57),(R Z7134 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4472,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6717,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7500,Z3357,Z3357⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1487,Z5661,Z1487,Z1487⟩,⟨(R u62 Z2354 62),(R Z6829 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3570,(R (R Z7689 u28 28) u98 98),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4968,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1735,(R (R Z5835 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2649,Z6931,Z2649,Z2649⟩,Z3786⟩⟩,⟨⟨⟨Z141,(R Z4184 u84 84),Z141,Z141⟩,⟨(R Z1074 u117 117),Z5229,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6462 u98 98),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7170,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4554 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1222,Z1222⟩,⟨(R (R Z2188 u98 98) u110 110),Z6744,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3415,(R Z7542 u98 98),Z3415,Z3415⟩⟩,⟨⟨Z550,(R Z4841 u76 76),Z550,Z550⟩,⟨(R Z1574 u27 27),Z5709,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u127 Z2441 127),(R Z6858 u98 98),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3632,(R (R Z7743 u28 28) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5009 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1816 u107 107),(R Z5998 u98 98),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2676,Z6980,Z2676,Z2676⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3974 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R (R Z5054 u56 56) u120 120),Z879,Z879⟩,⟨Z1836,Z6102,Z1836,Z1836⟩,⟨Z2741,Z7032,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4279 u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R (R Z5274 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R Z6566 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3181 62),Z7274,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5547 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2263 u48 48),Z6794,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3458,(R Z7593 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z649,(R (R Z4879 u76 76) u117 117),Z649,Z649⟩,⟨(R u80 Z1635 80),(R Z5755 u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2564,Z6888,Z2564,Z2564⟩,⟨Z3696,Z7792,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4027 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u27 27),(R Z5138 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1868 u98 98),Z6214,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2847 u56 56) u63 63),Z7103,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z294,Z4392,Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5334 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 Z2071 112),Z6646,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3318,(R Z7357 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z446,(R (R Z4747 u76 76) u117 117),Z446,Z446⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5598,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2319,Z6811,Z2319,Z2319⟩,⟨Z3530,Z7641,Z3530,Z3530⟩⟩,⟨⟨Z695,Z4925,Z695,Z695⟩,⟨(R u65 Z1703 65),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6909 u98 98),Z2613,Z2613⟩,⟨Z3739,Z7822,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨(R Z1923 u117 117),Z6402,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2948 57),(R Z7145 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4491,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5374 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2147,(R Z6723 u98 98),Z2147,Z2147⟩,⟨Z3375,Z7510,Z3375,Z3375⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4791 u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),Z5670,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2367 62),Z6834,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3594,(R Z7693 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4976 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1773,Z1773⟩,⟨Z2658,Z6955,Z2658,Z2658⟩,Z3803⟩⟩,⟨⟨⟨Z161,Z4211,Z161,Z161⟩,⟨Z1079,Z5236,Z1079,Z1079⟩,⟨(R (R Z1976 u98 98) u110 110),Z6490,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u57 Z3021 57),Z7204,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4575 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),Z5510,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2207,Z6753,Z2207,Z2207⟩,⟨Z3424,Z7557,Z3424,Z3424⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4850 u76 76) u107 107),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u127 Z1583 127),(R Z5719 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6864,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3641,(R Z7749 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),Z5015,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z6014,Z1820,Z1820⟩,⟨Z2686,Z6990,Z2686,Z2686⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z5067 u84 84),Z897,Z897⟩,⟨Z1850,(R Z6130 u28 28),Z1850,Z1850⟩,⟨Z2772,(R Z7043 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z267,(R (R (R Z4301 u56 56) u90 90) u120 120),Z267,Z267⟩,⟨Z1118,(R (R Z5289 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6586,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7307,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4699 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1372 91),(R Z5553 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2268 u48 48),Z6799,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3501,(R Z7605 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R (R Z4895 u56 56) u76 76) u120 120),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1643,(R Z5759 u107 107),Z1643,Z1643⟩,⟨Z2581,Z6892,Z2581,Z2581⟩,⟨Z3712,(R Z7801 u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5146 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,Z6354,Z1876,Z1876⟩,⟨(R u127 Z2869 127),(R Z7118 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z298,(R Z4408 u117 117),Z298,Z298⟩,⟨(R u7 Z1145 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6682,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7393,Z3326,Z3326⟩⟩,⟨⟨Z456,(R (R (R Z4752 u76 76) u84 84) u90 90),Z456,Z456⟩,⟨(R Z1469 u30 30),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2334,Z6815,Z2334,Z2334⟩,⟨Z3547,(R Z7648 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),Z4929,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1718,Z1718⟩,⟨Z2632,Z6918,Z2632,Z2632⟩,⟨Z3756,Z7826,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5195 u90 90),Z1046,Z1046⟩,⟨Z1929,(R Z6418 u98 98),Z1929,Z1929⟩,⟨(R u121 Z2961 121),(R Z7150 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4515,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R (R Z5384 u90 90) u107 107),Z1187,Z1187⟩,⟨Z2159,Z6734,Z2159,Z2159⟩,⟨Z3382,Z7515,Z3382,Z3382⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4817 u76 76) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1535 126),(R (R Z5684 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2423 u48 48),(R Z6841 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3609,(R Z7707 u98 98),Z3609,Z3609⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),Z4991,(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1790,Z5958,Z1790,Z1790⟩,⟨(R Z2664 u123 123),Z6965,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3823⟩⟩,⟨⟨⟨Z165,(R Z4218 u107 107),Z165,Z165⟩,⟨(R Z1097 u30 30),(R (R Z5244 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),Z6506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3092 u64 64),Z7220,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4584,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5521,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z6759,Z2213,Z2213⟩,⟨Z3430,Z7577,Z3430,Z3430⟩⟩,⟨⟨Z609,(R (R (R Z4856 u56 56) u76 76) u120 120),Z609,Z609⟩,⟨(R u127 Z1589 127),Z5726,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2509 57),Z6868,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R Z7753 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R Z5021 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z6029,Z1824,Z1824⟩,⟨Z2694,(R Z6996 u28 28),Z2694,Z2694⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5027 u107 107),Z859,Z859⟩,⟨Z1829,Z6058,Z1829,Z1829⟩,⟨(R (R Z2714 u84 84) u120 120),Z7017,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4242 u56 56) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1103,Z5262,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R (R Z6538 u28 28) u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u123 123) u128 128),(R Z7255 u28 28),(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4600 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5536,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2250,Z6767,Z2250,Z2250⟩,⟨Z3445,Z7584,Z3445,Z3445⟩⟩,⟨⟨Z628,(R (R (R Z4865 u56 56) u76 76) u120 120),Z628,Z628⟩,⟨(R u127 Z1595 127),(R (R Z5740 u56 56) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2522 57),Z6876,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3665,(R Z7760 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4008 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5106 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1861,Z6162,Z1861,Z1861⟩,⟨(R u62 Z2790 62),Z7082,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z287,(R Z4308 u90 90),Z287,Z287⟩,⟨Z1125,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1125,Z1125⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6614 u98 98),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u127 Z3257 127),(R Z7333 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4723 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1384 91),(R (R Z5563 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6804,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3517,Z7617,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z679 80),(R Z4911 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨Z2593,Z6897,Z2593,Z2593⟩,⟨Z3725,(R Z7812 u98 98),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4067,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z977,(R (R Z5157 u84 84) u107 107),Z977,Z977⟩,⟨Z1897,(R Z6370 u98 98),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z7131 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4459 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6702,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7496,Z3352,Z3352⟩⟩,⟨⟨Z473,(R Z4772 u76 76),Z473,Z473⟩,⟨Z1476,(R Z5654 u107 107),Z1476,Z1476⟩,⟨(R (R Z2345 u110 110) u125 125),Z6822,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3566,Z7671,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4944 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1729,(R (R Z5825 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2643,Z6925,Z2643,Z2643⟩,⟨Z3778,Z7844,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1070,Z1070⟩,⟨Z1954,Z6442,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7163,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4543 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6740 u98 98),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3390,(R Z7527 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u91 Z531 91),(R Z4838 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1547 u90 90),Z5700,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z6846 u28 28),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3616,Z7728,Z3616,Z3616⟩⟩,⟨⟨Z811,Z5004,Z811,Z811⟩,⟨(R Z1813 u107 107),Z5986,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2670,Z6977,Z2670,Z2670⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z871,(R (R Z5033 u56 56) u120 120),Z871,Z871⟩,⟨Z1833,Z6074,Z1833,Z1833⟩,⟨Z2729,Z7023,Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6554 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7268 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4614 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5542 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2257,Z6773,Z2257,Z2257⟩,⟨Z3451,(R Z7590 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z644,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5748 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7768 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4017 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1865 u98 98),(R Z6194 u28 28),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u126 Z2818 126),Z7091,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,Z4383,Z291,Z291⟩,⟨Z1129,(R Z5330 u90 90),Z1129,Z1129⟩,⟨(R u112 Z2061 112),Z6634,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7338,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z436,(R Z4741 u76 76),Z436,Z436⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5584 u56 56) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,⟨Z3524,Z7632,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1698 65),(R Z5790 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u98 98),Z6903,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3735,Z7819,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4111 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R (R Z5169 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨(R Z1920 u117 117),Z6390,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),(R Z7135 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4475,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z7501,Z3359,Z3359⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4782 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R Z5663 u107 107),Z1490,Z1490⟩,⟨(R u62 Z2356 62),(R Z6831 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3589,(R Z7690 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),Z4969,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R (R Z5854 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2651,Z6948,Z2651,Z2651⟩,Z3799⟩⟩,⟨⟨⟨Z158,Z4199,Z158,Z158⟩,⟨(R Z1075 u117 117),(R (R Z5232 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1972 u98 98) u110 110),Z6466,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7176,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4555 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2194,Z6750,Z2194,Z2194⟩,⟨Z3417,Z7547,Z3417,Z3417⟩⟩,⟨⟨Z555,(R (R (R Z4846 u56 56) u76 76) u120 120),Z555,Z555⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5713 u117 117),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u127 Z2443 127),(R Z6859 u98 98),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3633,(R (R Z7744 u28 28) u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z6002,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2680,(R Z6982 u28 28),Z2680,Z2680⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3975 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5059 u84 84),Z882,Z882⟩,⟨Z1837,Z6114,Z1837,Z1837⟩,⟨Z2743,Z7034,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5275,Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z6570 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3182 62),Z7278,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4683 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2264 u48 48),Z6795,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3491,(R Z7594 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z651,(R (R (R Z4880 u56 56) u76 76) u120 120),Z651,Z651⟩,⟨Z1637,(R Z5756 u107 107),Z1637,Z1637⟩,⟨Z2573,Z6889,Z2573,Z2573⟩,⟨Z3707,(R Z7798 u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4035 u76 76) u117 117),Z35,Z35⟩,⟨(R u91 Z954 91),(R (R Z5139 u84 84) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1870 u98 98),Z6218,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2848 u56 56),Z7107,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z295,Z4399,Z295,Z295⟩,⟨(R u7 Z1139 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2074 112),Z6650,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3319,(R Z7360 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z452,(R (R (R Z4748 u56 56) u76 76) u120 120),Z452,Z452⟩,⟨Z1447,(R Z5604 u117 117),Z1447,Z1447⟩,⟨Z2320,Z6812,Z2320,Z2320⟩,⟨Z3531,(R (R Z7644 u28 28) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R Z703 u110 110),Z4926,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),(R Z5802 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6911,Z2619,Z2619⟩,⟨Z3741,Z7823,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4128 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1030,Z1030⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨(R u121 Z2951 121),(R Z7146 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4502 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2149,Z6724,Z2149,Z2149⟩,⟨Z3376,(R Z7512 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z493,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z493,Z493⟩,⟨(R Z1498 u125 125),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2368 62),Z6835,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3595,(R Z7695 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z749 71),Z4977,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,(R (R Z5866 u56 56) u120 120),Z1787,Z1787⟩,⟨(R Z2660 u123 123),Z6957,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3805⟩⟩,⟨⟨⟨Z162,Z4212,Z162,Z162⟩,⟨Z1082,Z5237,Z1082,Z1082⟩,⟨Z1977,(R Z6494 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7207 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4578 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5511,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2209,(R Z6754 u28 28),Z2209,Z2209⟩,⟨Z3425,Z7566,Z3425,Z3425⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4851 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u91 Z1584 91),(R Z5720 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6865,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3642,(R Z7750 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R Z5017 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,Z6018,Z1821,Z1821⟩,⟨(R Z2687 u56 56),(R (R Z6993 u28 28) u98 98),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3986 u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R (R (R Z5070 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1851,(R Z6138 u98 98),Z1851,Z1851⟩,⟨(R u62 Z2777 62),Z7046,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z268,(R (R (R Z4302 u56 56) u90 90) u120 120),Z268,Z268⟩,⟨Z1119,(R Z5299 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z6594,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),Z7309,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4700 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1373 91),(R (R Z5555 u107 107) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 Z2279 112),Z6800,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3503,(R Z7608 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),Z5762,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2582,(R Z6893 u98 98),Z2582,Z2582⟩,⟨Z3713,(R Z7806 u98 98),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z5149 u84 84),Z971,Z971⟩,⟨Z1879,Z6358,Z1879,Z1879⟩,⟨(R (R Z2874 u117 117) u120 120),Z7124,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4411 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5352 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6686,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,Z7490,Z3328,Z3328⟩⟩,⟨⟨Z459,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z459,Z459⟩,⟨(R Z1470 u30 30),(R (R Z5629 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2336,Z6816,Z2336,Z2336⟩,⟨Z3550,(R Z7650 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4934 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1720,Z1720⟩,⟨Z2634,Z6919,Z2634,Z2634⟩,⟨Z3757,Z7827,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5197 u90 90),Z1047,Z1047⟩,⟨Z1931,Z6422,Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z7153,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4518 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z5385 u90 90) u107 107),Z1193,Z1193⟩,⟨Z2160,Z6735,Z2160,Z2160⟩,⟨Z3384,Z7516,Z3384,Z3384⟩⟩,⟨⟨Z515,(R Z4818 u76 76),Z515,Z515⟩,⟨(R u126 Z1536 126),Z5693,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6842 u28 28),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3610,(R Z7708 u98 98),Z3610,Z3610⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),Z4994,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1791,Z5962,Z1791,Z1791⟩,⟨(R Z2665 u123 123),(R Z6972 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3824⟩⟩,⟨⟨⟨Z166,(R Z4219 u107 107),Z166,Z166⟩,⟨(R Z1098 u30 30),(R Z5249 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),Z6514,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7227,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4589 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),(R (R Z5529 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z6760,Z2242,Z2242⟩,⟨Z3437,(R Z7578 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z615,(R (R Z4859 u76 76) u107 107),Z615,Z615⟩,⟨(R u91 Z1590 91),(R Z5728 u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2512 57),Z6869,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7754 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R Z5023 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨Z2695,(R Z6999 u28 28),Z2695,Z2695⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30948 ok30948)
