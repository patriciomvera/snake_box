import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s11364 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 1679557) (lf 3457359) (lf 1161964990027153412)) (node (lf 12215050386) (lf 1728659) (lf 112162668904506) (lf 12215050386)) (node (lf 94569074278532) (lf 13134568226422340206660) (lf 126458870415456) (lf 94569074278532)) (node (lf 1396149973036711958) (lf 16712130791) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 145136608681988) (lf 15638143185) (lf 3375473) (lf 145136608681988)) (node (lf 18143888187405) (lf 52233044189211) (lf 102265050841116) (lf 18143888187405)) (node (lf 12550758563) (lf 7047274597) (lf 8486484153190006341676) (lf 12550758563)) (node (lf 105015911276715) (lf 17181802684) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 1433745) (lf 100344827939109294114947140) (lf 3219847) (lf 1433745)) (node (lf 2080595991) (lf 6510338139) (lf 8043600157037493141532) (lf 2080595991)) (node (lf 16040468655) (lf 893029) (lf 1044936278686892054) (lf 16040468655)) (node (lf 4362592303) (lf 3227913) (lf 4362592303) (lf 4362592303))) (node (node (lf 5570224147) (lf 16040845519) (lf 1490998) (lf 5570224147)) (node (lf 123708011454621) (lf 141302345375905) (lf 102266795671606) (lf 123708011454621)) (node (lf 1466419) (lf 16040911023) (lf 1044953873154637912) (lf 1466419)) (node (lf 7121298999747529801888) (lf 3391797) (lf 7121298999747529801888) (lf 7121298999747529801888)))) (node (node (node (lf 1335443) (lf 15369609413) (lf 3391835) (lf 1335443)) (node (lf 102814874558611) (lf 14497235140) (lf 119860458373196) (lf 102814874558611)) (node (lf 1324114368627269666) (lf 1062977070778040484) (lf 8264961094718503436332) (lf 1324114368627269666)) (node (lf 9076653869361651925158) (lf 2039929) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 42334217805837) (lf 43435877294147) (lf 3482023) (lf 42334217805837)) (node (lf 86322065875085) (lf 122610245001371) (lf 123155772080156) (lf 86322065875085)) (node (lf 11068532859376786292748) (lf 15638257893) (lf 8043645207327418089526) (lf 11068532859376786292748)) (node (lf 855787295844155546) (lf 25636356158) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 1695919) (lf 1062963875027697860) (lf 3441021) (lf 1695919)) (node (lf 12819095707) (lf 778319) (lf 8412553052910864777244) (lf 12819095707)) (node (lf 12819226791) (lf 7315693613) (lf 8191291205416773091360) (lf 12819226791)) (node (lf 106115691405471) (lf 3162391) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 10403111059) (lf 6510223437) (lf 1785946) (lf 10403111059)) (node (lf 2886000675) (lf 1153045214162190496) (lf 123157516910646) (lf 2886000675)) (node (lf 3959873587) (lf 1657385143260479536) (lf 8781695132953935151192) (lf 3959873587)) (node (lf 9445602263833815416992) (lf 3359031) (lf 9445602263833815416992) (lf 9445602263833815416992)))) (node (node (node (lf 2483101701) (lf 5302181955) (lf 3440993) (lf 2483101701)) (node (lf 120409073868947) (lf 6376071191) (lf 123159932829786) (lf 120409073868947)) (node (lf 1400875) (lf 131407277777063) (lf 8043618180232095678508) (lf 1400875)) (node (lf 136902151184567) (lf 206716307046488) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 112710479093893) (lf 13893214411) (lf 3375481) (lf 112710479093893)) (node (lf 846764701413228684) (lf 120410617757850) (lf 7084324429206577840156) (lf 846764701413228684)) (node (lf 8707709976289488486540) (lf 15906463915) (lf 8412724223781565628506) (lf 8707709976289488486540)) (node (lf 12685107357) (lf 141303889002688) (lf 12685107357) (lf 12685107357))) (node (node (lf 3288604689) (lf 7449862223) (lf 3359103) (lf 3288604689)) (node (lf 8191210140627843104918) (lf 123160269373598) (lf 8412697168098940895260) (lf 8191210140627843104918)) (node (lf 4362477615) (lf 1941677) (lf 1044936279760633894) (lf 4362477615)) (node (lf 35738356162593) (lf 3195179) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1220629) (lf 15101206733) (lf 2031736) (lf 1220629)) (node (lf 15235113123) (lf 1876195) (lf 112163071557696) (lf 15235113123)) (node (lf 12550824099) (lf 203416228479026) (lf 12550824099) (lf 12550824099)) (node (lf 13624729795) (lf 3522875) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 13221601413) (lf 14564335815) (lf 3391845) (lf 13221601413)) (node (lf 981886983952621714) (lf 8120967257) (lf 125359358771296) (lf 981886983952621714)) (node (lf 11611234467) (lf 9076843046387410583718) (lf 8486367059599694495788) (lf 11611234467)) (node (lf 1531963) (lf 893021) (lf 1531963) (lf 1531963))) (node (node (lf 918820095555379332) (lf 981897982156300482) (lf 3473785) (lf 918820095555379332)) (node (lf 2214846491) (lf 6510321741) (lf 8412490002516081475612) (lf 2214846491)) (node (lf 7449485359) (lf 130857723248810) (lf 8191291192222633558024) (lf 7449485359)) (node (lf 1564735) (lf 3449251) (lf 1564735) (lf 1564735))) (node (node (lf 11879587985) (lf 16040730831) (lf 1277980) (lf 11879587985)) (node (lf 10625612834976808796176) (lf 1843297) (lf 105564659515436) (lf 10625612834976808796176)) (node (lf 105564995961004) (lf 909415) (lf 936853188446388286) (lf 105564995961004)) (node (lf 106115691421857) (lf 3440941) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 85771907383428) (lf 745555) (lf 123156845821996) (lf 85771907383428)) (node (lf 6778298403) (lf 1859779) (lf 125358016593996) (lf 6778298403)) (node (lf 20669825044) (lf 1859795) (lf 20669825044) (lf 20669825044)) (node (lf 1613893) (lf 3522881) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1204357) (lf 13758931077) (lf 3359063) (lf 1204357)) (node (lf 100066162565266) (lf 14698569923) (lf 123157785346106) (lf 100066162565266)) (node (lf 125355869642914) (lf 13134568226422340206628) (lf 6863008545114027376684) (lf 125355869642914)) (node (lf 101717107957927) (lf 16712130743) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 145136608681988) (lf 972891882010476680) (lf 3408241) (lf 145136608681988)) (node (lf 51129505521685) (lf 12765570287955625001034) (lf 105563585773596) (lf 51129505521685)) (node (lf 837765199746654370) (lf 66527500755045) (lf 8486511174787770613804) (lf 837765199746654370)) (node (lf 105015911211163) (lf 7449862207) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 1695889) (lf 100344827939109294114947084) (lf 3375485) (lf 1695889)) (node (lf 6375596055) (lf 6510338139) (lf 8412535038512355262492) (lf 6375596055)) (node (lf 11745452199) (lf 893005) (lf 8191291199919214952470) (lf 11745452199)) (node (lf 4228341815) (lf 3211535) (lf 4228341815) (lf 4228341815))) (node (node (lf 3422773267) (lf 1712209) (lf 1523770) (lf 3422773267)) (node (lf 2617548835) (lf 1153045214564909264) (lf 105565330604086) (lf 2617548835)) (node (lf 450611) (lf 131407076245678) (lf 1044957171689521246) (lf 450611)) (node (lf 9445602264933595545760) (lf 3424565) (lf 9445602264933595545760) (lf 9445602264933595545760)))) (node (node (node (lf 1597603) (lf 13758931077) (lf 3490139) (lf 1597603)) (node (lf 120407060603027) (lf 14497235092) (lf 125358016593996) (lf 120407060603027)) (node (lf 127005875298467) (lf 1062975421309026468) (lf 8412535047308448284716) (lf 127005875298467)) (node (lf 9076653869361651925142) (lf 206716307046488) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 95118293082253) (lf 50033081294923) (lf 3359091) (lf 95118293082253)) (node (lf 88521223348365) (lf 122060489244874) (lf 125354795368476) (lf 88521223348365)) (node (lf 11068532859376786243596) (lf 16712016103) (lf 8412580088802280210486) (lf 11068532859376786243596)) (node (lf 846779546229620890) (lf 17249018081) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 113261375897744) (lf 1062963875027697804) (lf 3473789) (lf 113261375897744)) (node (lf 14966579355) (lf 123710025195727) (lf 7527136358968959959068) (lf 14966579355)) (node (lf 16040452263) (lf 7315497005) (lf 972878685588357156) (lf 16040452263)) (node (lf 864796144030826654) (lf 3277079) (lf 864796144030826654) (lf 864796144030826654))) (node (node (lf 12013723795) (lf 5436448785) (lf 1835104) (lf 12013723795)) (node (lf 11476967587) (lf 1859683) (lf 105565599039546) (lf 11476967587)) (node (lf 12550856883) (lf 1657384043480219696) (lf 12550856883) (lf 12550856883)) (node (lf 13624713411) (lf 3408183) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 9463472261) (lf 13893165251) (lf 3490145) (lf 9463472261)) (node (lf 837756402579759250) (lf 1540282755513466950) (lf 125358956118106) (lf 837756402579759250)) (node (lf 1342097980676988962) (lf 9076870068535266394310) (lf 8264979109117012951084) (lf 1342097980676988962)) (node (lf 12886417590) (lf 1153058410315186392) (lf 12886417590) (lf 12886417590))) (node (node (lf 112711552835717) (lf 13758980291) (lf 3408249) (lf 112711552835717)) (node (lf 846763051944411276) (lf 6510321755) (lf 7527046286976412385308) (lf 846763051944411276)) (node (lf 8707709974640019669132) (lf 16040681643) (lf 8486511200076538052698) (lf 8707709974640019669132)) (node (lf 12953559213) (lf 3195139) (lf 12953559213) (lf 12953559213))) (node (node (lf 9731940489) (lf 100949364644900102929465414) (lf 3383707) (lf 9731940489)) (node (lf 1318945) (lf 1008928926708908190) (lf 8486484144393913319452) (lf 1318945)) (node (lf 4362477613) (lf 15906676941) (lf 855785096081817648) (lf 4362477613)) (node (lf 175926223028272) (lf 3244331) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 1946329107) (lf 14027432081) (lf 102266124582956) (lf 1946329107)) (node (lf 8338730055520019054755) (lf 1892579) (lf 125357211287616) (lf 8338730055520019054755)) (node (lf 12550824083) (lf 2023651) (lf 12550824083) (lf 12550824083)) (node (lf 14161633475) (lf 3408193) (lf 14161633475) (lf 14161633475)))) (node (node (node (lf 11074183301) (lf 15638077639) (lf 3424613) (lf 11074183301)) (node (lf 1286173) (lf 1843417) (lf 136354475212896) (lf 1286173)) (node (lf 12550774955) (lf 9076870068535266164902) (lf 8043699245025388494892) (lf 12550774955)) (node (lf 1414164371814629418) (lf 25502253148) (lf 1414164371814629418) (lf 1414164371814629418))) (node (node (lf 918828891648401540) (lf 1679437) (lf 3506553) (lf 918828891648401540)) (node (lf 2214846487) (lf 6510321693) (lf 8486276978811053899804) (lf 2214846487)) (node (lf 3154468903) (lf 130857723052202) (lf 8560289124092278980616) (lf 3154468903)) (node (lf 35738356244535) (lf 3482023) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 14027202705) (lf 13893198023) (lf 119857237147676) (lf 14027202705)) (node (lf 10625756950164884652048) (lf 53332690051105) (lf 112161729380396) (lf 10625756950164884652048)) (node (lf 97318457409680) (lf 909391) (lf 972881985465417790) (lf 97318457409680)) (node (lf 141300197744801) (lf 3457325) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 1252030385236402194) (lf 680003) (lf 105565330604086) (lf 1252030385236402194)) (node (lf 3020201989) (lf 1859747) (lf 126457528238156) (lf 3020201989)) (node (lf 1499191) (lf 1859763) (lf 1499191) (lf 1499191)) (node (lf 55530505150469) (lf 3547567) (lf 55530505150469) (lf 55530505150469))))) (node (node (node (node (lf 1335429) (lf 1876165) (lf 3490135) (lf 1335429)) (node (lf 1269787) (lf 14564352149) (lf 112163071557696) (lf 1269787)) (node (lf 125355399856260) (lf 13134568224772871192612) (lf 7084369473998944649260) (lf 125355399856260)) (node (lf 105015777091751) (lf 16577781943) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 9664798852) (lf 1044953874766004360) (lf 3441009) (lf 9664798852)) (node (lf 51129505521677) (lf 12765570287955625000986) (lf 112160655638556) (lf 51129505521677)) (node (lf 1417261) (lf 8121032807) (lf 8043618185729653817398) (lf 1417261)) (node (lf 855787295844221098) (lf 25636487262) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 1433759) (lf 100344827939109294114897932) (lf 3391869) (lf 1433759)) (node (lf 10805829787) (lf 794719) (lf 7084387479601361141788) (lf 10805829787)) (node (lf 12819226795) (lf 892973) (lf 8560289131788860375062) (lf 12819226795)) (node (lf 106115691405495) (lf 3260687) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 10134659219) (lf 5436465229) (lf 1572928) (lf 10134659219)) (node (lf 2885984291) (lf 1013431976446263456) (lf 112162400469046) (lf 2885984291)) (node (lf 483379) (lf 7449747505) (lf 8560262132181328658494) (lf 483379)) (node (lf 9445602264933595480224) (lf 3473717) (lf 9445602264933595480224) (lf 9445602264933595480224)))) (node (node (node (lf 106663500726404) (lf 15369543813) (lf 3318163) (lf 106663500726404)) (node (lf 120409073885339) (lf 14094467220) (lf 126457528238156) (lf 120409073885339)) (node (lf 126455515504802) (lf 1892455) (lf 8486322023603420708908) (lf 126455515504802)) (node (lf 9076653869361651826838) (lf 25233924200) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 112710479126669) (lf 50032947060803) (lf 3391859) (lf 112710479126669)) (node (lf 103914386137229) (lf 122060489244826) (lf 6715389547731715719196) (lf 103914386137229)) (node (lf 97318390292621) (lf 16712016101) (lf 8412580091001303466042) (lf 97318390292621)) (node (lf 12953559227) (lf 17249018049) (lf 12953559227) (lf 12953559227))) (node (node (lf 2214731785) (lf 1062962225558880396) (lf 3506557) (lf 2214731785)) (node (lf 12819095703) (lf 123710025195679) (lf 8486367050803601473564) (lf 12819095703)) (node (lf 16040583343) (lf 1941733) (lf 1044936279626416164) (lf 16040583343)) (node (lf 860289795624386718) (lf 3244321) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 14161207443) (lf 6510223377) (lf 1867876) (lf 14161207443)) (node (lf 11476983971) (lf 6913040483) (lf 112162668904506) (lf 11476983971)) (node (lf 12282388643) (lf 811059) (lf 12282388643) (lf 12282388643)) (node (lf 14161584323) (lf 3359035) (lf 14161584323) (lf 14161584323)))) (node (node (node (lf 10000375941) (lf 15503777987) (lf 3514795) (lf 10000375941)) (node (lf 981871590655615122) (lf 1540282755513466902) (lf 126458467762266) (lf 981871590655615122)) (node (lf 1342104577880973346) (lf 9076870068535266394278) (lf 8486340038001930223660) (lf 1342104577880973346)) (node (lf 16644513974) (lf 1153058410315055288) (lf 16644513974) (lf 16644513974))) (node (node (lf 112711552966797) (lf 14698520779) (lf 3424633) (lf 112711552966797)) (node (lf 846764701413179532) (lf 6241869901) (lf 8043555121041219354652) (lf 846764701413179532)) (node (lf 8707709976289488437388) (lf 15235375275) (lf 9150593986731289870426) (lf 8707709976289488437388)) (node (lf 12953559197) (lf 3227907) (lf 12953559197) (lf 12953559197))) (node (node (lf 11879456909) (lf 14027448523) (lf 3408255) (lf 11879456909)) (node (lf 35736342732817) (lf 123160269275294) (lf 8412724189696705167388) (lf 35736342732817)) (node (lf 106114751783085) (lf 15906480301) (lf 972878686393663536) (lf 106114751783085)) (node (lf 175926223028256) (lf 3309867) (lf 175926223028256) (lf 175926223028256))) (node (node (lf 10537312403) (lf 1008921229322190992) (lf 105564659515436) (lf 10537312403)) (node (lf 1351717) (lf 15504007363) (lf 119860458373196) (lf 1351717)) (node (lf 20669939748) (lf 2023635) (lf 20669939748) (lf 20669939748)) (node (lf 15235375299) (lf 3440961) (lf 15235375299) (lf 15235375299)))) (node (node (node (lf 13221666949) (lf 15638143175) (lf 3457381) (lf 13221666949)) (node (lf 18143888236565) (lf 16711950553) (lf 126459138850916) (lf 18143888236565)) (node (lf 11745452195) (lf 9076870067985174806694) (lf 8412634126500250615852) (lf 11745452195)) (node (lf 1414164371814629402) (lf 2105581) (lf 1414164371814629402) (lf 1414164371814629402))) (node (node (lf 1216014783430770704) (lf 44535388921925) (lf 3539321) (lf 1216014783430770704)) (node (lf 4228128799) (lf 6241755165) (lf 6863008536317934354460) (lf 4228128799)) (node (lf 11879702699) (lf 129757540335786) (lf 8560289130689348747284) (lf 11879702699)) (node (lf 4362592315) (lf 3383707) (lf 4362592315) (lf 4362592315))) (node (node (lf 1543675923) (lf 14966972619) (lf 125354795368476) (lf 1543675923)) (node (lf 106113677910173) (lf 12986944728738600517712) (lf 123156845821996) (lf 106113677910173)) (node (lf 105564995960976) (lf 909359) (lf 1044939579503476798) (lf 105564995960976)) (node (lf 141300197695665) (lf 3522861) (lf 141300197695665) (lf 141300197695665))) (node (node (lf 100066162565266) (lf 1794259) (lf 112162400469046) (lf 100066162565266)) (node (lf 6778363941) (lf 1876069) (lf 123159932829786) (lf 6778363941)) (node (lf 34638307581975) (lf 1728691) (lf 34638307581975) (lf 34638307581975)) (node (lf 1614019) (lf 3391821) (lf 1614019) (lf 1614019))))) (node (node (node (node (lf 1597573) (lf 1613957) (lf 3359067) (lf 1597573)) (node (lf 102815008792731) (lf 14161584277) (lf 125357211287616) (lf 102815008792731)) (node (lf 125355869642884) (lf 1062977070778040516) (lf 8043600165833586163756) (lf 125355869642884)) (node (lf 7010591510958326464662) (lf 136356019617974) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 1155085) (lf 1663051) (lf 3457393) (lf 1155085)) (node (lf 51129237020685) (lf 12765561280206010400794) (lf 119857237147676) (lf 51129237020685)) (node (lf 11068532859376786292772) (lf 8121032805) (lf 8412553067204515938358) (lf 11068532859376786292772)) (node (lf 855787295844221082) (lf 25636487230) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 1695903) (lf 114912724082829) (lf 3416479) (lf 1695903)) (node (lf 10671579287) (lf 778331) (lf 7527109337371195686940) (lf 10671579287)) (node (lf 16040452267) (lf 7315693645) (lf 972878685319921696) (lf 16040452267)) (node (lf 106115691405487) (lf 3293455) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 10403094675) (lf 6510223439) (lf 1671244) (lf 10403094675)) (node (lf 3422855203) (lf 1153045214564909216) (lf 119858981978166) (lf 3422855203)) (node (lf 417811) (lf 1657385143260479568) (lf 8560289168072744091736) (lf 417811)) (node (lf 9445602264933327044768) (lf 3522869) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 1089541) (lf 1630279) (lf 3408225) (lf 1089541)) (node (lf 120409073901723) (lf 14497120404) (lf 136353133035596) (lf 120409073901723)) (node (lf 126456052433063) (lf 131407277777095) (lf 7084387488397454164012) (lf 126456052433063)) (node (lf 9076653868811560468630) (lf 25233924184) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 95118293049477) (lf 120410416455883) (lf 3252619) (lf 95118293049477)) (node (lf 846764701413228692) (lf 122060489179290) (lf 6862963500321660567580) (lf 846764701413228692)) (node (lf 8707709976289488486564) (lf 136355080093924) (lf 8412724216084984234060) (lf 8707709976289488486564)) (node (lf 12685107373) (lf 17248821441) (lf 12685107373) (lf 12685107373))) (node (node (lf 3288473609) (lf 1062963875027648652) (lf 3539325) (lf 3288473609)) (node (lf 14966841503) (lf 123160269373646) (lf 8412634117704157593628) (lf 14966841503)) (node (lf 1450033) (lf 1941709) (lf 8560289139485441769508) (lf 1450033)) (node (lf 1581121) (lf 3309863) (lf 1581121) (lf 1581121))) (node (node (lf 14161240211) (lf 14027448525) (lf 1884262) (lf 14161240211)) (node (lf 12013887651) (lf 15504023779) (lf 123157785346106) (lf 12013887651)) (node (lf 12282388627) (lf 679987) (lf 12282388627) (lf 12282388627)) (node (lf 15235326147) (lf 3391803) (lf 15235326147) (lf 15235326147)))) (node (node (node (lf 11074117765) (lf 126457663250626) (lf 3375461) (lf 11074117765)) (node (lf 981886983952629915) (lf 1777753) (lf 136354072559706) (lf 981886983952629915)) (node (lf 11745468587) (lf 8781695141208057757862) (lf 8265006130714777223212) (lf 11745468587)) (node (lf 136352328261814) (lf 1121531562716496056) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 774704907479523460) (lf 14698504387) (lf 3449251) (lf 774704907479523460)) (node (lf 1302559) (lf 6241869853) (lf 8264916049926136627228) (lf 1302559)) (node (lf 3288719399) (lf 130857723248842) (lf 972878683709308936) (lf 3288719399)) (node (lf 12684992669) (lf 3318163) (lf 12684992669) (lf 12684992669))) (node (node (lf 14026940557) (lf 14966989007) (lf 3441023) (lf 14026940557)) (node (lf 53330676293661) (lf 122610177917086) (lf 8486511165991677591580) (lf 53330676293661)) (node (lf 106114751766673) (lf 1957999) (lf 8560289146082511536176) (lf 106114751766673)) (node (lf 175926222913568) (lf 3391789) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 10537312389) (lf 1728595) (lf 119858310889516) (lf 10537312389)) (node (lf 3020202019) (lf 15504007331) (lf 123158993305676) (lf 3020202019)) (node (lf 20669939732) (lf 2023603) (lf 20669939732) (lf 20669939732)) (node (lf 8338874188302428700867) (lf 3473729) (lf 8338874188302428700867) (lf 8338874188302428700867)))) (node (node (node (lf 13221798021) (lf 15637979273) (lf 3285391) (lf 13221798021)) (node (lf 51129237069845) (lf 2040025) (lf 94568469331996) (lf 51129237069845)) (node (lf 12550791339) (lf 1908841) (lf 8265123224305089069100) (lf 12550791339)) (node (lf 1414162721943142426) (lf 2105533) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 1302673) (lf 51132727140365) (lf 3187075) (lf 1302673)) (node (lf 6375612447) (lf 1826911) (lf 7084369465202851627036) (lf 6375612447)) (node (lf 12819243183) (lf 130857051963562) (lf 972878684648833046) (lf 12819243183)) (node (lf 4362592311) (lf 3178761) (lf 4362592311) (lf 4362592311))) (node (node (lf 1812127763) (lf 16040714443) (lf 1409068) (lf 1812127763)) (node (lf 106113677893777) (lf 12986944728738600452128) (lf 125355869110316) (lf 106113677893777)) (node (lf 105564995944592) (lf 16040911055) (lf 1071961177267748926) (lf 105564995944592)) (node (lf 141300197695649) (lf 3375413) (lf 141300197695649) (lf 141300197695649))) (node (node (lf 10604437650) (lf 1728707) (lf 105565599039546) (lf 10604437650)) (node (lf 6778298373) (lf 57731139018789) (lf 125359358771296) (lf 6778298373)) (node (lf 1396149973036711974) (lf 135255098540210) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 13758931139) (lf 3490125) (lf 13758931139) (lf 13758931139))))))
set_option maxRecDepth 524288 in
private def p11364 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ac24941cb808e072a105c20b0b7919060d985dc8c5b06ec316463f810a067a31ec009013118ee038817684e709cc025463987560e822cac1bd071a16540a6462b887e16aa22bc62b08ad18de19383688beb0bb419083410be918d60ab81348c6706f40a64631803e093a317c203049d18b62d8838e8c5710d41c643a786b20e9a314c0f502f1189e219838c8c0b0d041cd404d827a0572011c04d00451016191840484bb0d4430240c781960972034c069018d17ce19085f28b8706fc1d4457d869a170a0a1c1430af9189604682ae8c4709840a3804a85bb09a416e462180e205e20c4c16b0311187e14d85d68c3b002400181048c370d04180433f867e0ce202dc05b00b20b92049c0cb0125168617b800c855316841d2425d84ba0aa41694619869e0be411983368957127c07e84aa8c0b046c09745bf803200da202c2ed0c0a0e3209bc34106cd038e07181368527054c0eb40db852610142df402381b6008a30bc3590c2b06fc1d3459b871a166c0bb410381d2040a2f1c5e307190c6e21f822a862f0c6c1b983168c2708d419b461186aa00d4127460f837a0ea2306c3e102e9182e1ac83a48bc306dc2f04137826e040a079c37906fa03ca063c0c700fd18260d883a083eb07d41bf41eb83d600740064607841a006c18545e9835a17a2302c43308320c0220fc3af083d180e14f85968bfb08d412642ef85de17f2300c2b305860a8a098c1b706aa00d409845ff837e0752212c14f06d1100e20a8424852b100c14a45fd86520c1a1e7c2ed079d0f961ab83a6845b10741f2422b82c605da01ec22b045a00f22fdc1c30aed0e5e1cb85a68bf310cc1f085a68bef10041dd83668beb100420e830081e30d0c22240ed828603b408640ef81de03c41bf45f38682177a2f8c1530b0d17be1dd8438867f0cfc1a782388bdb0d3c19c45eb818e01a4041415f837204440d2415982be01040ac43f58b260fd22f4c1c502d606922f3c1c30bcb0e3c2f1c5750751178601a80b4839b04fc0e645df85da0c0a2eec3ad0741024e03380928bb7080414745d986f20c1a2ebc27d0511175614e83e284eb015c13a45d388020eec1b545d182c60f9c0ba45cf86da0c022e6c29b0515172e13e828c8b93081414745c782c606fc0c045c58236162a2e1c2f1066d170611a82aa8b7f10ec1c7424384d20d0c12145bd80ee0a322ddc27d055516e604682ad84fa0ab22d8c5b103a904a60a981288b6f06bc1d045ad82360ce22d2c1ad074116762d6838a89c3046c0d2419f82ca067a229c5ad071d05160a281a30b49113e0018100889b1644025444b80360412224c2f3066d111e1aa824c886f024c04b806f0555056e01f815a87b70bec1ed442f80b60572215c34f067910a617883068783072402540cd84c2033206dc3c101b505360b2819a819b05341b1407d819a01f220dc34f074107be1cd83f903a907b60f781ed06fd0dde0a681ca831b111420982dc830f061c1bb818c848309a41204415886e106a1fec44708550fee22383fc87af111c1eb4001885e00021fcc3fb07f10fc61fd83f087cf0fec1f343dd87f60f72209c4150825102e20a840a880b105420243ff882a0ffa129c42904a51076214841c86e3114c1b8439b889e0e6a222c44d073510ae222839a8803112c1cd43b588920e6a1b8c42b06e1094e200825280030ed40004021809a008206cc3810b39008606c802087b70be400641e788520f6a0f0c1e7073e0782216c03f00860b5a1dbc013076d042625e81bf0989040e0818108881b111c2168370877f06f427043b38022008201ec001007a0efc1d943d5881a0f522dac0eb02010f0e1e1803c81b30f0406c42a5856609e416082a48b6706f40e943ef888e0fba2d8c43507e916be1c685ad873610cc223844481030824185406580ca0202204c447081110d621b8434878f0f1c01e45ab82ca05da2d4c2c50751169e0b281748b4b03240e645a3864615ea2bfc16903860672220c25900950f4613082d2878b014c1e243cd822600f41df83d087830f3421783c087db114c1f6443f8b360e321e7c371073615fc21543cb88820f421e2c013006d017e02f83c48793095402543c5807a0f141e5807a877f11041e143b780a6009203ec06500f9041e1e4843f077d040e1e7803d076e0f1a002c103000a041a213c015006d0eee1dd84268b4315d41c54451800e002c08043bd88a20ef4221c4430735167e10282888b2306d42c8459d853e0cac1c945958b2a0fb22cdc43307c3111c1f0459984fa165e1008288877310d41dc83f503a5103e0a781d287c709f414542df87360b7c1f1844487d3114c1f443e3888e103a1cbc39b072e0f8a2cac4530861100e22984028b2710dc1f1459181be00b4058435386a60824124458f853a0eac1c94421874a0d9c2288453084110461c582dd086a10dc208458d837e05fa2c5c1af0355107e0d983a08797107c1e545898736106c1cbc43708910b861c0839685a30b841d042cf85a2011c16745878736074c222844707e516161aa8583836e0e822c0c1b50741101e151839b080e15fe22984428afb03b4091457b871a0c0c2198419888e10622bcc01d016915de1c683a70aeb10c42b9c45308a115c603780948adf09fc140800c8adb0d140a9836a8ad70acc1608279054509061a182b90481049e0a98345024d) (ReplayFast.packedGroup 6 0xd3c11a805706760bcc06640978b8214641bc8096818b098416a4097846a015c12d82ae80ff0f6c1bf407b818a02d2027c04f00f501660d18096809b0164026406b80d601fa036c20500d90a8e15f82e6847b08f415141e1832a07822ecc1f90c3516b60db803506aa04d21bbc2ed06420c020d4c11b0b8a06a41bd816b019e0ddc2d64437866e0cf40a38436865b0cb4102829f0bb20e4a2cfc375053e167a2a9c56f051914be2a9865c8277162c12f85ac82270ae429740e981d204ec089467380861a1231cc35105f6046419c4615835a06922bac38f0aea18522dfc24b0b7e092231ac34709b516a61a184428ab302142ac43cf86820f3a2afc13d085d0dae134836a8ab319cc0ea455386c21122084c109037a070c25f419d837606721b2c5590aa60d942af45698682122a2b2c09d0ac914d60e185a886d30d141b444218682108224bc1b50c690b9e1d782e685ef0bdc31c424784aa091a214c34d0851113e0d8856884870a6424b40418572090a00ec079003a175a015c1a3007e0104227853500ce00aa17ac07700ea0bd2156c19d010a0ab2343c29f0b311a1601f82d486cf0d0c1b34295852a0e2a333c0710ccd1a0e1ac85768d030d142d745b786aa16da33fc40503f20c8c219836f0861197619e8337028e0d8a2f2c3590805107615f82ac80db0d3403643e5857e182a181c401073610741f3830286db0d2407e841907c20c0e1b6830285b70bac1f28338817706f4229838f0bca10f416d83f90ac9024e13e823501260a32011c0bb004516961d785a48c970d443204613869e184a005c00b0246051c30c464786a2046c0d7813286cf09a41b3414b8296192a31dc271049d14ce16285328be30e0c212c0690315100e1a0832105da0d9c2018300820704ec08142ef869a0bba148c18105220ea2097c3510a8204bc1ab84248b170d4408d833c80af08d42154037873a09241268057006d15561aa855483cb06d40f243b386c6097c19e430b836200c42b44107869e112203dc07b020e0eca036c2f1061501ae035806c8a5b01040218362805706dc01580b48a57162c29581c30a59162e0df81bd0a4d0c1e18385050386143a279c1af0b1603240d240d788d6119406b845889b3136427945c985361722266c3450be10e9e15d8646835706b40d44167874e1332096c1af025a04fc0d580c90095024600680910c7500e608d81af04ba04cc02a803880e7059c03981768c6f0d0431b449b84620922247c49b04d2123a312c231066d10fe21f864c86db0db40ba455d868215ea173c0e105cd154608d85e88a830d44179833882fb15442a0817d0ab9024e15880930555146611a86248613032c1844411874e14621d2c3490cb90b0e16183a480770b042084013802600ea33ec01d0511066e0e1816903351086190842086e30dc41b5463986c2047419c443781de048a12dc0c9034610da010c0bb004106760b4819c842f06dc1a8863883e3096c0f8821684f709ec000467b846a0ac2087c14b021d18361a2860c8bbb0d3c2ee46798ade0a2213ac2bd0b5d091e123827483b70d3c30441d983b607641d046738ce60fca2f7c27d0bdd19de0d881a68ceb089c19b467387de05922f7c201051905960b2819c86e317bc1c6436f87c205941b7837089c306bc27045fd8b5a046c26b45ad86a216b2177c20505dd111e01a844684bb06bc12e4157869e17f20aac15702aa012a31ec2b5076904de1ab81368b6316c41c64635805618d2029c33902860c7201dc0530075138e1c2856f09c516d613e82810131031606280988ad30034044863a831b0b140c6414182ca05022b3c39f016914d631e81228613033c0d34307837e06f42814141837a067209ec13d02820ce200fc2f10612159c00f8306889f032404c40098012113a0f9c1f30471052616382c50a6904360a4810c8acb06f40ea44eb870a138e2b2837e877f13ac1df84e280db01b41bf456785e20cf42da83088acb05b433943a38ad215941d185668ce705bc00644eb837e070c27544e789ce0b0c27446718ade003403a828a8ab70afc22b4555806a092a0e8c55b0aaa07442a34491858a0b1c24845f98bf20e3222bc45707490f060e383c08cdf0d4420f466d864e06fc2bb465d81fa15ea2d0c1bf03a51056069865c85eb0bd42d04295852a10c2139c4150b2605e40ba807106da09cc146466b89ee0ad427e4669806202d2333c085015d0c161fe83f3052509ce0fc830484df09bc1394665858a182a0c2c18503490da60a9836884af058c0bf422f84ae08bc124466382e20692330c07f030d1766144839d0bb118ee0d3817182e205cc00642dd85720b72210c35908410dbe13b836f0c75197e038862885530b1414c82a88c7718ec146465d87fa0fcc0eb460d81fa0c9c2bdc38d0af610cc1b6860c8cb706fc2d4462f806218ba253c2b3094d1966023809489af0dec0d244d58572135a071c05101c5133e26a82b90576133a297c2bd0951135629782bd09a9195e13e801f00360a321dcc3b9071919561a483fc89b303f426c46438c860e2a0afc16102bd194e16283a48b470bb42d1465182c60dc2207c1b9081d193e07e864d82c605d20fac1f303e917462e8839a8c97097c0254649835a05ac0e281a68c8f035c0f74645837e07ba191c323071916262c483028c8710cc204856a8b7b)) (q (ReplayFast.packedGroup 6 0x452014c3f509bd000609a82bd025a0d0c22984430002058c0df80b4800301b4003801906860af422983fd07d611541f9839b07e20ed42c98565027601cc1ee84010006142c014815306c21334094812b017a03540e080e5022a03ec1e983cb00020f0c114821104ca0d6c1648252827714ac2938163052104d6096813500da006422e4135803201b426181630686114c0df80b5088504b6003806d0032121a071c4310ae610cc1f784c902820dc43078085083a134205ac57307d20a4202fc433087a0f841f783f90ac901660b5809c80370ff41f9401980320d041fa80b480330fd41a0801900060a6c02c4019800e0fd400d8019090a0e3421e83f908660fbc1f0856509d900661fa838d086215cc2198419000e132c02f800306a2131c0ae80190c350276270840f04b9006e04e801b068e0fd409a82bd056a0e94071840502d6000c25a84bb070a174a071c3f5074a0ad415e82b903f2000c25a861f096d006e1fa834701c604b409a82bd056a04ec32081ab02fe067400d41ab89a606762ca81bd022215dc1ab854082ff04ec1fa827d0b9a01c4315415d8b2a06f40bf413b857a128209ac34707ea16ba096c3f504e9038e00383f50259027619380e309ca001c27884a5071a10cc1f7809d074a0c6c26d8003033a13b204ec0e309ca001c278838d08660fbc252806d06720c6c001809d09d9038e19380e3057a1162096c4a3057a038e1a385ae818710fc0b1866d0b8e16840df85c30b1a0d6c06180e30b61033617683b0818305ac2ba4097874a11e202fc3a5096501661c684330832016429983e280b30e342d7843306da146a02ac2f9076501062cf832c8073033404b402f8182017a015c02b00b1009e02a812c800f0fd4003401983f20dba003c01903ca001c1c68439077610cc1fd83e1086205740d98039068204ec01384ed0b5619042d784fb00e213d4128820709c9009e1a8836b05720d9c134814f06ae04d431c8027005e0104122856f044e07e419b828d00ea0f6a09dc01900720d040f2838d08660f8421a843109ee13bc2d5864105b601c428084fd04a2081c2744039807201b4245403980720ae426f403983ca01b427f4019800e05741a8825d0c8e125c01781ab078204ec1bd83db01121712003c06d03ca0d2c26785690b5d000e08d803900320ac400180070b96097c1bd84f30b890d2e1a080b484bf162c09d8238816b02d42d741ab823608340d582a304be17720f2c66f02bb05741fa83a509b601b40f283f5074a0d2c26e41e587ea127c19c81e4893f0e9426d8275874a0d1c13a849e83cb0fd40f245d385e615d20aec3f500da05742e9806d0672079614d81e482bb01b41fa833902b9174e27f84f906970ae41a5415d88ba16ba02dc15d085a016a0c7c16b031e069a2dfc3570ce9062e035818a89af135c146413f81c20ebc0da813e8a5b0ae42e944df868616ba00cc0390032191a12cc2350c26197429682590b7d0616076818486970e342d784330696195431a434b89be0d2c27c421f843e093a2cdc59b08e1179e13484668b9f08c402544f389e6025227ac4f50cd516ce14c848288f30a6423c459b853211aa27ac2b3057213d210ac31f085100de10a80368b0717140548646856300e400a8646830f061c0d3400b87b6002c006426184c21972141c2f30bda050c18a42378bd602ba10ac1f50019072e0468283046e0ac2024c0490395084e17c800b80160eca0fbc1f70426085432e431782860c5a091c34f0856048c19b4569868615a228ec0470cb90ece119842a86730d141a183410a3907a61ed814683c70d3c0a3418780d2061a0e6c34f0499051e1d983388247051c091415b87b60ce209fc1e903c6073409f815a8a37146c15e82b50969146e25982b70a3512a625482b709f915960a085650b5514ce2eb807103f2173c2cd419d833a027c1fe43b184f219421bbc3b10b0506ee1d88608813b06ec0ce809d0b6101362d6804d0265032615d859c80770a6401d40598192016213dc34106ed08360d7820c80c3018413d4191832217c201cc3510071007e1a6801e8a630adc2d744d58572114a00ec0670039117622e82bd09150abe1628530811f023c26a82af06fa0c2226ac08f0561044e1638532816b044c27b82bb0949006e15e84d4802f005c00d80b4877b0ae41de86528b030ebc2c043f587ea0b5618f8205085108be11782d483fb07f43384531858e14c22bac27d06fd0bd61bc82f5051513ae33e828a87eb0c9c2364371858e183a1b0c34506090d7e2d383f50b650b6e1a1863c831f01a40c7420784fa0a3410381fd055b0bcc27542a3835e17f20f2c0e1075e0a8c17481b904c607940a7837084a3070c2b983ed07520afc15641e5875e03840f2417f82220b6a0b4c3410b5d040e0e181690aea0e3c3168433086210f42f380bf07de0fa41fc8251033605fc2d9805102050a8e15185e280470d7c1b0804a80230044011464185da19fa19dc357067518de0a7825c8c0f0bac30d45dd810e055203dc07b01650b7e16082de80770acc01d4133836e04ca26bc5b5015d10561da85930c9a08ac07a80710b5a17840a7841486ab074c088814f02610cee0a7863685cf0d54320405385e6014a12dc1b50bb904ce1aa8035026506a60d781a8841b046c26b858a83470834303828c819b03340d1867a819b) (ReplayFast.packedGroup 6 0x10cc1a0802307fa0c341d28391086215cc00580270566144c28b81030a11009e05a8506804710c421983fd074a033415985210c82144200cc31d043a0c52005c3270032080400a802301be037400c800b088e184412a83c902aa045c09840238032080400a80190016178403a81b5008a0e3421c83bb088e08cc00681190c720cec098400b802a008c00c81b505fa002c1a781d9004e0de417c820b0051009e0708026801700641008019002a008c07080df01ba06d417e800b051a17bc1bc828100f600c42a9834f00720924118804b023a056c0a5800501e5002e00c8015004603841c6843301be037403a807701560d3c1ed800b039a055c12782270792047417b815b00560d5c13b805480470e2401183af002a00640ed8195027d008e00a81b5003201140118033069e023c014827f03fe08cc0fb404580ee19a2019c01904020114179801900660e34219834f051a0a3c2e5827706ea011c113805506ae014c10e828280ab102422b836d022a0b1404f8512808f0bcc1a78249067a088410c81430631011600c8201002a06d400c8033015e0214334838d086215cc219840907de0d3c2a984d7051a172c17d804504ee051c088836d019a067c07b85108067006410080190426005403b8075001a0d3c01982f707b601941c684390776008c023837504fa0b3c02a80d10152093c1318137069e014c10d828280ab06d41a785b50162164422680390935011e00c8213002a01dc03a800d069e00cc17b83db00ca0e3421c83bb00460a2403982cf008e0344054824f04c6088410c8137062e17b2023c34f013209bc24d844c80670064109801500ee01d400683db00e2008c1c482fd005609f414282cf00fa0a1c0198045008e0d8c02a407d8c5616ca02ac32f074500ce00c8015036a01d403b83db04260034015834f00460e242da80b10b2200e41248231009604f40f0402b87120e1c1c6843108660d3c21b80ef046a056c1ab845706da020a011c015003206e403e8033003607241798023008616440158055067e0d5c2bb4033837200540da838d08660f841f785e306da00cc162851280fb005400c81b507120e1c03e834f038e01fc33480af028a02240f4407f80ea01dc1ed81e3024206842b7807e80fb06e400a81b5071a1a0c21983ef07c20db4019851480bf01f411b4049826216b4075844a804f0e240ca80df01ba0d3c0da804900be0184011810f065e158c0ec84e7004e05f2011c02300c1023e0da82fb05f20c2c227857905f60be41bd834f0c2a0c2c19a824c81070b140664061869e17b419b811f0b9d017e1a782d307a21892024c2350c26146404780c480730d3c123842b02460cdc08e84408033006400340338b56199c0b2402981f6113a013c5eb010605cc33b401b8b320a6c0394015864e006c01c8015071a0e9421e83f9005210fc18d80f5004e017c1a085af014617fc23a4027835e046c12e864700aa00cc0b886630092009a02fc3a5071a10f41fc843107d215cc06184b0807300a400a801b074a017c01c838d086610f421a83e107f201840498341076a15ec05180f50c6e075a049c17702f2058407a809c80c300a40b482b70a0e039411a827d05560bcc15f80bc8073141401c83410a6214a202fc015074a00a425f84ad0682046c1c6857b00aa10f407a83f90251006e00a8029025a049400d831b071a10f41fc805f00c205042ff4061871a10cc21883e9087e03e407f847f07de058c0e1809f0336095c0c082eb01d2103403083d280bf00541c6843d07f210c41f4857300520424061838d086215cc262813502cd006e09681250c4e04ec049801b017e017c1c640bf8a4a0d04298401b81260fbc00a8109097a130405f85e302ca0d04150801a81271064014827d0126038c0fc8606817f0fbc1f0813b002a042425e81d503a6178c2bb814d0b4e01440a880bf06b603e41e6413b802a11ea096c01500520e342198431087a0f841f7857307d20fe41d28307025a030c09d4141814605a2061c617018504ee2878411026b0bcc04f412d895a14142b285028253191c04e803302e1045628486010a0d03ee0908662802b0c9c00a40cd8a461424066851e81ef0b0c2df8600807308d42c5820d06f200e2039c235069e09f410085bb0cf6032c117401580e600540b4809189520aec253401580520e3421885730866106411a801504fa16ec07182bf05d60ea422b81b906ae0a8c2ec8092802b00a400a82f301a900560148235069e0e3421885730866106412c837905d60be417d85c1057e0ea40dc816907320c040fc8093039a0a340d68015012102f61c684310ae60e94305850c816b147c29a851080e700a41a7841f071a10cc1a083fd005201cc17980bd016a0adc072809f074a11ca072c029074a141c06ac27d01c502d601480b5013e0352071c6130b820d5c2ad40d58c1a12ba04fc38d08660fbc2fd819b06ae04442f64073871a10cc1a083fd00520fbc1f080bd00e6035411583a5013e15fc23940d5874a14343208502817b0d3c2d2407385fa0e9403940b58c1a12b2039c4ad095610fa02cc2c505b900a61938001003303d42ae400180da006427c812d00da0064014800107ea0af41c6843d07f210e41dd843307ae0d0c071819900b212e40a9856d06d20a4c1dc823f04d609941ae80bd025604a41e380f707aa))) (q (q (ReplayFast.packedGroup 6 0x118c0d88017082a003c03c8460802f1194002845f003e005c093815f02e900c60de8397001e007a016c02f08e20014236803108be007c1a4839b07ce00b43278460805b01340164031805e0b9c238402f800a11b4011c3f502d1004e002846d04b611c4011846307ea0e342fc862b086603d40388012805b0e5c231402b865611ba014c31f0b1d00860058459057a00e42cc8466800b010423880050b920b54038838d086601b41f08628800b01042cd847108d601b407a8005005e119a002c471071e10cc1f0862104120014147401d853e0c84176801d07560d6401084690bae07e430d8403082e098c2b983e505c5008615a8279058e108430584550832102411e827a803b08ec1768321068e11ac15c85e7004211a413c82c10bea0b7c00d801d0bee16241e7840703f6014409c840b01ce0a9403180b9007900862eb81f90bc9007615c80f0802309f4008867a803709a4296401980320d2407e81530256006c0bc80a1014e0c1200dc3e707c20e6c1f980a50525006607e834907b20f740f3859307ee05e414980a3073500462ea829d0039002e002829f08e1001614d846b000a081414b802b071610c42b9803108520ca417882a90cca0d5c246861300421252002c02d06820a5c015838b086215cc01886650022006c24682f3000a002c23e865b0909001614b8005070a12142ba80bb02d61202008c29700560e2c218857305520d741ab8665058a00b41a08433081200c414d82cf006a00440bd80290032125201ac2a906ba1224014817b0cb6002c242401985e60a5c0838619069e089c2b58011070a006408584e3006a088431780c908b500d61c285630626060c107837f04ee036a016c29700560e2c218857308661024018848b055219941ab849d020e006c11385bc805700c414b8325064e0b54245849d069e006c1798493071e09e402f400585360a5c1fa8391086610ec1f08413006a001424185a701ea01b4016802a806b0a6c14b83f5072210ec20984310ae600c4332848d005a0bbc0154031852e00be1a184d4805b0a6c17e856908d60a5c26a84668057126402c848a80530a6401d82a5058209e4133826d005e0a52011c00500150086104821500760194131822706a5004e1f781b7006a004c099401788be133423240138166044431f400f83de161c1cd80d3029e0f9c2f0865f0b59003604681a90b71002600480710b560f7c1f083ed07e60d540a64009806a06dc2f080b301a61562002c0130bd204840068551000a0bc40108375001200ac003865702010026002834d05e2002404085e90242003400282f1069a00841ba8551001d00262f48121001a004c00282f1035a0d341d0816b00ae154432480070012005c04a80730a39005e0e281ad02d6005c0ef8186804306b40b58057038a01f4011400580260fd40d6800d0aa20714026832f000a001c1a780210a9a169403d83f506ea0dcc015838d059e10cc2a78419022617cc15740218aa2007e029846c802f005c080400f83460402006c551070a0bcc00983f5001e01fc2f4812102d619240e281ad02f60dfc037801f000a001c1a7810708361694167818f00d2015418881dd03be008404a803f016e0034101824d078a109c248854f0a8a14f42ab853b00ba013a006c00d03da00da010c34f0ade19a401882870499007e2a88385038a06b42be801f0622063a009c04d08e1003e2f481ad06620e84113807f05e60e14324808502d6154402683af06fe09dc007847107ea0e34219840901220a9c00986810a3d004e15382430b3a0d1423b400f8c9205ac179838506fe01bc2f4812103ea003400783af018e047c2a88029066601fc0d6804d039e026c0438061079200b403b806b03be159c00b8013000e052424785490a7200842a1402980fe0bcc1c2816b0c9207140d6803f00860dfc0fa81f30ae200a406f804480ff0bcc1c280c080fb06b403dc16b030a063a03cc1b9009501d61fc83e707e21592039c4510012196411c406784160ab2032c2990c85017e2198431081215cc07b405b88be054c232405781da04340d2405582d610940d3401586fa05b40b784eb0516005403c405381fa117a026c16b038a0644324404b82d61382024c5c10c26015c33d86730196188a015c34f0b8208d4015403988b20adc234402d82d607142f48649010e022433080ed070a0bcc0c5402586ae1122011c1c5031100560fe86788023002c1a7801505fa008c0088297004a06dc01a8027005a0b442f080b1002e019c1ed855f009100b6013834f0aaa012c11a861d020a0f6c08c8131027a016a012c02304e2004414b8023069e005401c8389001600540118011032e0d3c3178159052e0ba4172839f005a08042cb842d04920df401282310446089416b81f1061e033c18483bf06c9012e01886308023008c1a78015002200d4023c2010c750046011834f002a0a6c00880398402176c055863a80230e24005819702b2008c16c834f002a0bf4193856104e20ba41cf8011076e087a008c0050a96151c04d853709b200440e8805f0a7d00ce0e58212805b0d3c11a82cb059a092c016804b0a5e0de41ed808b0cf500ae130833680470c9c00580150712008c1a78376804f00d40db834f009a04cc2d685e10162045c08c842f00ce092c0f5824e804701cc005834f002a025c1c481bb0722) (ReplayFast.packedGroup 4 0x24233800508da005422c802d003a11bc1c08003063e00a41c983ad004600642324003800a11b40048467068e0054016839b005e007c07a84590c96000c232807508c50056002846d0012119c1a3801508e20c9c2d74015800a005400f80f500560a5c236800908ce0d1c00e846f0702005c23285a9088a0ff41f683ff0846006c18f82ff00520e4c235839d0482089c01283bc803706dc002846d068e085c235801b029e04bc12e81110c66118a00bc005002a192c00f401580560a5c002846d0012119c1a3802f063e0c9c190847108de0e0406c82e105ea0e7c1d68397032610041da8463002a079c2c982730aea005c13f825e805f0014236800908ce0d1c181402d805e11c2015c02b000a11b40048467068e114c238402b800a11b40048467003a11bc1c083470656163c23585e70319008e2358459075a035c018400f82f208b4002846d068e0c7c2ef802a801300142368009004611c2004c02d08ca0014236800f08d60eac01a85b708c606f4004845900ea181201ac00f08d60014236845f003e0d242e8830308c20c7c1c1858e801f00b4232800508da003c22c80350033006422f4035805a0b6400780d708b200c6232800508da0d041d38645037206f4230804b08c5003e002846d068200b42328005076a10042c981e70062)) (q (ReplayFast.packedGroup 3 0x119c1a7841b001a002c235400d80020014236846f003a119c000829d000600842ed80ad008d001e000800508da001c237801d08ce002c235829d072a0dd4301400b8002000c15980098d0e11a2003c00100060e041798395053a11ac15c82b308ce11a413e80488003002c238800307320014236800108de0bb42d18323080a03d400f8433086207e4001836f0bae0a24147846300720df42c1400188e20014236832708e2000c1cc800508da0e342bd843901ea007c1dd800908ce000400382b5036e1194234812f001a04442ca8462801300142368003073211c42bd801f01ea0bcc06a80390026009a001c02b052e) (q (ReplayFast.packedGroup 2 0xae4159800908cd00160008003000a002c1c0800708ce0af415c82b508b211ac23482170b1e175400f8071001d001e00580070002000c1a7800d08d6004c0088038802700142c2858103b6007c232805b06be118a006c00100060aec159845908d2161412d803304fa019c0c9400b80020014236846f003a) (ReplayFast.packedGroup 0 0x2000c00283ab08d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11364 : (runProg 5 (evenMask 217) (s11364,get4 s11364 0) p11364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h56 h64 h76 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u26 := (R (R (R (R (R Z4752 u12 12) u20 20) u76 76) u84 84) u90 90)
  have u43 := (R (R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84) u107 107)
  have u63 := (R (R (R (R (R Z4767 u12 12) u20 20) u76 76) u84 84) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s11364 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u106 (R u100 Z1749 100) 106),Z3684,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R u121 (R u106 Z2119 106) 121),(R (R Z4815 u12 12) u76 76),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2581 u58 58),(R (R Z5173 u20 20) u84 84),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 Z3046 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u100 Z1861 100),Z3826,(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z663,Z2299,(R (R Z4907 u20 20) u84 84),Z663⟩,⟨(R u117 Z1067 117),(R u56 Z2667 56),Z5287,(R u117 Z1067 117)⟩,⟨Z1484,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z1484,Z1484⟩⟩,⟨⟨(R u71 Z321 71),Z1945,Z3868,(R u71 Z321 71)⟩,⟨(R u7 Z716 7),(R u43 Z2402 43),Z4958,(R u7 Z716 7)⟩,⟨(R u71 Z1165 71),(R u62 (R u56 Z2783 56) 62),(R Z7255 u28 28),(R u71 Z1165 71)⟩,⟨(R u63 Z1562 63),Z3353,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u1 Z402 1),(R u71 Z2023 71),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R u1 Z402 1)⟩,⟨Z800,Z2500,(R (R Z5088 u20 20) u84 84),Z800⟩,⟨Z1235,(R u117 Z2864 117),(R Z7764 u28 28),Z1235⟩,⟨Z1653,Z3564,Z1653,Z1653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u106 Z1755 106),Z3735,(R u65 Z31 65)⟩,⟨Z631,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z4851 u12 12) u76 76),Z631⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2608 u122 122),Z5215,(R (R Z940 u3 3) u20 20)⟩,⟨Z1389,Z3071,Z1389,Z1389⟩⟩,⟨⟨Z267,Z1872,Z3830,Z267⟩,⟨Z683,Z2336,(R (R Z4914 u20 20) u84 84),Z683⟩,⟨(R Z1100 u30 30),(R u100 Z2695 100),Z5435,(R Z1100 u30 30)⟩,⟨(R Z1497 u125 125),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z1497 u125 125),(R Z1497 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1971 u110 110),Z3876,(R u71 Z332 71)⟩,⟨(R u71 Z745 71),(R u63 (R u43 Z2418 43) 63),Z4973,(R u71 Z745 71)⟩,⟨(R u71 Z1172 71),(R u62 Z2790 62),Z7480,(R u71 Z1172 71)⟩,⟨Z1582,Z3422,Z1582,Z1582⟩⟩,⟨⟨(R u65 Z424 65),(R u56 Z2044 56),(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84),(R u65 Z424 65)⟩,⟨(R u1 Z823 1),(R Z2506 u110 110),(R (R Z5095 u20 20) u84 84),(R u1 Z823 1)⟩,⟨(R u57 Z1248 57),(R (R u56 Z2900 56) u64 64),Z7851,(R u57 Z1248 57)⟩,⟨Z1658,Z3572,Z1658,Z1658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u43 Z1776 43),Z3760,(R u1 Z38 1)⟩,⟨Z644,(R u43 Z2196 43),(R (R Z4876 u12 12) u76 76),Z644⟩,⟨Z1023,Z2646,Z5227,Z1023⟩,⟨Z1427,(R (R (R Z3097 u28 28) u58 58) u64 64),Z1427,Z1427⟩⟩,⟨⟨Z291,(R u117 Z1900 117),Z3858,Z291⟩,⟨(R Z702 u110 110),(R (R Z2346 u110 110) u125 125),Z4924,(R Z702 u110 110)⟩,⟨Z1126,(R u117 Z2755 117),Z5817,Z1126⟩,⟨(R u126 Z1536 126),(R (R Z3315 u120 120) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1997 7),Z3880,(R u7 Z342 7)⟩,⟨Z754,(R (R Z2450 u107 107) u127 127),Z5030,Z754⟩,⟨(R u56 Z1191 56),(R u126 (R u117 Z2807 117) 126),(R Z7595 u28 28),(R u56 Z1191 56)⟩,⟨Z1614,Z3519,Z1614,Z1614⟩⟩,⟨⟨Z440,(R u100 Z2067 100),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),Z440⟩,⟨(R u65 Z856 65),(R u121 (R u117 Z2538 117) 121),(R (R Z5116 u20 20) u84 84),(R u65 Z856 65)⟩,⟨(R u121 Z1279 121),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u65 Z1698 65),Z3596,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u100 Z1849 100),Z3776,(R u65 Z68 65)⟩,⟨(R Z651 u69 69),(R u43 Z2248 43),(R (R Z4883 u12 12) u76 76),(R Z651 u69 69)⟩,⟨(R u117 Z1056 117),Z2663,Z5242,(R u117 Z1056 117)⟩,⟨Z1447,(R u62 Z3191 62),Z1447,Z1447⟩⟩,⟨⟨(R Z295 u69 69),(R Z1919 u69 69),Z3862,(R Z295 u69 69)⟩,⟨(R u7 Z707 7),(R u62 Z2362 62),Z4931,(R u7 Z707 7)⟩,⟨(R u7 Z1139 7),(R (R u117 Z2767 117) u125 125),Z6875,(R u7 Z1139 7)⟩,⟨Z1553,Z3333,Z1553,Z1553⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z2013 71),(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),(R u71 Z368 71)⟩,⟨(R Z779 u12 12),Z2454,(R (R Z5060 u20 20) u84 84),(R Z779 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u63 (R u56 Z2830 56) 63),(R Z7736 u28 28),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1635,Z3530,Z1635,Z1635⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u57 (R u43 Z2095 43) 57),(R (R Z4777 u12 12) u76 76),(R (R Z487 u76 76) u90 90)⟩,⟨(R u26 Z873 26),(R u121 (R u117 Z2550 117) 121),(R (R Z5142 u20 20) u84 84),(R u26 Z873 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2961 121),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z1712,Z3619,Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z1751 100),Z3716,(R u65 Z21 65)⟩,⟨(R (R Z545 u67 67) u107 107),(R u121 Z2126 121),(R (R Z4819 u12 12) u76 76),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2582 u58 58),Z5208,(R (R Z912 u84 84) u90 90)⟩,⟨Z1369,(R u121 Z3048 121),Z1369,Z1369⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R u100 Z1866 100),Z3827,(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z665,(R Z2316 u61 61),(R (R Z4908 u20 20) u84 84),Z665⟩,⟨(R Z1070 u69 69),Z2668,Z5293,(R Z1070 u69 69)⟩,⟨Z1487,(R u63 Z3231 63),Z1487,Z1487⟩⟩,⟨⟨(R u71 Z322 71),Z1948,Z3873,(R u71 Z322 71)⟩,⟨(R u7 Z723 7),(R u63 Z2404 63),Z4960,(R u7 Z723 7)⟩,⟨(R u71 Z1167 71),(R u62 (R u56 Z2786 56) 62),Z7284,(R u71 Z1167 71)⟩,⟨(R u63 Z1566 63),Z3384,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u1 Z404 1),Z2030,(R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84),(R u1 Z404 1)⟩,⟨(R u1 Z814 1),(R Z2501 u110 110),(R (R Z5089 u20 20) u84 84),(R u1 Z814 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z2876 u120 120) u127 127),(R Z7766 u28 28),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1655,Z3566,Z1655,Z1655⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u106 Z1756 106),Z3739,(R u65 Z33 65)⟩,⟨Z632,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z4853 u12 12) u76 76),Z632⟩,⟨Z958,(R Z2611 u122 122),Z5216,Z958⟩,⟨Z1390,(R (R (R Z3092 u58 58) u59 59) u64 64),Z1390,Z1390⟩⟩,⟨⟨Z287,Z1873,Z3833,Z287⟩,⟨Z689,(R (R Z2342 u110 110) u125 125),(R (R Z4915 u20 20) u84 84),Z689⟩,⟨(R Z1102 u30 30),(R u100 Z2700 100),Z5437,(R Z1102 u30 30)⟩,⟨(R Z1498 u125 125),(R u126 Z3302 126),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1974 u110 110),Z3877,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z746 71),Z2429,Z4980,(R u71 Z746 71)⟩,⟨(R u71 Z1174 71),(R u62 Z2792 62),(R Z7527 u28 28),(R u71 Z1174 71)⟩,⟨(R Z1604 u127 127),Z3427,(R Z1604 u127 127),(R Z1604 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R u56 Z2046 56),(R (R (R (R Z4761 u12 12) u20 20) u76 76) u84 84),(R u65 Z427 65)⟩,⟨(R u65 Z843 65),Z2507,(R (R Z5102 u20 20) u84 84),(R u65 Z843 65)⟩,⟨(R u121 Z1274 121),(R (R u56 Z2904 56) u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u65 Z1692 65),Z3574,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u100 Z1792 100),Z3762,(R u65 Z62 65)⟩,⟨(R Z646 u69 69),(R (R u43 Z2210 43) u59 59),(R (R Z4877 u12 12) u76 76),(R Z646 u69 69)⟩,⟨(R (R Z1046 u5 5) u53 53),Z2660,Z5228,(R (R Z1046 u5 5) u53 53)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z3118 u122 122),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩⟩,⟨⟨Z292,(R u117 Z1903 117),Z3859,Z292⟩,⟨(R Z703 u110 110),(R u62 Z2351 62),Z4926,(R Z703 u110 110)⟩,⟨Z1127,(R u117 Z2761 117),Z5818,Z1127⟩,⟨(R u126 Z1541 126),Z3319,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u71 Z361 71),Z1998,Z3881,(R u71 Z361 71)⟩,⟨Z758,(R Z2451 u127 127),Z5031,Z758⟩,⟨(R u56 Z1197 56),(R u126 Z2815 126),(R Z7688 u28 28),(R u56 Z1197 56)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3521,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),(R u100 Z2069 100),(R (R Z4770 u12 12) u76 76),(R u26 Z446 26)⟩,⟨Z859,(R u121 (R u117 Z2544 117) 121),(R (R Z5121 u20 20) u84 84),Z859⟩,⟨(R u121 Z1280 121),(R u121 Z2955 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u65 Z1703 65),Z3615,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u100 Z1850 100),Z3778,(R u65 Z69 65)⟩,⟨Z652,(R u106 (R u100 Z2279 100) 106),(R (R Z4887 u12 12) u76 76),Z652⟩,⟨(R u117 Z1058 117),Z2664,Z5260,(R u117 Z1058 117)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),Z1924,Z3863,(R Z296 u69 69)⟩,⟨(R u7 Z710 7),(R u62 Z2364 62),Z4932,(R u7 Z710 7)⟩,⟨(R u7 Z1141 7),(R (R u117 Z2769 117) u125 125),Z6881,(R u7 Z1141 7)⟩,⟨Z1554,Z3335,Z1554,Z1554⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z2016 71),(R (R Z4743 u12 12) u76 76),(R u71 Z370 71)⟩,⟨(R Z780 u12 12),Z2458,(R (R Z5062 u20 20) u84 84),(R Z780 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u63 (R u56 Z2833 56) 63),(R Z7737 u28 28),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1642,Z3531,Z1642,Z1642⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R u57 (R u43 Z2097 43) 57),(R (R Z4800 u12 12) u76 76),(R (R Z514 u3 3) u12 12)⟩,⟨(R u26 Z881 26),(R u121 (R u117 Z2551 117) 121),(R (R Z5143 u20 20) u84 84),(R u26 Z881 26)⟩,⟨Z1341,(R u121 Z2962 121),Z1341,Z1341⟩,⟨Z1731,Z3620,Z1731,Z1731⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u106 (R u100 Z1752 100) 106),Z3722,(R u65 Z22 65)⟩,⟨Z599,(R u106 Z2166 106),(R (R Z4827 u12 12) u76 76),Z599⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2585 u58 58),Z5209,(R (R Z914 u84 84) u90 90)⟩,⟨Z1372,(R u121 Z3059 121),Z1372,Z1372⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u100 Z1870 100),Z3828,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z667,(R Z2318 u61 61),(R (R Z4910 u20 20) u84 84),Z667⟩,⟨Z1076,(R u56 Z2671 56),Z5423,Z1076⟩,⟨(R Z1495 u125 125),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z1495 u125 125),(R Z1495 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z1950,Z3874,(R u71 Z330 71)⟩,⟨(R u71 Z733 71),(R u63 (R u43 Z2407 43) 63),Z4966,(R u71 Z733 71)⟩,⟨(R u71 Z1169 71),(R u62 (R u56 Z2787 56) 62),Z7290,(R u71 Z1169 71)⟩,⟨Z1580,Z3386,Z1580,Z1580⟩⟩,⟨⟨(R u65 Z415 65),(R u56 Z2033 56),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84),(R u65 Z415 65)⟩,⟨(R u1 Z817 1),(R Z2502 u110 110),(R (R Z5091 u20 20) u84 84),(R u1 Z817 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u56 Z2888 56),Z7792,(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1656,Z3568,Z1656,Z1656⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u106 Z1758 106),Z3756,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z635,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z4854 u12 12) u76 76),Z635⟩,⟨(R (R Z966 u67 67) u84 84),Z2613,Z5217,(R (R Z966 u67 67) u84 84)⟩,⟨Z1392,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z1392,Z1392⟩⟩,⟨⟨Z288,Z1876,Z3835,Z288⟩,⟨Z695,(R (R Z2344 u110 110) u125 125),Z4922,Z695⟩,⟨Z1105,(R u100 Z2706 100),Z5515,Z1105⟩,⟨(R u126 Z1530 126),(R u126 Z3303 126),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1975 u110 110),Z3878,(R u7 Z339 7)⟩,⟨(R u71 Z748 71),Z2431,Z4986,(R u71 Z748 71)⟩,⟨(R u71 Z1175 71),(R u126 (R u117 Z2803 117) 126),(R Z7529 u28 28),(R u71 Z1175 71)⟩,⟨(R Z1605 u127 127),Z3471,(R Z1605 u127 127),(R Z1605 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R u56 Z2050 56),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R u65 Z428 65)⟩,⟨(R u65 Z849 65),(R u57 Z2509 57),(R (R Z5104 u20 20) u84 84),(R u65 Z849 65)⟩,⟨(R u121 Z1276 121),(R u57 Z2946 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u65 Z1694 65),Z3589,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u100 Z1794 100),Z3763,(R u65 Z66 65)⟩,⟨(R Z647 u69 69),(R (R u43 Z2212 43) u59 59),(R (R Z4878 u12 12) u76 76),(R Z647 u69 69)⟩,⟨(R (R Z1049 u5 5) u53 53),Z2661,Z5230,(R (R Z1049 u5 5) u53 53)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z3120 u122 122),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩⟩,⟨⟨Z293,(R u117 Z1905 117),Z3860,Z293⟩,⟨(R Z704 u110 110),(R u62 Z2356 62),Z4929,(R Z704 u110 110)⟩,⟨Z1128,(R u117 Z2764 117),Z5821,Z1128⟩,⟨(R u126 Z1542 126),Z3321,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z2007 71),Z3882,(R u71 Z363 71)⟩,⟨Z772,(R (R Z2452 u107 107) u127 127),Z5036,Z772⟩,⟨Z1210,(R u126 Z2818 126),(R Z7693 u28 28),Z1210⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3524,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z2080 u120 120),(R (R Z4771 u12 12) u76 76),(R u106 Z473 106)⟩,⟨Z864,(R u121 Z2547 121),(R (R Z5140 u20 20) u84 84),Z864⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u121 Z2956 121),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u65 Z1704 65),Z3616,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u100 Z1852 100),Z3780,(R u65 Z70 65)⟩,⟨Z653,(R u106 Z2280 106),(R (R Z4889 u12 12) u76 76),Z653⟩,⟨(R u117 Z1062 117),Z2665,Z5262,(R u117 Z1062 117)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u126 Z3201 126),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1925,Z3864,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z713 7),(R u62 Z2368 62),Z4952,(R u7 Z713 7)⟩,⟨(R u71 Z1158 71),(R (R u117 Z2770 117) u125 125),Z7170,(R u71 Z1158 71)⟩,⟨(R u63 Z1557 63),Z3341,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u1 Z389 1),(R u71 Z2018 71),(R (R Z4745 u12 12) u76 76),(R u1 Z389 1)⟩,⟨Z787,(R Z2475 u64 64),(R (R Z5066 u20 20) u84 84),Z787⟩,⟨(R (R Z1233 u84 84) u120 120),(R u63 (R u56 Z2834 56) 63),(R Z7739 u28 28),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1650,Z3534,Z1650,Z1650⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R u121 (R u106 Z2115 106) 121),(R (R Z4802 u12 12) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u26 Z882 26),Z2560,(R (R Z5165 u20 20) u84 84),(R u26 Z882 26)⟩,⟨Z1358,(R u121 Z2963 121),Z1358,Z1358⟩,⟨(R u106 (R u100 Z1740 100) 106),Z3672,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u106 (R u100 Z1753 100) 106),Z3733,(R u65 Z23 65)⟩,⟨Z628,(R u106 Z2171 106),(R (R Z4832 u12 12) u76 76),Z628⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2607 u122 122),Z5214,(R (R Z916 u84 84) u90 90)⟩,⟨Z1388,(R (R Z3069 u107 107) u127 127),Z1388,Z1388⟩⟩,⟨⟨Z247,Z1871,Z3829,Z247⟩,⟨Z670,(R Z2320 u61 61),(R (R Z4913 u20 20) u84 84),Z670⟩,⟨(R Z1098 u30 30),(R u56 Z2677 56),Z5425,(R Z1098 u30 30)⟩,⟨(R Z1496 u125 125),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z1954,Z3875,(R u71 Z331 71)⟩,⟨(R u71 Z742 71),(R u63 (R u43 Z2413 43) 63),Z4968,(R u71 Z742 71)⟩,⟨(R u71 Z1171 71),(R u62 Z2789 62),(R Z7449 u28 28),(R u71 Z1171 71)⟩,⟨Z1581,Z3388,Z1581,Z1581⟩⟩,⟨⟨(R u65 Z418 65),(R u56 Z2038 56),(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84),(R u65 Z418 65)⟩,⟨(R u1 Z819 1),(R Z2503 u110 110),(R (R Z5094 u20 20) u84 84),(R u1 Z819 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R u56 Z2899 56) u64 64),Z7849,(R u57 (R u26 Z1245 26) 57)⟩,⟨Z1657,Z3570,Z1657,Z1657⟩⟩⟩,⟨⟨⟨Z35,Z1765,Z3759,Z35⟩,⟨Z641,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z4857 u12 12) u76 76),Z641⟩,⟨(R (R Z968 u67 67) u84 84),Z2645,Z5222,(R (R Z968 u67 67) u84 84)⟩,⟨Z1393,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z1393,Z1393⟩⟩,⟨⟨Z290,Z1899,Z3854,Z290⟩,⟨(R Z701 u110 110),(R (R Z2345 u110 110) u125 125),Z4923,(R Z701 u110 110)⟩,⟨Z1124,(R (R Z2714 u84 84) u120 120),Z5732,Z1124⟩,⟨(R u126 Z1535 126),(R u126 Z3306 126),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1976 u110 110),Z3879,(R u7 Z340 7)⟩,⟨(R u71 Z751 71),(R (R Z2448 u107 107) u127 127),Z5006,(R u71 Z751 71)⟩,⟨Z1182,(R u126 (R u117 Z2806 117) 126),Z7564,Z1182⟩,⟨Z1606,Z3505,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z431 65),(R u100 Z2057 100),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R u65 Z431 65)⟩,⟨(R u65 Z854 65),(R u121 Z2535 121),(R (R Z5108 u20 20) u84 84),(R u65 Z854 65)⟩,⟨(R u121 Z1277 121),(R u57 Z2947 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u65 Z1695 65),Z3591,(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1817 u67 67) u107 107),Z3775,(R u65 Z67 65)⟩,⟨(R Z649 u69 69),Z2242,(R (R Z4881 u12 12) u76 76),(R Z649 u69 69)⟩,⟨(R u117 Z1053 117),Z2662,Z5240,(R u117 Z1053 117)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z3121 u122 122),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨(R Z294 u69 69),(R u117 Z1914 117),Z3861,(R Z294 u69 69)⟩,⟨Z705,(R u62 Z2358 62),Z4930,Z705⟩,⟨(R u7 Z1135 7),(R (R u117 Z2766 117) u125 125),(R Z6844 u28 28),(R u7 Z1135 7)⟩,⟨(R u126 Z1546 126),Z3326,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨(R u71 Z364 71),(R u71 Z2012 71),Z3883,(R u71 Z364 71)⟩,⟨Z774,(R (R Z2453 u107 107) u127 127),Z5037,Z774⟩,⟨Z1222,Z2825,Z7730,Z1222⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3528,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z2083,(R (R Z4776 u12 12) u76 76),(R u106 Z484 106)⟩,⟨(R u26 Z869 26),(R u121 Z2548 121),(R (R Z5141 u20 20) u84 84),(R u26 Z869 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u121 Z2957 121),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z1706,Z3617,Z1706,Z1706⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u100 Z1860 100),Z3823,(R u65 Z71 65)⟩,⟨Z659,(R u106 (R u100 Z2282 100) 106),(R (R Z4904 u20 20) u84 84),Z659⟩,⟨(R u117 Z1064 117),Z2666,Z5285,(R u117 Z1064 117)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u126 Z3203 126),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z1939,Z3866,(R u71 Z320 71)⟩,⟨(R u7 Z714 7),Z2401,Z4953,(R u7 Z714 7)⟩,⟨(R u71 Z1163 71),(R (R u117 Z2771 117) u125 125),(R Z7253 u28 28),(R u71 Z1163 71)⟩,⟨(R u63 Z1560 63),Z3351,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u1 Z398 1),(R u71 Z2019 71),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),(R u1 Z398 1)⟩,⟨Z798,(R Z2478 u64 64),(R (R Z5067 u20 20) u84 84),Z798⟩,⟨(R (R Z1234 u84 84) u120 120),(R u117 Z2863 117),(R Z7740 u28 28),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1651,Z3563,Z1651,Z1651⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u121 (R u106 Z2117 106) 121),(R (R Z4813 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u26 Z884 26),Z2576,(R (R Z5172 u20 20) u84 84),(R u26 Z884 26)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u106 Z1743 106),Z3677,(R u106 Z1743 106),(R u106 Z1743 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11364 ok11364)
