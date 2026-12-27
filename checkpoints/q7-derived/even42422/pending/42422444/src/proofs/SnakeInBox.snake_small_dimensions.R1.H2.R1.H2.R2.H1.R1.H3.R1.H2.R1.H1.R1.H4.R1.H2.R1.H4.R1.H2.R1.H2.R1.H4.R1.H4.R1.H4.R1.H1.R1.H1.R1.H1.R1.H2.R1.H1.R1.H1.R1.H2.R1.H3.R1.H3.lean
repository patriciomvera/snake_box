import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 882806692772347936) (lf 57349)) (node (lf 55528357437477) (lf 85772107743256) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 9150485875051465343020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 125358553464916) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 109961364447366) (lf 774702707851493400) (lf 999913478834339920) (lf 109961364447366)) (node (lf 11068532859376786292772) (lf 123155503644696) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928820162573) (lf 981896874993221684) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742821) (lf 1103473178237517846) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295474323) (lf 105557411659787) (lf 14295474323) (lf 14295474323)) (node (lf 11437512784544503578646) (lf 8043681221830785957916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 1117015860944044086) (lf 14295916739) (lf 14295916739)) (node (lf 1711434936395595868) (lf 1103509465611436106) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 846764701413228684) (lf 1026930675532202056) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115288670369) (lf 1026926274868150312) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393756454942) (lf 128655746220096) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 7453178237092054122508) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204359) (lf 3162463) (lf 828759099465662500) (lf 1204359)) (node (lf 95668720124038) (lf 83566508015640) (lf 95668720124038) (lf 95668720124038)) (node (lf 4899512329) (lf 8486484153190006341676) (lf 4899512329) (lf 4899512329)) (node (lf 131407277777063) (lf 136354072559706) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 85765531074571) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1008892084880736284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 1026943867054456884) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943847) (lf 134702523777060) (lf 16040943847) (lf 16040943847))) (node (node (lf 10268893331) (lf 425995) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559987) (lf 119857237147676) (lf 105016045559987) (lf 105016045559987)) (node (lf 14899888326) (lf 7822338323837052616762) (lf 14899888326) (lf 14899888326)) (node (lf 15973728446) (lf 6493974564656153624584) (lf 15973728446) (lf 15973728446))) (node (node (lf 10671579287) (lf 13691347020) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 981901273039798312) (lf 15235342531) (lf 15235342531)) (node (lf 1826975) (lf 8634058121173113978952) (lf 1826975) (lf 1826975)) (node (lf 3375405) (lf 1044936278015803404) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 891813892429758502) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 1026904284635512856) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1044949476249747652) (lf 109955995058228) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500738601) (lf 136355146301546) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433739) (lf 3624206347) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 837755296490618908) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 918839882200645686) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 936839990213214246) (lf 679987) (lf 679987))) (node (node (lf 101715631349897) (lf 125353386082358) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559197) (lf 954857684640038952) (lf 12953559197) (lf 12953559197)) (node (lf 1549304248150851608) (lf 9150593969139103825978) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3178761) (lf 7305658325498614562824) (lf 3178761) (lf 3178761))) (node (node (lf 88521357631641) (lf 14630469643) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111747289283) (lf 15301640232) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 8265096220299510841420) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 7453205266386399789082) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3375481) (lf 936849889374634032) (lf 1237127)) (node (lf 6862972516324592599178) (lf 8412616101106624823320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509461699) (lf 12482723892) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288176133265261609002) (lf 1103503963624030216) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288604689) (lf 837764098019508268) (lf 3288604689) (lf 3288604689)) (node (lf 11879694508) (lf 1116978477548355612) (lf 11879694508) (lf 11879694508)) (node (lf 12396644407632368042000) (lf 981901273039798326) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147495) (lf 134703329247300) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618172539944263818) (lf 12482723851) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 102258474139688) (lf 12819325103) (lf 12819325103)) (node (lf 122060489179290) (lf 8265096213702441074752) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162391) (lf 7305793433487435923464) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 1053968765970890854) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 918828887084285996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520101) (lf 9150611993433217990732) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195205) (lf 891813891624452122) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3490133) (lf 999900283084193824) (lf 548869)) (node (lf 125905692565667) (lf 1026904284635398168) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 8412634126500250615852) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 136353669906516) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 83572212269080) (lf 8560172060188781084734) (lf 352267)) (node (lf 97318390292621) (lf 9150611964845915668504) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 1117004865827602484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 1103509462121775126) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295474309) (lf 112155286732811) (lf 14295474309) (lf 14295474309)) (node (lf 16644571321) (lf 8043699236229295472668) (lf 16644571321) (lf 16644571321)) (node (lf 1728659) (lf 1117018059967332406) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 1103512766159634536) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 13422878792) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 954873077803057192) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025195727) (lf 8043699260418551283784) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 8560027917512914272268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8560081973902582349860) (lf 1335435)) (node (lf 1035923583015338118) (lf 918817891967991832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 8634085127377715462188) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 9150612004428334268512) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907278172292) (lf 900805696709787676) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719403) (lf 774704901304713244) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027648652) (lf 15301640244) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040943791) (lf 1103490771363348516) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143619768329) (lf 109960223064118) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 123155772080156) (lf 105015911276699) (lf 105015911276699)) (node (lf 122059885166742) (lf 9150503897146556252218) (lf 122059885166742) (lf 122059885166742)) (node (lf 17249018081) (lf 6272631650169745866760) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 1008922874092453972) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1053958868151468072) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 8634085142770878251080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 6051252714582900473878) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 1044936279760633894) (lf 13221568645)) (node (lf 58827831877675) (lf 7379535382582227583000) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044949476249747592) (lf 125351036895284) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608659657) (lf 1103466580228128776) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695879) (lf 116553870016523) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1008892084880834588) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 981894675969933366) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1103490771766001706) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 442379) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 11543085096) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909905947) (lf 126456320278586) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 828755799051681800) (lf 3293449) (lf 3293449))) (node (node (lf 123705863954585) (lf 1026943869671735392) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840344261) (lf 1117021358502264872) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024035) (lf 9150539935839179931724) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 828752501724708890) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541666164741) (lf 3539321) (lf 936853188446388286) (lf 22541666164741)) (node (lf 8633913991695749628042) (lf 112160387203096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 954868679756480564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900334283) (lf 738667312957390860) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8264979100320919928860) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 1053958868151468086) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147497) (lf 134705745166440) (lf 8121147497) (lf 8121147497))) (node (node (lf 1279039888305635340) (lf 900825487650652224) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 125351036895272) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869909) (lf 8265123235300205346880) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 8560181037701221892104) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 15704580202) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 1053936877918666796) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304280644) (lf 136353133035596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 7453340374375221149722) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 7305658340891777351716) (lf 286739)) (node (lf 1026915284114751620) (lf 7379472332187444281368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 9150503889449974857772) (lf 44535120453641) (lf 44535120453641)) (node (lf 65428391780423) (lf 9150593986731289870426) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1400971) (lf 981868290979348504) (lf 8560226106682844512324) (lf 1400971)) (node (lf 130303739125901) (lf 136349643374616) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 1035944469373550644) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 1103478676466827296) (lf 15906726061) (lf 15906726061))) (node (node (lf 116558434287748) (lf 116557561364532) (lf 116558434287748) (lf 116558434287748)) (node (lf 136352328261784) (lf 112160655638556) (lf 136352328261784) (lf 136352328261784)) (node (lf 51132995625029) (lf 15704342582) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248936159) (lf 5903633718300100444168) (lf 17248936159) (lf 17248936159))) (node (node (lf 6375596059) (lf 1117002668079775816) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 13422362664) (lf 5033730115) (lf 5033730115)) (node (lf 15101321423) (lf 8043735289215570313288) (lf 15101321423) (lf 15101321423)) (node (lf 3408169) (lf 8560054939110678544396) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3514795) (lf 7305793448880598712356) (lf 1597603)) (node (lf 26940786663433) (lf 1026904284635496472) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 125355869110316) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071983720075411622) (lf 9150639026026098540640) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980775231620) (lf 954848892238331932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 7527046286976412385308) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 16643981364) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 1103509463061299236) (lf 1007735) (lf 1007735))) (node (node (lf 10805780631) (lf 116557292929078) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844221082) (lf 126454307012636) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120868937) (lf 9150539925943575281722) (lf 8120868937) (lf 8120868937)) (node (lf 3227907) (lf 7305649318299359805448) (lf 3227907) (lf 3227907))) (node (node (lf 35736342732825) (lf 14228185172) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 14630469672) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 125357748158536) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 6272631657866327261206) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3539307) (lf 7674737338654227218470) (lf 1351813)) (node (lf 129204361732267) (lf 8412553050711841521688) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 864793387331960884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 1103478674856214536) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 927837191354269830) (lf 1105960) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 26941189365801) (lf 837755296490635292) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 13422362678) (lf 16040714439) (lf 16040714439)) (node (lf 134155586912434) (lf 1103486374122078256) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 102815008792731) (lf 136348770959414) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 105557411659816) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357895706) (lf 8265042170506912530496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 7674638242969750470664) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 15033491552) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 918828887084269612) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 9150566957436944203852) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 936856486981271620) (lf 79791760533807327459983364)) (node (lf 59926672416811) (lf 8486457120597125791768) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 1116998268757737524) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 101164466003980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1728659) (lf 11543085067) (lf 1728659) (lf 1728659)) (node (lf 12550824099) (lf 7822284264148849655836) (lf 12550824099) (lf 12550824099)) (node (lf 123159329751240) (lf 1026940568519524406) (lf 123159329751240) (lf 123159329751240)) (node (lf 140754200461496) (lf 1103509464806129726) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1279072873855819788) (lf 1008911878976176192) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 175926222913568) (lf 900822184887795752) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321741) (lf 8412724209487914467392) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 6272568601973985820684) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 1117021359777448042) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 8264979109117012951084) (lf 13490512067) (lf 13490512067)) (node (lf 107598678076773038304034852) (lf 119860995244116) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162443) (lf 6493992592248802672672) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 7453250307880231714852) (lf 1138821)) (node (lf 1368103) (lf 8486276976612030644248) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 8634031084182186917932) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118569510) (lf 8634112174264247173210) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 42334217805837) (lf 85764591550475) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 864776894657396764) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1026940568519524404) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1103473179177041956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238247673875) (lf 125353654517812) (lf 30238247673875) (lf 30238247673875)) (node (lf 32439015923739) (lf 8412670146501176623132) (lf 32439015923739) (lf 32439015923739)) (node (lf 134154714497220) (lf 7822320309438543102010) (lf 134154714497220) (lf 134154714497220)) (node (lf 17181819102) (lf 8559964864919107715080) (lf 17181819102) (lf 17181819102))) (node (node (lf 10805829787) (lf 1008918476045942860) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1008918473160097832) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 116561655005256) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 882806691430170636) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 7305703377987562766374) (lf 2483101701)) (node (lf 57727649128485) (lf 918817891968008216) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 9150638997438796218412) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498665) (lf 9150639028225121796196) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647199) (lf 1053928084040663068) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 8412490002516081475612) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1026922976333217846) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 101166210834470) (lf 1007699) (lf 1007699))) (node (node (lf 101715094462601) (lf 119856096297014) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559227) (lf 94561624227880) (lf 12953559227) (lf 12953559227)) (node (lf 6510157849) (lf 119859250413626) (lf 6510157849) (lf 6510157849)) (node (lf 3318163) (lf 8781388844198808289288) (lf 3318163) (lf 3318163))) (node (node (lf 87045020344130017658339344) (lf 1008926172627337306) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926681079912863791333380) (lf 1053965465221333032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668512) (lf 128656283091016) (lf 140752589668512) (lf 140752589668512)) (node (lf 3473717) (lf 828755799991205910) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3482023) (lf 909828291207708714) (lf 188423)) (node (lf 102816082649251) (lf 105563317338136) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509478091) (lf 981886979388424244) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 1103489669972656136) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 94561490010123) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 981870486713974812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395977) (lf 1026932871938015286) (lf 53331750395977) (lf 53331750395977)) (node (lf 958517) (lf 1103496269726875696) (lf 958517) (lf 958517))) (node (node (lf 120409073885339) (lf 981886982677020730) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 119852807651368) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245001371) (lf 8412634137495366893632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 936849886690279432) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079196) (lf 1053967666459263076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377182341) (lf 1026915279751774252) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 123158993305676) (lf 15772442819) (lf 15772442819)) (node (lf 3506497) (lf 7674611231267590848538) (lf 3506497) (lf 3506497)))) (node (node (node (lf 83572078723204) (lf 3506557) (lf 1044943977549987910) (lf 83572078723204)) (node (lf 59926672416805) (lf 9150566928849641881624) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 1026930672914726964) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071986469458493610) (lf 936825696159399948) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013756563) (lf 9060139060) (lf 12013756563) (lf 12013756563)) (node (lf 169332575739954) (lf 8486367050803601473564) (lf 169332575739954) (lf 169332575739954)) (node (lf 5704933443) (lf 1117012562409111606) (lf 5704933443) (lf 5704933443)) (node (lf 1007707) (lf 1103492972668338246) (lf 1007707) (lf 1007707))) (node (node (lf 12684861595) (lf 1116998270033264704) (lf 12684861595) (lf 12684861595)) (node (lf 106115691389089) (lf 12482723880) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241755165) (lf 8486529200181396406336) (lf 6241755165) (lf 6241755165)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 702645107438092312) (lf 15235113123) (lf 15235113123)) (node (lf 15503794375) (lf 105564659515436) (lf 15503794375) (lf 15503794375)) (node (lf 130307766132933) (lf 8634085149367948017748) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490125) (lf 7305658338692754096160) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 891813892027105312) (lf 90117)) (node (lf 55528894308389) (lf 9150287705672744402968) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 7822338316140471222316) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 9150611997831264501844) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1138699) (lf 774702708119928856) (lf 1044949475108126800) (lf 1138699)) (node (lf 11068532857727317475340) (lf 9150593950447406153752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 1008918473160097844) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 1103478675795738646) (lf 7315742797) (lf 7315742797))) (node (node (lf 10537345157) (lf 105562444922932) (lf 10537345157) (lf 10537345157)) (node (lf 11437512780695877238806) (lf 8265042150715703230492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916691) (lf 1035953265466703926) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 1103512764146368586) (lf 2105589) (lf 2105589))) (node (node (lf 1302559) (lf 1035937874518523976) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1035933474257109032) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 9150639008433912496192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359011) (lf 828750301761896460) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1335431) (lf 3211615) (lf 7231916400593078714404) (lf 1335431)) (node (lf 1035923583015338118) (lf 837753097467363352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 119858310889516) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608413863) (lf 8486529217773582450784) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 85771235541020) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 1026906483658653724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 1035951066443415604) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 101166076616740) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10671562903) (lf 1138740) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559979) (lf 9150566931048665137180) (lf 105016045559979) (lf 105016045559979)) (node (lf 14899888278) (lf 8043699252721969889338) (lf 14899888278) (lf 14899888278)) (node (lf 2105593) (lf 828750301493461000) (lf 2105593) (lf 2105593))) (node (node (lf 12819095707) (lf 1117004867103031372) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1008922871206674472) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 119860189937736) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 1071957875780075532) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 909828290939273254) (lf 9463472261)) (node (lf 10920940892388331913224) (lf 1035911484024471576) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 936859236700815496) (lf 112155286749236) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731139051561) (lf 134705744666728) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695883) (lf 105557411561483) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 918820090991247388) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 12885426230) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 1103509463195516966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278472) (lf 125353654517814) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12684992669) (lf 981879282806915112) (lf 12684992669) (lf 12684992669)) (node (lf 1549304248956157976) (lf 8634103149472806371386) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3211529) (lf 7674593206973476683784) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910173) (lf 14630871130) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311491) (lf 1117018059967332392) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 8412670172889455689804) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 6125057707475405668378) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1044936280431722544) (lf 1368199)) (node (lf 8633859947400709554314) (lf 8633977029991542095896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 1116994970222805044) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288167125515646877738) (lf 1103509461182251016) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436088337) (lf 900814492802809900) (lf 5436088337) (lf 5436088337)) (node (lf 12886352046) (lf 7379535384781250838556) (lf 12886352046) (lf 12886352046)) (node (lf 114912858317001) (lf 1008922871206674486) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 134703463465030) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618172539877081226) (lf 12483387450) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 112155286749224) (lf 12819325087) (lf 12819325087)) (node (lf 120410617757850) (lf 8634031095177303195712) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 7674728314962298044424) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 15436144742) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 954857684640120876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971941) (lf 126457528238156) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227973) (lf 909828290133966874) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 1044936279357980704) (lf 155659)) (node (lf 125905692565637) (lf 1053925882802274328) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 8486421102795223040044) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 8412724223781565628506) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 900803497418096664) (lf 7674737355146901635140) (lf 614411)) (node (lf 130304007577771) (lf 126454038577176) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 981901273039798324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 765696606900404250) (lf 7315497005) (lf 7315497005))) (node (node (lf 85772108710020) (lf 112159514787892) (lf 85772108710020) (lf 85772108710020)) (node (lf 136352328261784) (lf 8265060165114212745244) (lf 136352328261784) (lf 136352328261784)) (node (lf 14698569923) (lf 1053968763756265526) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 6051162634893771505672) (lf 2007229) (lf 2007229))) (node (node (lf 6375612447) (lf 13422362635) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 1008916274136809512) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321435) (lf 8265060189303468556360) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 828753600296828940) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3342687) (lf 855785095276511268) (lf 1597579)) (node (lf 26940786663461) (lf 954846689523826712) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028745) (lf 123156845821996) (lf 7047028745) (lf 7047028745)) (node (lf 1071984270166999238) (lf 126458870415456) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 918820095354028164) (lf 918820090991050763) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3288719399) (lf 774704901438930972) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1117018059967332404) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1103492970386636836) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 109960491499574) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 9150593952646429409308) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510256201) (lf 8043735281518988918842) (lf 6510256201) (lf 6510256201)) (node (lf 17249018049) (lf 6493992579054663139336) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 1026937272601968724) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 14227767336) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510223393) (lf 123158724870216) (lf 6510223393) (lf 6510223393)) (node (lf 3178801) (lf 6125039690877872898070) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3391851) (lf 1071957877524906022) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 7527109335172172431384) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 126450682740788) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1103469878763061256) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433759) (lf 123151745089547) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1026906483658752028) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1008916274136809526) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1103509463463952426) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1138742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 1116987273641295912) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909840411) (lf 128655343566906) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 828759097586614280) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454623) (lf 1035951068658057312) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 16643981352) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 8265123241897275113548) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7010501423015074758682) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 1044939579503476798) (lf 22541666230281)) (node (lf 1417261) (lf 9150503878454858579992) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 1008911876090232884) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900137643) (lf 747674512212148236) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1237139) (lf 1008900883859898412) (lf 1237139) (lf 1237139)) (node (lf 3959857203) (lf 8412553052910864777244) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322191048) (lf 14227767350) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583272) (lf 127555697860712) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279072873855819802) (lf 954868679756480523) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 175926223028272) (lf 126450682740776) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241869901) (lf 8412697187890150195264) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 8560226073697495678984) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 15704342539) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 11543167020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 8265123246295321624660) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 8560172040397571784730) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 7674593222366639472676) (lf 548883)) (node (lf 125355399856260) (lf 7822194189957278826520) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047028807) (lf 8043735273822407524396) (lf 7047028807) (lf 7047028807)) (node (lf 61029808136231) (lf 8634103167064992415834) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 1008889885857349643) (lf 8560289157077627813956) (lf 1663115)) (node (lf 97318390243469) (lf 774704900767809564) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 14227767348) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 1103490771094913056) (lf 15906676941) (lf 15906676941))) (node (node (lf 116558702723204) (lf 119852807651339) (lf 116558702723204) (lf 116558702723204)) (node (lf 1531963) (lf 9150503880653881835548) (lf 1531963) (lf 1531963)) (node (lf 6241820741) (lf 1117021358502264886) (lf 6241820741) (lf 6241820741)) (node (lf 17248936127) (lf 6051207670890045292552) (lf 17248936127) (lf 17248936127))) (node (node (lf 4228112407) (lf 954875276826345483) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1117002666804314152) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 8265096218100487585864) (lf 15101321375) (lf 15101321375)) (node (lf 3424553) (lf 828759097855049740) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 8560226089090658467876) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1053925882802372632) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035271) (lf 9150611975841031946284) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 136354475212896) (lf 1908841) (lf 1908841))) (node (node (lf 139275) (lf 981870486713761803) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 7822194192156302082076) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 900822184887795766) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 1044925281758674980) (lf 974947) (lf 974947))) (node (node (lf 10268893321) (lf 116553870131211) (lf 10268893321) (lf 10268893321)) (node (lf 855787295844155546) (lf 128653330300956) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 5704851481) (lf 8265123232001670463546) (lf 5704851481) (lf 5704851481)) (node (lf 3252619) (lf 7453223270889304653832) (lf 3252619) (lf 3252619))) (node (node (lf 53328528777241) (lf 14227767307) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128261) (lf 1117012562409111592) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345375905) (lf 9150611991234194735176) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375413) (lf 6493992586751244533782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3211631) (lf 828759099868315690) (lf 1613957)) (node (lf 102815948431523) (lf 8486340027006813945880) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 900822184887795764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542600) (lf 134702523547656) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140957193) (lf 327691) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622121) (lf 900805692213346332) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040845519) (lf 1117002666804314166) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 1103489672657010736) (lf 991349) (lf 991349))) (node (node (lf 120407194837147) (lf 864793387331960843) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148511) (lf 109955995041832) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584816600607743361050) (lf 8486403099391829803072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260685) (lf 8560081958509419560968) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454617) (lf 15033171979) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377247941) (lf 954857684640104492) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 8412724216084984234060) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 6494019610548032061466) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 999906881764573252) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 116558433779736) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 918844280247222324) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 1103490769752735756) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 8043645193033766928412) (lf 12550824083) (lf 12550824083)) (node (lf 123159329734856) (lf 1035947767908483126) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905574121656) (lf 1103490773510832196) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10805813403) (lf 12886007872) (lf 10805813403) (lf 10805813403)) (node (lf 106115691421881) (lf 918836583665713192) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321693) (lf 8634085138372831739968) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 6493929530858903093260) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 16644104312) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 9150422824656682041388) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108474425541) (lf 9150566961834990714964) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 828752502127362080) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 7674611236765148987428) (lf 1204357)) (node (lf 56628540153895) (lf 8633850929201975492632) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 116559775957036) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777123) (lf 126458467762266) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 80999653353768227677749252) (lf 774704907143184412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 918820090991149084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1053962166686400564) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1103475378200330276) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 126452897726516) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909034) (lf 116558702215196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967005383) (lf 8265042167208377647162) (lf 14967005383) (lf 14967005383)) (node (lf 17181819070) (lf 828747002958528520) (lf 17181819070) (lf 17181819070))) (node (node (lf 10805829783) (lf 1026932874555457612) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1026932871938015272) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 9150539933640156676168) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 891813890684928012) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 8560081975002093977638) (lf 4630585349)) (node (lf 57727112224777) (lf 954846689523843096) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 136350985551916) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 136354743648356) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 10469212171) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 8633850931400998748188) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1053944574500094006) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 1103489671985922086) (lf 1007667) (lf 1007667))) (node (node (lf 10805780617) (lf 123154362794038) (lf 10805780617) (lf 10805780617)) (node (lf 12685107373) (lf 837764092583575592) (lf 12685107373) (lf 12685107373)) (node (lf 8120967193) (lf 9150566947541339553850) (lf 8120967193) (lf 8120967193)) (node (lf 3449251) (lf 6494001586253917896712) (lf 3449251) (lf 3449251))) (node (node (lf 87046200935750735069642768) (lf 1026940571136852058) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713432342723) (lf 15033172008) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564843680) (lf 9150639012831959007304) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506485) (lf 936849887629803542) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3359091) (lf 1044936280029069354) (lf 319495)) (node (lf 129204361715875) (lf 9150449835259330035736) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410282221763) (lf 1008908577555300404) (lf 120410282221763) (lf 120410282221763)) (node (lf 59930564976683) (lf 1103490769484300296) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731785) (lf 94567328546860) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1008892084880850972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 1053954470104891446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 1103509463866605616) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 1008908580441292858) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575611) (lf 123151745187880) (lf 12953575611) (lf 12953575611)) (node (lf 120410684874907) (lf 112163071557696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 999900281473581064) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453079192) (lf 15301927012) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172896167502018) (lf 11543150636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442787) (lf 9150593979034708475980) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 8191120065332397817882) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900803497552822404) (lf 3539325) (lf 1071965575314260038) (lf 900803497552822404)) (node (lf 59926672416781) (lf 8412724187497681911832) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 13422362676) (lf 42336231399437) (lf 42336231399437)) (node (lf 1062978719843958954) (lf 1103509461450686476) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161240211) (lf 9328574516) (lf 14161240211) (lf 14161240211)) (node (lf 169332575739940) (lf 105563585773596) (lf 169332575739940) (lf 169332575739940)) (node (lf 5704933395) (lf 1026943867054456886) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 1103503967784779846) (lf 1007675) (lf 1007675))) (node (node (lf 10805813389) (lf 981894679258415176) (lf 10805813389) (lf 10805813389)) (node (lf 106115691323553) (lf 1116994970222805032) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 125357211287616) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 6493947545257412608012) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 702645108377616408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893165251) (lf 7822320301741961707564) (lf 13893165251) (lf 13893165251)) (node (lf 128108474179749) (lf 123159530176596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178833) (lf 828755800662294560) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 909828290536620064) (lf 155653)) (node (lf 55528894341157) (lf 864774695634141208) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 8043699245025388494892) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074083391570215076) (lf 126458065109076) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 106507) (lf 83566373568519) (lf 1044957171689521246) (lf 106507)) (node (lf 11068532859376786243596) (lf 8634103130781108699160) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947140) (lf 1026932871938015284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742765) (lf 1103486372377247766) (lf 7315742765) (lf 7315742765))) (node (node (lf 14295474329) (lf 109960223064116) (lf 14295474329) (lf 14295474329)) (node (lf 136902151184537) (lf 109961632350236) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794259) (lf 1053967664244621366) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 1103509466014089296) (lf 2105581) (lf 2105581))) (node (node (lf 2214846491) (lf 1053952273296474184) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 12885426216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1576312652513787934) (lf 136352327729216) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3227941) (lf 828752500785184780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3244383) (lf 7305703376888051138596) (lf 1597575)) (node (lf 126455045701766) (lf 864774695634239512) (lf 126455045701766) (lf 126455045701766)) (node (lf 7047094345) (lf 8412724198492798189612) (lf 7047094345) (lf 7047094345)) (node (lf 131407143526599) (lf 8634103170363527299168) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 864776894657298443) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 10469310492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 15033172020) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407411994799) (lf 1103486373316771876) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 711652314142883974) (lf 136348770959412) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105016045559963) (lf 8412724189696705167388) (lf 105016045559963) (lf 105016045559963)) (node (lf 14094483606) (lf 8265060181606887161914) (lf 14094483606) (lf 14094483606)) (node (lf 2105569) (lf 8560009900915381501960) (lf 2105569) (lf 2105569))) (node (node (lf 14966579355) (lf 981901276059746388) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1026937269984591912) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 9150566955237920948296) (lf 6510338129) (lf 6510338129)) (node (lf 3457325) (lf 6051225692985136201750) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122437) (lf 3457383) (lf 936849888703545382) (lf 1122437)) (node (lf 1400875) (lf 1053925882802389016) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 116553870131252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1103458883646619656) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302663) (lf 109960223064104) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 954848888547082268) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 1116998268757737526) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 1103478677137915946) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 128652189450294) (lf 1269787) (lf 1269787)) (node (lf 864795044787617948) (lf 1008900880973791272) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1794139) (lf 125356808634426) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8560036922513145774088) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954589) (lf 1117012563684425818) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182403) (lf 15435874344) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 8634031101774372962380) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 6272631660065350516762) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1071957878195994672) (lf 1630343)) (node (lf 8633913991695816810634) (lf 109961363914776) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 900825483422728244) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 1103512759717183496) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436219409) (lf 954857684640038923) (lf 5436219409) (lf 5436219409)) (node (lf 12886352044) (lf 7527109337371195686940) (lf 12886352044) (lf 12886352044)) (node (lf 123709085573325) (lf 1026937269984591926) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 114361558278224) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 1116994971229945914) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 116553870131240) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 999919527894007962) (lf 116561118134336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 8560172030501967134728) (lf 3227927) (lf 3227927))) (node (node (lf 2886000675) (lf 15435874315) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1008900880973873196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 128656551526476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 936849887898239002) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 6494001601647080685604) (lf 286731)) (node (lf 94569074278532) (lf 10200875032) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416071) (lf 8633995055385167888428) (lf 5436416071) (lf 5436416071)) (node (lf 61029942616103) (lf 8634085152666482901082) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 954846692946640920) (lf 8560181070686570725444) (lf 1155211)) (node (lf 103915460059301) (lf 128653061865496) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 1008922871206674484) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726117) (lf 1103509462390210586) (lf 15906726117) (lf 15906726117))) (node (node (lf 954848893111255172) (lf 116557292929076) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16644513944) (lf 8412634117704157593628) (lf 16644513944) (lf 16644513944)) (node (lf 14698569875) (lf 15435874358) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 6272523563778688778248) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 13422911560) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1026930672914726952) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 112163608428616) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 828755799320117260) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3408225) (lf 909828290805055524) (lf 1335443)) (node (lf 22542605918217) (lf 981868287690702872) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9150593961442522431532) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166999206) (lf 9150621011627589025888) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 918828891447050372) (lf 918820095219302428) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259887) (lf 6862963500321660567580) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 15435874356) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 909817292937314340) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910025) (lf 112155286749195) (lf 1677910025) (lf 1677910025)) (node (lf 102816351084699) (lf 125354795368476) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967253) (lf 8265096210403906191418) (lf 8120967253) (lf 8120967253)) (node (lf 17248821441) (lf 828752500516749320) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 1035944471588290644) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1117009263874179112) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600452128) (lf 9150593976835685220424) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244337) (lf 828750302432985110) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 7305793449980110340134) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 7822257240352062128152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033081294923) (lf 442420) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 1103472077786349576) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695903) (lf 123154631229480) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 10469408796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 1035937872303685686) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 134702523875376) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 136347495350279) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 3624304680) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961290) (lf 136351925076026) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 7231916385199915925512) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893785) (lf 1053965465221333003) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377215173) (lf 94561624293420) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 8412697194487219961932) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 7453223280784909303834) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 891820490707484740) (lf 40134926082057)) (node (lf 26941055131685) (lf 8265096191712208519192) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 1026926274868150324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 765688910721662988) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269907) (lf 1026915282100977708) (lf 1269907) (lf 1269907)) (node (lf 3557187603) (lf 102265050841116) (lf 3557187603) (lf 3557187603)) (node (lf 114912791199944) (lf 1117009263874179126) (lf 114912791199944) (lf 114912791199944)) (node (lf 141303956185273) (lf 1103490773108179006) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164982626875817996) (lf 954868683447631936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028256) (lf 442408) (lf 175926223028256) (lf 175926223028256)) (node (lf 6241869853) (lf 119859653066816) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 5682272791614206427148) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 15704612970) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 1116987273641377836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678058756990325784612) (lf 8412697198885266473044) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293511) (lf 8191264180520473935898) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 8043555118842196099096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 8265096202707324796972) (lf 4899528713) (lf 4899528713)) (node (lf 108203214782563847118798886) (lf 125358956118106) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 1053925884748972056) (lf 8781695121958818873412) (lf 1155085)) (node (lf 130304007577765) (lf 85765396955164) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1117009263874179124) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1103492970118201376) (lf 15906676909) (lf 15906676909))) (node (node (lf 116558702772356) (lf 119856096297012) (lf 116558702772356) (lf 116558702772356)) (node (lf 34638576115739) (lf 8043735265026314502172) (lf 34638576115739) (lf 34638576115739)) (node (lf 12544308438262509879364) (lf 16643981366) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248805055) (lf 6124994647185017716744) (lf 17248805055) (lf 17248805055))) (node (node (lf 6375596055) (lf 954875280517398604) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 954875276826345512) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 8412670170690432434248) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 8560081960708442816524) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3375461) (lf 828755801064947750) (lf 1089541)) (node (lf 57727112241161) (lf 10200973336) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 126455380754476) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 126459138850916) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 981870490002604060) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 8043555121041219354652) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 954865381221548086) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1103478676869480486) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 116557561364534) (lf 12416393367) (lf 12416393367)) (node (lf 846779546229620890) (lf 9150638988642703196188) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120868889) (lf 8412697184591615311930) (lf 8120868889) (lf 8120868889)) (node (lf 3260675) (lf 7674584199774221926408) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 14228217940) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021381) (lf 1026943867054456872) (lf 55531042021381) (lf 55531042021381)) (node (lf 140752589668560) (lf 126457259802696) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 8560081977201117233194) (lf 13221798021)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385855918090) (lf 918836583665713204) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080093896) (lf 101164197568520) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731789) (lf 1138728) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 918820090991263772) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 954875276826345526) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 1103490772168654896) (lf 958565) (lf 958565))) (node (node (lf 102814874558611) (lf 900822189384204346) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935505438) (lf 112155286732840) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066955) (lf 109964048269376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 891813890416492552) (lf 3293453) (lf 3293453))) (node (node (lf 864779649745649816) (lf 15033524320) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 117111747289221) (lf 981879282806980652) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 8486511192379956658252) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 828755800259641370) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 1071964475802632260) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 9150539907251877609496) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162635) (lf 954873077803057204) (lf 59928820162635) (lf 59928820162635)) (node (lf 1071986469458690250) (lf 1103492968776024076) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 102266595197074) (lf 8265006121918684200988) (lf 102266595197074) (lf 102266595197074)) (node (lf 1728595) (lf 1053962166686400566) (lf 1728595) (lf 1728595)) (node (lf 1153058410180968632) (lf 1103509465208782916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88521223397517) (lf 12885426187) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421857) (lf 1026922976333217832) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241820749) (lf 123158187999296) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 6051225687487578062860) (lf 3490077) (lf 3490077))) (node (node (lf 15235080355) (lf 16643981323) (lf 15235080355) (lf 15235080355)) (node (lf 13893181639) (lf 8412580083304722071596) (lf 13893181639) (lf 13893181639)) (node (lf 128108474425509) (lf 8412724220483030745172) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244363) (lf 6494001599448057430048) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 8191120070829955956772) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 94568200896536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 9150539918246993887276) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608643271) (lf 128657491050586) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000833945388945089052676) (lf 85765396856843) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 954848888546983964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 14630469684) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503516619794991923246) (lf 1103478676735262756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84022336846697872777953286) (lf 425991) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 8265123215508996046876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14161600663) (lf 109963645616186) (lf 14161600663) (lf 14161600663)) (node (lf 17181687998) (lf 6051252706886319079432) (lf 17181687998) (lf 17181687998))) (node (node (lf 12819112095) (lf 1053954472319729740) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 13690830888) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 8265123239698251857992) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 909828289194442764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 855785095410728998) (lf 2483134469)) (node (lf 57727649128457) (lf 981868287690719256) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 102258474139700) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500754985) (lf 128658296356966) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044590002182) (lf 10470121500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 94568469331996) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 12482723894) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1103490771497566246) (lf 811091) (lf 811091))) (node (node (lf 12416458905) (lf 123151745204235) (lf 12416458905) (lf 12416458905)) (node (lf 12685107357) (lf 864785690750451752) (lf 12685107357) (lf 12685107357)) (node (lf 8120770585) (lf 8412724206189379584058) (lf 8120770585) (lf 8120770585)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 1053962168901124186) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853827) (lf 1117015860944044072) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589553824) (lf 136352864600136) (lf 140752589553824) (lf 140752589553824)) (node (lf 3522869) (lf 6272613645666841002010) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3391859) (lf 8560172049193664806954) (lf 581639)) (node (lf 129205167055019) (lf 7822320290746845429784) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 1026922976333217844) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 1103492968507588616) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 94561624227851) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 1026906483658768412) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396576851988690042896) (lf 13690830902) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 1103512762401538096) (lf 2007269) (lf 2007269))) (node (node (lf 6862900449933387776138) (lf 1026922978950807610) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 426024) (lf 12953575599) (lf 12953575599)) (node (lf 122060489244874) (lf 9150503900445091135552) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260687) (lf 1044936277747367944) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880453062808) (lf 15301640203) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7822338331541218279556) (lf 1116987273641361452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 8634103159368411021388) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 7453277323980437848090) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 936859785516154954) (lf 109960357789828)) (node (lf 59926403915789) (lf 8486511163792654336024) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 1117002666804314164) (lf 59928551710733) (lf 59928551710733)) (node (lf 1071985919098699946) (lf 1103512759985618956) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10537345171) (lf 102263641554996) (lf 10537345171) (lf 10537345171)) (node (lf 34638307581975) (lf 9150449837458353291292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745107) (lf 1035951066443415606) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 1103509465343000646) (lf 1007725) (lf 1007725))) (node (node (lf 103914654638221) (lf 1008916276754251848) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 954868679756480552) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690034767) (lf 9150611986836148224064) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 828747003226963980) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 8265042159511796252716) (lf 15503777987) (lf 15503777987)) (node (lf 130307497435301) (lf 9150593983432754987092) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211601) (lf 828759099197227040) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 936849888300892192) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1008889885857480728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 8265060173910305767468) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041038983332) (lf 128657088397396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 221195) (lf 83566373568523) (lf 1071984267011932264) (lf 221195)) (node (lf 97318390292645) (lf 125354526933016) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 13690830900) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 936831194120192022) (lf 7315693645) (lf 7315693645))) (node (node (lf 14295441541) (lf 109960491499572) (lf 14295441541) (lf 14295441541)) (node (lf 12886417560) (lf 7822338307344378200092) (lf 12886417560) (lf 12886417560)) (node (lf 1728707) (lf 15301640246) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 1103509466953613406) (lf 2105533) (lf 2105533))) (node (node (lf 2214846487) (lf 13422362631) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 1116998268757737512) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321435) (lf 7822338331533634011208) (lf 15101321435) (lf 15101321435)) (node (lf 3309861) (lf 7674584201973245181964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3277151) (lf 7674638258362913259556) (lf 1204363)) (node (lf 126455515504774) (lf 900803493190074392) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436416009) (lf 8486511174787770613804) (lf 5436416009) (lf 5436416009)) (node (lf 131407143526567) (lf 125359358771296) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 864776899690758172) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 1116978477548240924) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1117015860944044084) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 1103489671851704356) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 102263909990454) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 8486511165991677591580) (lf 105015911276715) (lf 105015911276715)) (node (lf 14899789974) (lf 112162668904506) (lf 14899789974) (lf 14899789974)) (node (lf 2105537) (lf 6125057697579801018376) (lf 2105537) (lf 2105537))) (node (node (lf 12819095703) (lf 981901276328181844) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1035944469373550632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338081) (lf 8412724213885960978504) (lf 6510338081) (lf 6510338081)) (node (lf 3506477) (lf 828747003898052630) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3539303) (lf 999900283486847014) (lf 11074084997)) (node (lf 58826892337187) (lf 10200989720) (lf 58826892337187) (lf 58826892337187)) (node (lf 1044945627757707400) (lf 123151745204276) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835916005) (lf 1103464381204840456) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 112155286634507) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 981870486713958428) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 954873077803057206) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 1103489672254357546) (lf 2007251) (lf 2007251))) (node (node (lf 50029859676187) (lf 1105974) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1026915279751708712) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 9150611983537613340730) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 6494019600652427411464) (lf 3260681) (lf 3260681))) (node (node (lf 106113677910169) (lf 1026943867054456843) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 15704342568) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024067) (lf 116561923440716) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 6493992588950267789338) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3449251) (lf 7305793455477668479024) (lf 1122313)) (node (lf 8633913990596238000266) (lf 9150485864056349065240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 918839882200645684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245291) (lf 1103472078054785036) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1204243) (lf 981879286095626284) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8043618171436002656284) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1035944469373550646) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 114361558327376) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1116994971498381370) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 123151745204264) (lf 1581121) (lf 1581121)) (node (lf 6510321755) (lf 9150539929242110165056) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 7674737322161552801800) (lf 3277079) (lf 3277079))) (node (node (lf 87650737709102135901454371) (lf 15436177510) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1630279) (lf 1026915279751790636) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 9150639015030982262860) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 1044936278955327514) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3227993) (lf 828753601907441700) (lf 548875)) (node (lf 125355869642914) (lf 774702702281457688) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874311) (lf 112161729380396) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273252903) (lf 123159932829786) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 954846693215076376) (lf 8560199085085080240196) (lf 1269899)) (node (lf 95119232770189) (lf 9150638986443679940632) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 1026937269984591924) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 1103472079396962336) (lf 15906726093) (lf 15906726093))) (node (node (lf 116558702772370) (lf 116553870114827) (lf 116558702772370) (lf 116558702772370)) (node (lf 136352328261784) (lf 8633995046589074866204) (lf 136352328261784) (lf 136352328261784)) (node (lf 1744981) (lf 1117019159478976566) (lf 1744981) (lf 1744981)) (node (lf 140753864851644) (lf 6493884492663606050824) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 4228112411) (lf 1117002667811340360) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1053952271081603112) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 9150503904843137646664) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 7453250294686092181516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1044936279626416164) (lf 1597587)) (node (lf 57727112241189) (lf 1008889885857579032) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 8634103141776224976940) (lf 128106595147973) (lf 128106595147973)) (node (lf 1044962122311188646) (lf 128657893703776) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 918828892453707914) (lf 954848888546885643) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3154468903) (lf 7379472334386467536924) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 15704342580) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 1103503965503078436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214797321) (lf 112159514787894) (lf 2214797321) (lf 2214797321)) (node (lf 855787295844221098) (lf 9150611967044938924060) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510256153) (lf 116560715481146) (lf 6510256153) (lf 6510256153)) (node (lf 3195139) (lf 7231862342004387381256) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749213) (lf 1053958870366240852) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042054213) (lf 1008926169741606952) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 8486529204579442917448) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260721) (lf 8560009908611962896406) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 7674728331454972461094) (lf 13221601413)) (node (lf 102816082665643) (lf 8264979098121896673304) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 136347495350324) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020816129425608) (lf 1103473177297993736) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695919) (lf 125351036780555) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 1116978477548339228) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1053952271081603126) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 101166881923120) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 136347495350283) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 102258474123304) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357961242) (lf 7822320312737077985344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 7305703361494888349704) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938201) (lf 1053965467436007520) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111478853765) (lf 864785690750517292) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 119860458373196) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 909834889216999492) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 8412670144302153367576) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 12885426228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 1103478675124649996) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1466515) (lf 11543830572) (lf 1466515) (lf 1466515)) (node (lf 3959873587) (lf 9150422815860589019164) (lf 3959873587) (lf 3959873587)) (node (lf 123159329751244) (lf 1008926169741606966) (lf 123159329751244) (lf 123159329751244)) (node (lf 140754200461544) (lf 936853184352747582) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1279072873654468620) (lf 981890281211904064) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1441187619047604256) (lf 136347495350312) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321749) (lf 9150566950839874437184) (lf 6510321749) (lf 6510321749)) (node (lf 3244315) (lf 6051207673089068548108) (lf 3244315) (lf 3244315))) (node (node (lf 15235063971) (lf 1117021359509012586) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 7822257251347178405932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076771388835266596) (lf 8634058127770183745620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 6125057710773940551712) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 828755800930730020) (lf 1106053)) (node (lf 125355869642884) (lf 8264916047727113371672) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 8412670155297269645356) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214755541699262988326) (lf 9150612001129799385178) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 24740957921293) (lf 1053925885017407512) (lf 8560226107782356140102) (lf 24740957921293)) (node (lf 130304007577741) (lf 85765531172892) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1008926169741606964) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 1103509462792863776) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 123154631229492) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 8265096193911231774748) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295916741) (lf 105565599039546) (lf 14295916741) (lf 14295916741)) (node (lf 16040845503) (lf 828744803935240200) (lf 16040845503) (lf 16040845503))) (node (node (lf 6375858207) (lf 1008918473160097803) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 981896874993221672) (lf 13624713411) (lf 13624713411)) (node (lf 1827035) (lf 8486457146985404858440) (lf 1827035) (lf 1827035)) (node (lf 3522857) (lf 855785093665898508) (lf 3522857) (lf 3522857)))) (node (node (node (lf 872488965) (lf 3391845) (lf 828759099599880230) (lf 872488965)) (node (lf 26940786647049) (lf 900803493190090776) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 128654404042796) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498697) (lf 128658162139236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385035) (lf 1008892087766876188) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 8264916049926136627228) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1008908577555300406) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 134702523793446) (lf 1007715) (lf 1007715))) (node (node (lf 101715631349911) (lf 119852807667723) (lf 101715631349911) (lf 101715631349911)) (node (lf 855786745484361882) (lf 136349911810076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967241) (lf 8634058113476532584506) (lf 8120967241) (lf 8120967241)) (node (lf 3293443) (lf 8560027915313891016712) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293657) (lf 1117009264881107028) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926090784102505085681668) (lf 1035951066443415592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709957996704) (lf 9150620998433449492552) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424565) (lf 6494019608349008805910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3309935) (lf 855785095679164458) (lf 73735)) (node (lf 129205167038635) (lf 9150422813661565763608) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 954865381221548084) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080077512) (lf 1103486371437723656) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3288473613) (lf 136348770959400) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 954848888547098652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750412365) (lf 1008918473160097846) (lf 53331750412365) (lf 53331750412365)) (node (lf 958549) (lf 1103492971191943216) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 918836587893719098) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 116553870114856) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066907) (lf 9150485886046581620800) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 909828288926007304) (lf 3162383) (lf 3162383))) (node (node (lf 1008894837821505688) (lf 1035953267681312868) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125907840311429) (lf 1008900880973856812) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 8634085144969901506636) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7453250302382673575962) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014209030) (lf 3473789) (lf 936857586492899398) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 119856968712216) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1008916274136809524) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 909804098797781004) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 8412580074508629049372) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107603027) (lf 14630469686) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 1103512763743715396) (lf 1007723) (lf 1007723))) (node (node (lf 10537361549) (lf 12886040640) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389105) (lf 1053944574500093992) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820701) (lf 9150593972437638709312) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 6125012663782550487052) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 16644137080) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 8633941012189639344172) (lf 127007486189767) (lf 127007486189767)) (node (lf 125909316706469) (lf 8486511196778003169364) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 828753601639006240) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 8560054952304818077732) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 9150359763266782461976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 8265123224305089069100) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 9150639022727563657306) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 85771235524636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 981870486713860124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1117012562409111604) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 792723702625468452) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256524826167014998022) (lf 1105972) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 8412697168098940895260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14966907031) (lf 9150485882748046737466) (lf 14966907031) (lf 14966907031)) (node (lf 140753462083774) (lf 6125039683181291503624) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 14966595743) (lf 13690830859) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1117004865827602472) (lf 14161600707) (lf 14161600707)) (node (lf 1827023) (lf 8412697192288196706376) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 936849886958714892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 882806693175001126) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 1008889885857595416) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107132035209) (lf 105557411676212) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738633) (lf 136354877866086) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 1116978478823964700) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 85765531271196) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1116994970222805046) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1103496269055787046) (lf 811059) (lf 811059))) (node (node (lf 12416393353) (lf 123154631229494) (lf 12416393353) (lf 12416393353)) (node (lf 12953559213) (lf 900814488306286632) (lf 12953559213) (lf 12953559213)) (node (lf 1549291054011318296) (lf 123157785346106) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3383707) (lf 7231871349203642138632) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919787536) (lf 14630838362) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 1035953265466703912) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 8043735291414593568844) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 828750302701420570) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3252619) (lf 909828291610361904) (lf 1122439)) (node (lf 129205167022243) (lf 8265042148516679974936) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 1053944574500094004) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261609034) (lf 1103496267042521096) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957257) (lf 94567328563244) (lf 5435957257) (lf 5435957257)) (node (lf 105564995961004) (lf 10469425180) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396644407632502259728) (lf 1117004865827602486) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007253) (lf 134702926594110) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 1053944576715079738) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 136347495333928) (lf 12953575583) (lf 12953575583)) (node (lf 122060489244826) (lf 8043735284817523802176) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293455) (lf 1071957875511640072) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 15301959780) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 900814488306368556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 125358016593996) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 855785094605422618) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900803497552822404) (lf 102263909990407) (lf 1044946176573243466) (lf 900803497552822404)) (node (lf 11068262641749675245580) (lf 8634085116382599184408) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 954875276826345524) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1103469879702585366) (lf 1941613) (lf 1941613))) (node (node (lf 14295441555) (lf 102263909990452) (lf 14295441555) (lf 14295441555)) (node (lf 11437512784544503578662) (lf 7527172387765978988572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 15033172022) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 1103512763877933126) (lf 893021) (lf 893021))) (node (node (lf 12684861581) (lf 1008916277022687304) (lf 12684861581) (lf 12684861581)) (node (lf 106115557171361) (lf 1008911876090232872) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690034719) (lf 126456722931776) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277089) (lf 7010456379322219577356) (lf 3277089) (lf 3277089))) (node (node (lf 29140078370853) (lf 8486204919017992585240) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 109962706092076) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041039229124) (lf 8634103163766457532500) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244369) (lf 855785095008075808) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p35365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23405745ff8dba17fa303c6dd0c0d180e36e86028c0b1b7430245198dbe1462379c6db0de5428e04790a282bf023c0af415d811e05728fec135235108a60318228a3f71c9438751f98596462a8fbc6930e1d47d6030819b026e04928d2d1a500dd45760cd8061026245728f9c12f037547c62ec8032859b1aa416651ef8f721e9642c87a4a3db1a5c14e51eb855a03841b482d680f3018403c51e984d645b28f3c04b02151f3e41487cea39701148e551e5810a035c13b803d0135478e01783e2a3c303b401951df840642b28eec063033604928edc1e923b30b248b351d783d2084a8eac1230a491d761fc8524817b02f43ae8855104e1602858c0912161431e02490c6a3a7133c31851d18eba02f203cc13900f1439602390e4a39f130c06851cd898a03428bcd179013d472e0998078a3930afc17141b986d206e28e3c7e50e811fce3f387e990da1fca3adc09105720342235c09308d51d5e05e87570eb621ac42f87410fd201c400483e888df024c23751c58ff6137a8e1c063057603428e0c41d09b546fe06782e080230bf400851bd806e027a3cec7450f3946ee2568057072610441f551b7a36e02f28dcc7fb09b946de3ad874500e5047e02b8129023d46d60758112a367032c170515b8e8a1ffa42ec75701791e36439885d0d8508763a287ac823b16a426f401180ae0474414878d043a0044003915a823b015c3a48769023946c606582e2a35f1d7c3b751ad819e13c23f1c85f0fc546ae0f582a0a35303ac8c447ef8fa21fba8bcd1790179469e0f5820c8eb31d6405e51a5a30e06e28d1c05701a6026c03891a18e8a1d42125c089049544ee16a83708f9344ec3c9479f90e61f223aac79f10521d528bec08d052645f28cfc8650fad467614982e084430aec110519b8dd64666380886310e621c28cbc7b90f2b21643ca5195827a0e2240bc873102d450637186eb05fe08cc1b547c7a2821f1a432c86710c9464e36c82eb05f11cfe1b5873f0f8d46460e88388a31f0bac17b518d8c6a42b28c5c4c701a1455e05f9156a3071b648c1518980c2069c092518385d6460a3ccc86b0f311e2e42f878aa30f1df43a2c85f0e89461602c811ea3070bdc89c831ca30321f43e3517f8db20bdc8a586ea80f7011403d474f90da1d3a85ac6c30e0242d442d51598d86456441a517d809a02a23cdc86d0f3545ee0e8838aa2df016c8b751798eae21ac3a651778eb602f28bac0bd07d61d6c8b9c85f0fd145c639c82d8a2df079410f411d80de001408e47b1808e01f23b2c093098203423afc85f0ec90b6e05e875f05b61ce639c87b0a2db02340bd91568ec321ac3b0516b84062f6a8b0c05922c145a6163916780c608828b2c7e50ef1458e32482128f1321ac3c4476d90da1db23f2c86b0fc91cce05e875b0e661fa41f44161811e05828b0c0e922bf02f43ad87330eca047a8aec0eb0249456e08e806f0ec221ac3a0515990fa216a10bc091042d43c604990f0909721cc425421785860992107c20f003a085a0b1c08f01e6058a8abc04b015101fe02f807ea2ab007c018820ca1970124865486f90de1c028a9c08f02c545461f385248f8b1b7c1e385188e7b1cf43e25139a2721f1a378c6df0de107d60f981f50da1453e36d864b0ddd45360a4816aa297218c3dac8730f691cee432873b0fae0daa8a4c2cf06d520b638085ad105a21c28a3c7d906d91f4e87980328e7f1cfc3e95145809a08428a1c1b706d9450639f87d306d944fe1b68301227b1f4c3dfc87d0f7d20b6439882c8f6f1edc1b6913b8e761f5a89cc87d0f6544de17c90f58e0243d43db513585d2086c17f51338ee6201e4338806902b205443e8770a26303e4368512f80a20842896c87d102944ae198833305e2098a894c773224f219c3db5125805a00bc2ee512383f20b1413151218d8a42f288fc2c304c144761608262a2371a4c1e984a0a233006c01783dca22f07b40f58334a22b0cc419a809103d60b0c131428d83d60a34130511386b60cc2888c05f00f1433e1ce90cea21f024c264839d08dd443609880eb0215442e6ef91099bd218d46f146f58e521bd23d5c2d90f1221ac3d5510786760cd2882c72722070cfc3875101884a10347b4407b80be04ec03d40018012001400084af081a0fa408f90ff8fd61d9e42a8766a1fb100487dc61d0da143e606180c9006543de380883921eb219c43a50f383da07bc36850f1899611ba877cc3b21db0cec6a650eb89a60342874c6cb0a45439e39586f4a1cb017c0a08078904321ac41050e3826203ac08650e1818a076203ec05f087e01f286fc6db0de143762d890db898a13c286cc2e321af032c0ec50d580be01f2869c05f087a01f2868c4db0fca21ac3fd50cf8126132423345af8b5e1c3a862c093072e4312866c4c300ca10b41ca8400a197017c21d807ca193017c26184350801431e02f843b00f5431624684c108cd430e380836b10e221cc3ea50c18d2e1b1c85fc3430e1d42f61a0870ea17715ac37c844f0d0642e62a690b78e02205485ac87d10dd42ce33390b1858a0992857c1f104c142b636986eb0bd642ae431883790e620da854c6f90ad6113c2a950a78ace153a852c4e701a1428e07d815ea1431b2c317862b0592088284fc5010a0600ca84ec685178d426e37d82ef06920c6a114c1f1058208a284cc21b047d) (ReplayFast.packedGroup 6 0x449c3eb531599624c4e5ae864119514c461c592430b794c3e2e085eaa61b20ac41a530b8e561c3a08ac0ed02b9043e08a801b021d4c2632686eea60f146436585fea60b13fc3e2530389fe1462146c2c505194c0639592ff860a437a426c39d08010f9641c884c87b70f6c00f83e4a5fb013c24a92fb872e0f7297cc2e90f7a0bda97bc80910e14bd63c188490cc14bce1e98604a5e3117c94352ef8f96449c8c952ed84ae441a975c5cd0ce94ba60e88386a5cf117c2ae52e58eea21c2971c3a90a314b860ac855ea5bf174401952dd8ba2173c01952b98ae64ae296dc4ff0ab94b660ac92d78a0a157a96ac33b0e1d4ac62b492b0a5a7467c1b652d1838a0342967c2cb0d5d4b363d48282a59721243c152c9868e0db2963c2570ced4b1643782eb23020c7a961c5970e394b0612b832ea57f0bac18f52bd83d6098a95dc08b01124ad295cc087010a4ade0da816ca56b170c33052b3899a1aba958c4f70aa54abe04680d0a55b006c10652ab868203440468180a553013c05552a780a2084a952c23d25470e4c20b83eb238e01ca950c19f23994a7e36e8212a53b174c33a529b8076102c1f59299a38e01c2833c4150842419a021c04301554a5e15f84c70d5d4a562ca92938a0a1572948c1a101e60572947c697094d4a362ab90a2a5170af41705239813648e40dd50d38092434a944c135024946961b4818923494a1e28285870ab94a16076819902e60572941c0d9007e11fc04f52358d1a48d2940c15d02c203ec2ae527f807201ca8f8c5db23e1189631286d0a4fb1774368527b8b1a16d21d0c3a1073e1b4293cc4c3080149de27e8518a41f0a5c907527589ee1532939c26b041d49c62178400a4df12c43f8526d80c2069c068526b8b62076a934c5fb0cad499e392858d0e39499601b841d08fe498e0389261a342027292fc0eb026a042a92ec1a90249496e347867aa4b344f41b552578d4e1c6209cc1392312006c88852558b9a17fa929c1a7057a0ddc1b252518ace1cda927c2bf05bd49361589176a4971c9c38d524983560d92923c2bd05c549161ac80d0a4870af40d591cca1d706ac87552418ba619ea91fc4fd0f8948f62d584daa4770e3c1f451f9834e01848fc52398e9e1dea91bc03702ce4692875c2cb21d548d62e6867a8eab00dc0698754a4670bac18d523188fe0272917c7410ec20a7a916c2f70f6a1f541b5522b8b5606ea914d0f304251cd63b38734a44f130c2755225a30221ba911c39507b91eae3d5805aa3731fc48dc52218bca081a90fd117041946be8c291af02994876394830ea4370c6485a5219a1e6085290bc4d1072a10028bcc0dd084e45e290ac6c30f65484e1b282cb0e3148461c783eaa41f1274056520d81d6049214fc18d01d2461214dc29f0e1a0a6a905c20d03de19ea904c395085e0f82903c7fb09b54816347870ea40700b410a5201a25a15328eec0f10da1473e24d80aca3970e541f051c18d220a823aac09b0eaa09328dec379060d1e763ce8072a3471c043ed836c87370e6c1cc86d0a307013414c849f015945e625984dca2031c8c86f50fd8e4a163438c50a78ec2461243ec2f710f70bfc43cc7bf0f6521de09d8875808a4442439c08522f121b603290fc90d7037c8e0411d89620472433c0852345217e03291ce823f061c08f485d810a46f242dc6fb23052166028820c8cc7109c880407380ae01ca037c05700dd01d602b807480e3015c038407780ae01da330c6f70cc5197e37b86608bdf1bdc32f45518df215422a6c6f90a9917b636a85ec88a71b542f7414b810e052a04fc085013d0936044824c829b021c0a6414f810e053a1f6c05d07d90fae02e83ea8137021404d43ef8116114a1f4c05d07d1087e02e83ee80b7016c10f44518116114222ac08b08a90276042809c85f31b6417c42fb8db20bea28ac6d70a290bde36c82f68dd71b4c375431b8df60c6a2a9c6f90aa5153e37c854e90af1be4853431f8df60c7a18ec6fb063917c636a85f08bd31b542f445eb8daa17aa42ac0612395213e09b91dc8f87219c3e1479390ce1e4a41cc867107120c6439885a8e63217c398480f90be203a3c2c85f0f091fc6435885c8fbb21ac3f847db8fba1f6a3e6c7dd0f991ef63ee87bc8f531f743d447978fba1e5a3bbc7dd0eed20be418882e903b20c440e4809906220223fcc8310ff11dd6418877490932164427484590b221123fbc8590fed20ee42c883a8d8721f436141e790fa079a420c87d109120ae43e88408fa31f4441548138fa2204a401c7d1100520a641488568f0f20a43c3482790aa209a408c85510211dfe42a877e8e5f21b439747e190da1f82380c87b0e0121c643c870090b721c4380478390ee1c0239bc8750e011b0e42d86c283cf1e0c0f340158e6e005239ac73500291cc639880148e5f1cbc00a51a581b6015c8d251ff80864442110c0630441463e36c918ea2470244891511d8122447288fc091223d1bd636d86f4851b024414650e78db6439a233c09308cd02c604680b0815b023405646018dba1802234c09308d111b6049846c844b018c112422380c6088a113c063044d09a6048826884c3024413042638122098a132c09104c942be04890ae84cf024413346ef8db61bba859c091216510060328400824b0184092408180be0202055c08d015502a604680a8815f)) (q (ReplayFast.packedGroup 6 0x42a7bac5670e01202e3de880a92f30234048808f1eea3f141378fc692db13fc2b14951839a0c3246bc341011a0244047829b0702060242dc019005208321a7cfc305fa3e920a3c0bf011a009c048812512c625b40a3895112f20d3c91b922524a60c1446b8925117e27140a4885b03fa07fc14d88f6a44b25e40a3887f13ed3f7e01b806e869f009c05f8125026a21fc45f808d011e3f7c8ae834e92f325440a3896d12c6009c05f812501820d9409a89789fc30b8c14d461b8c361b424bcd101117e023c91b89c502923f7a4bbc149138525460a38963004e02fc092897712a21c8c09a90de92a325441a4897892ef1c9c4bb4e8b8df60244047831f1d1648927e4c33f011a00640488029220a3e5e94f82a292ef02fc013812525fe051c4fb49718f0620ec2f4496f854203041714945896a4a8a48cc0190052084a48ad2cb0cbd242e44f86ea9207267491a899a91bf05244de48db8df620c245bc6fb26c522b64ef868113d9228e39681d3114d1cce3de8732913f1cf44344147817e48dc4b68963022e03048ae8147068e0d9439388a7115a22d427e85190da61bec44f88a3127e23ec2b681490a6e0bac18e892b0f9a0f1c1e68701125e1a1c4a1489f8da61bec177936b113e245c2b681490a6e0c7448387cd078e0f34380890b0d0e246245ac0270032044a458c6d30df6159c29688b10292489418e48ad92724dac48a48a78b1a16e20a3c027246e1b4c4b689630df6006446f8147127222d44b782ef067e239c089891509fa146417c87bd24ce26e42b985370e0225ec3458689078e0f346e64147828e258c4b688a302924dd44b68977004e02fc092813322ba04d4093801900520bd408984fd114d226e04980910d0a1a249b68944828f237c01380bf024a04cc8ae8135246e25b44b18127022e226c0a3856d029222b445b8f970a6e499c4b848b7822e02fc013896312da049409a88df113615b40a488ad22ba240a456c0bf004e049409a915d12c60bbc46f896d12ee04cc36986fb024e0064014833f05ea044c27e8519114e44dc04780911faa02347be80190052236c04c827312163f241e98214915313c425248a7818600ac0478f971e36100c21584151fce21b47f0489b85de1b4c37d802700324ddc453833f1136044c44f84fd0a320be48939267116e159c29b873711521a2c1e388aca6ef0d249b5889e91bf4ddc38288dea6ef25b44bb915d004e02fc0928135246e258c08b870f070e19fc4b793751206227c453834926d5240e17792370da61bec0a3856d226e240a9bac6d30df6228c47d856d26e70bac89b496fa2ba009c05f8125026a25b449c896f116925de01380190dbe044a46fd23711be25da4b7c14712dd25de8ae8027017e049409a896d129622f40a389770e5a27527dfc3491f7d48de049808f205714142b14fe38a5a22c246fc09322ba009c05f8125026a25b400c808f022613f42b188df11f6227c0a387271205237e049808f017e009c4b68019022613f42b18519024a04cc8ae813512c6049c08b853711be22d449c81471f7f1c9c4b748df85d61b4c37d808d0122159c46f86e326d60d241a982f90f661ef43df88690e020c0c3758f97062e3e347a48ffb046a48da7cbc093011a02440478fbf1fc63df47ea8f1b08fa035413a8edf806e01c48d0885c91bf0bac37d808d0122228c4958149078e0f3449789430d0e21c439b8775224e05bc17b809903fa0a8c46f496d92c6009c05f8125022e0234047813520563e5c9b9896d0e0e3b7a9b9c027017e0494060808d011e0d949b8c34126df07340c0536da46a250a9b5c6e305de0be443c8300a6d3269c29689b8a41726bc29689ce92db25b41a081cd070d3e5e046808f0e1a3b7e8ae818092db04147cb834320ae25b476f870ea0af023404781cf03013e5e4a589770dc60bbc04680910692415c7cb83010f821f0c3da87d706d60be413788da92db482c296896d069224d2905c971069224fa815c027017e049409a896301824da4386870706860d041b28093011a006404890df12a225e447b834920ae3e5c124827313e2482c8155369a2ba4d9e046808f03014026135900381820b827ffc6f9106121fe39590de8e6721a43754147811a4d9c1a78349028e25621a7cf9702ce3ffa0a3d367028e21fc049808d01060d3c933895b036a3e0c802854b201204cc28f8f232006034c29b8393096a1cca9b3c08f1f7e3f7c0da834924ce256a9aec2bb26b94d9636c87b5106209f417d53638d0a0924437918106354d86381935f83ee07e4368535d83d2088a9adc0ad068602aa1ccc39909fa0f8c32483dca4e30e549385359811612dc3f85357851202b29aac19d01a14d4e249870ea6a30e04172534f833e03429a6c2b905c14d2e26184eca69307ac1305347833a0af41bd8364a68b18fc6da53438c7618d46d850aba1561baa99cc06126714d062e18452a67f4cac068808f06694a6694c83e8a67b19f43478466a6771ca418390dea6730194293533789a21c6299ac03708ee0272999c05102214cc632e83eea65f0af41b2532d89ee42ea995c09105860342994d10f219e4c9e3478676a64b1634291532381f2454a8afc05922bd092e0f1827304954c863928718a63f0aa40f1826d04994c7625e860b07d52136264884ca637068c19582c306c94c66195911ea62f) (ReplayFast.packedGroup 6 0x1844e5c4fd0a4924ee49d821b13954dfe32684f0a6fb032432584f09e2f04ac78b4f5384563d4a9bdc35b26f30ce41c448ed83fe080c47653778e461bc29bac06d1e454dc6031805f1e7a40dc11b900ea6df08c41169020a6db24a410d8982a6d3019403193638b9618ba7cbc70b1f2d44fe3a387eb08220fa40048070831f06340c7913ea64b0cec19852fb86520bd2951c38f080e0fa2929c519022149061f580bb00b51fd63f187f4a44b43e4200520b89a210028f1c5d30cf9464624a9133872e119a881c55722a541660fa9166a0130cf43874ffb8a0e0e943684fe38ab2433a7eac17702293f4e22b92949f970f6402886049f8f3ee43684fc3a4ce43f4165858d0e4a1b843718d0d1296251c35580d1033a16e27dfc18101da454a7dcc4cd0cda0e94234488f8e4a229c8ae888e9f4f4b442dd481b9092206a7d2c863106e17a27c6c81502d93df619c870e9ef71cb48814f778b8617a2745c5050aba213429449ed8e1a1c148c849d5833a4caa4e7c70d1393060402580ac851b173491a828d0ce926ee22f84a69173172c45c49b98c0217fc02a92fa93571734128867693530d0c34b80a70541269e1df83d1006526760b891330a29266e00d91e2932b1a2410082d5050925de02780b092b7024c048924092570e0c43f892a919b1b644664939907e1e5c11f492b818200a48b383830186024c048892b0ca248d4357894b11aa279c4f6821b126b40d4821865d209524ae49580c10052459c1c1894b11aa279c10d904892570e0c319892b21ce23544f3863d13ed24be39586ee925718cc060802922ce0e0c87389f711aa1914320898d13be245e2e588fb87f218ba479c73711af449c17b4097812e258a45cc6490bfd22d637285c5216909d613b8f8c812f025c13a89f69163170436a90b49113024c047856086a300a48b34275870621fa04bc94b028e0e0c479809706a2222445e88fb0da6030404680910052023c2b6814905de1bec7ea8f7d1f4e09d438087cd063a0bf48b38fce911f13f4992488991e6025c1c18351117a22244da82490d0a0bbc0468027003202442bb8e8b111e3e340b38ffb03a60432447c2ef0d0a09242bb8e8b029248dc4dc488991e6025c1a888bd0da61bec0498091111e26a44e78577246a272434487010f7a222448b488f91e6025c1c18351117a0234047888f135e151c4ca80991efa052446f89a6911f23cc04b838306a222f4046808f111e22c44ce80991efa237c45c48b18e5a14d42988897130a226e0e9889189d216f2447c8f3012e0d4445e854713420e0c046808f01323df40a488df1385151e0498091246a023401580190d1e3dea1a8c8e113a9025e479808d011e025c1a8854726e2025c45e4889840a463a2a3c96d0b461b4c37d85470ace223c38087bd0a76464c444488f8186024c046867f0d16235c2538f770949151e29d889086a33f8c2d183510a5a223a1a9c34126cd0d46046808f26e1025e47986d30df615cc2968097113624d4380896d0eee24e40a484fd0ae614dc49587c5125e0d3e04c816e812f14b42b981650b4623cc1c1814705de025c344835106a648dc9b48149069e22c21a9c147070623cc29686d30ae61bec04b86890e021f341778353063a052447d435392da25dc0a3838311e614b41a88573012e0d3e1a388f305de1a2474585df028e030404680190052023c393871b0d42088c108834e86a31b4c2b9809705de1b8c2d1835112da0d4c29b88b486a71bec344886f10820bbc12485c3116e3a2c32f834702921a6c7df871a86a31bec344886f0126023c4d782490b863a2c361814909ea158c4d340978ae6168c36986fb012602340418091011e151c438882f0a7614dc04b88b5246a26ac4c0896d09fa26ec3e28149133602647be409785de15cc12488b71faa3ee47c6905906a60d4404b816722c212b425b85ac916b0594046808f241626144b684fd11721f144ad8f7c8a8f024c04680910cfe1a2c34288d713be48d44d783d3094d0e0e2a389f7116a0e0c4794f7b894e129427483e09eef0f1c27843839eee0e0c19f894b1ef63dfe34a86dd0e1d3dee19f808d012200a44ef92a705462354371867f0d2227b47bd820312453dee2e188d50c8242b27bbc33f1eeb023404882a105361a5448c4f6d8bd6266641d87b892f30ba417c48b5916a258a470c341011a023c470495b81322672481c8d50c82277a1a7c90304e60d3c7e549039eda3ddc17e8f7e91d7074c18648cda1ea463a45ac547119a23ac45e8149116a23ee4b689c291d709ac00c802911f64024475820d12f123ee060826b011a02440478f7910b63f1413b82e11fa523ae046808f04e609b47bd48e78b8617aa46fc093011e162c2b048b991be22e2470c1d10301223e447853b1351235e04980910d0a1a2448148cd86820234047936f0619151e39583051f4a0d049b381d111f6248c182834126ce07441c0872b0db61b6449f896d0e1e19fc2a388cd11c2239c47586fb2326159c87a48cd803200a446b86950425151e33f82e90db20064014826b041a0be43de89c30df21c0404980910ad6159c4ad88cd133207fc3478979139e151c1249018927f009c00c8110924f113c2a648fb804e006449388fb127e1b6417582f90f7a044437d86db12da1c3c49c867f1ee925b6049808f12d93e9601383050032))) (q (q (ReplayFast.packedGroup 6 0xf49c94409882e1022932c41526f90a36386828ca463073c2dc51458c6a4d12891c0d92461444e15e9354914f1c9445350af81b2499208ec0e30239219e01b886688a312b4228501d834a4e824d5c69113554066340934090bb034c42e4fc58672444a756c68d25d503ee0d280fa9cef1c8c3774e6d8e52437a4e3c1a52519234e337912290a31c8c38d47a1858242ba141c579132d05b649086d90cfe022c042808911a61a4434688f113ba081414187a9138e05b473b870082db271c469868d13ba24844288085011619fc044869111e2081414187a123024b2c4b0912d0cb211c40438e6d1fae40640b6804d0af602c42a88159138139b64e388d30d1a27744908085011619fc044869111e2081414187a123024b2c4b087a90db2097c8a28ead0e01271e469868d13ba2484042867f01121a44478820505061ea436c866b138e39b438049c791a619ac34689dd12420214045867f01121a44478820505061e848c092cb12c244b432c870d010e05b42bd8551138215647e29117228905b604580850cfe214404488f105061e9c3fc848709aa1e848c092cb12c21dd43d484710db227ac4e3816d27d6270437c870082db021c0428089117602c40b6804d0b5240729f8c46b08d200c41d192e104cd4fbe3828718a7db05642b053eb8e1a4fa60ac93e78abe4f963678334a597021c04492be93d71c142da48d393d6234c49052bb89a6273616280d091a71b644e686f70cfe23c43c1808501121e9414181ff11a5273637b867f0d2a277496592ba938f19fc0428089139a1a4434688e9138e081414187a327c7449c17d53e190ca1baa9efc1d10b754f760ac93b4a7b7191c37752cd83d2459a428c8510d26267a428c9dd0cfe021404493db133e1a3c4f588f1257608149668850a7b71a5c4cf53d986b61c6a9ebc63904021a2498742bb8576089a9eac02d0036084a3abc7570006003c94c53d383d208929e8c3a124f14f3e2339234a79b1b3431753cb8b9a1a34300533da67a19da9e4c38f07d94f1e26682c50ce21aba9e2c5050b2e14829e1c59725ad4f06392871ca77f014408953bda0fe421c32e905aa7774eec71b86871bc94eee34186811bbd4d0e5438a69076229ca881c411084536be6d993431b5d03ee07d9102a773109c2d584dea76f01140758133021908460f58210a76b13fc2af53b3834a04528a6c56d22994ec6368839b272f175c0194451872211cc228511d8c3e482a55cc1f1223926b64d68231272d2a4e54993b11552080c55c53b183fe08045654a9395262a8c1028a94a51303ac94453af84ae0a729d6c1cd06821c9c1c353ab809210f403f53a98d0e17a27d2c6e10b823e9437553a785d242d29d2c5c10c6a1bac43188370f1a1bf42f453a38ea21e1410353a18ab2057a9cfc6c70a514e761068604a7371c942de527b8e4a49ea214c1952309108e214841d0846425a214d08b08524232008c193002105f60be870ea7331d3c04d5397845a40929cac47b013910262078408a72709dc04f53918b9617fa9c7c24921354e3603280610d9614a29c3c7bd05f5452e375914b05f14dfe209841f1ec14df6210842b21194dc6344820505f64db64cc85f0a2df0abc8b7529b9ed2101c7b2522da4ee044a90ac12b030e06fa8b0c73312f126264c490398b1a4ce2808c6a10e3526264c489d09ff31ad417c400b8fd645cc3b39177001646124c4c5a313113d4e3dc8795048110262048f629ea3170c34085ea9e8b172c30049e38d9614924ebcf531e8926fe32b86550b961812159c5c10bd1004615980109313198c29b852b270226da4c1c7b505f525f622f8674928f1a5c05384a892830e4c228493b831a458248fc7b505ed246e10286890be123e601d807111db0ee43f0874291a31d043f283e88cc723449c388f909aa019402f88ed0cc61124325891a91df0ba4916466391da23e4063806500be005c01186630426262420684271e6208ac1718f4e8cc7019402f88ef0cc624a410d9369130523be323891a91db23e40328063128e25044eb88ed20820c1c39186ef11de25f42d5813d1ff123be06380170046193410982e3137d23b628784d50dce031c032805f004a005c011893b0892110c32683e304260b8c9b886ed123e031c17180170046084c9b88307024e25cc06382e3095e037c4a3806500c60184292913f1022150c2d588ed046e0b547f788ef21824382476c0631fea403487090c111d9276e1c7929a93af1c8c37789d70c9a24ea4ebc05f00c6005c01182131e4e247c10189da937f0194031805f1e8226b680882372071251e032806300be10342138f4091f34ce49c388f912834e044d848f980ca018429288f91277262429589d091f31c8c46886ef11f22504325894713c6165c49d494180ca018c02f937f0c9a3d0c8288415131124ee37284f50dae247c4ed89bf05d2080c2e086f9242a0bda47cc94113ae23e449d852b270226b247cc64711f1275e304821b127614ac9c089309283275c47cc0170046084c06382e311f208b41188941204d275e323864d26d923e606382e300be005c011821311f23cd44a0d37d1237251c10d89e291f3017c1158f5126fa23e410189410436275a47cc8f90436246a9c5c99905ed087610e82d8a7130c1c8805387a2020c149c2537f81924dfa9c2c021002e4e0e088938180ca) (ReplayFast.packedGroup 6 0x523ca868fc71c0d523e1e48e070a5636e27e3c56f0db252247e34d139a262f24959c1ff28b537964188b0f8faa0dc24f4c32513d2505c71792b3161e543461b8b331bca360404c93eb836a4d4ea808170a5671a4c9594fc792f234424f4c325067a27a40ac855f0d961b3c88a86050d264faa4f4ce2f1f8e11ac266950b13d14ace70392b3069d3f1e34992b31c5e27a6703834f8a5a3902192c6df2a1213fc2af8e2f2a2614641a78e410e461c747e3832526a50d3ea8a84ff27ba157c28c8145291e0e5c1d4950709fe1b7c0498e37186e27a41028fa51c7a545c1ea8051009e0d3c6f28e69813239a2a8bc03305e24ec2a8ad3dd1665544ea8484ff291e1b7c98183d3072e0f6423490f92a230bc42e886d09f8f1c8c38e950b06523f1aa87c27705f50d3e58795070db221c43ba8de5186e0d3c599550d9bca1a2c61b4b0f8ae615c4587539187a61462959d3912565542e3918718a5671c8c38e871906c24acaa84d10f09fa1482a83ce370d1230daa82c3d324ed247e85688630d7e247a6d4c6b5271529fe3e281051b5214f453f5503a5c6114aa80c6d90ee61ddc893870129ff1aec17c53f98ae64fe2a7ec68929f52d161028203168937466e8856b0ace376a6e8ce110ae23742a7dc205185d53e610294f784062d2a054c04b015153d6a7a8e110ada2caaa7ac5670ae62c8aa79c865291553c619a83310586098a5a1cb43159215b464b4b438ace15cc5634af5840a2d0a579caf30ace2bd28cfc1b5233d53be366832ea9db0804a3e54eb80a60f7aa73c3a929cd53a60ff8bb4a9cf52d480c54e59eda0bea8a3c775228d5386a7085710ae62c32a71c579154153866e985791649537ea6f8c830af22b22a6fc5710ae62b0a617c6d9185d504ea098262a9bb304c2b38c14a9931b6467294c917c52c5658a85670ada2c5a58acdeb0ae62c5239dc73b0dd542ae34090ab1eed536e16a88ee967b08141018b3ca1ef15dca6d4829a1ee3dda3f6c8290fd9504e2e89412a9ab1ef4a6a54db8ad215bc58e54d98dae42daa6bc68510e1535635a82f6a9a715a42b78c96a9a315a42ba856f1b95533e12282a2a99b02640b854cb805a098aa64c20528f9531e362862aa98b0b9c19a53f18db223ca5d2c1ff17494fae9f593f1099a4fbaa61c1ff175153061b1871ca31b1704370918ca97f0ba437286c2a97b1a043428bd8a9771b8462554b98dd61b84a5bc52d19454b7e303860107ae4b7a8a4c347229152d64cc82faa96707f49f154b18ab61b42a57cd01294a30b297cd2f9107d528619e8159294152b604a8170a9570fe429054a98dca1b5431a919aa9171b84a4554a783a616e2a52c20528b54fa619e93e8a70f4e1c38054a3840a0bea604c681181152862af8ddd8d8e1c3a617d2f90e01303661786890d0e3032617cc2f0d163772604c6850d063022a4fc09910e21fe4244549d80c214a2583d49d293e2c1c2b88b16a93f15cc2bc8dc0a93b15d42b785771615526e02680aaa93306d48d1483d907a20fc3de8809292a0bdaa4bc2cf05394ade26085b486df1ddc3ed81b50676441c1978145068e4adc1b78095059e0a82a4ac6c10a29524e370863d22c152460fe82f6a91f14340ad855ea91b080c987548b8c6a1baaa44c7bb0f7a202438086b90a29521e3438fa4a85f1a0ca175485873a13242345483888201242245481a20e51fe19781a302bd51f637b85c30d0251ee87b85eaa8f3123426085190a0213fc2375477a2ba149aa3ac4c109e132e68c982f905d232e25dfc6450c762efaa39c093213e14641cb9471820200caa37c46f098212a2a36d46d1b4e14f453d546d8a6e14ec53051e1812614641cb91e0a8d70cfc98554698da61b546555467a50a16e2a32c7230e39263e4c4898e92d326244b45463937e181aa30c0cd0249517e15c8268a883032c0669440a8bb00bc00f8110a8b70ba417b54598792251aa27c025289d515e36d87290e1d51562838032a8a70b3c1b852b58d024ad2a28c1c101a1513e064846ea89b1c9c38c544b8b9618c29b9c6fb0db24dcaa24c515288f202441e5445a16e4ac2a21c3a5072e17faa20c269006211baa1fc52d0a6236aaa1ec3c9117150ee0d080f302bd50e63db8978a82f0d6ca0b4ff990621cdc43191271ff21baaa1bc4cd286b3fec23752f58d7a4bd2a19c1b502e14e463239390a5ef4bdc28a50b58dca42d2a18c7b305ed50be2e292f4a85b0494294542b80660bcc8ee542980aa084aa13c1b5284b25e498b8370a84703948dc54218b86477e32091dea33f0dc48cf86eaa83f1a046b8541d803e084aa0dc3f92789506601180c704d1505e393871ca6171b6c98548b585d222d2a0ad2bf2272463aa09c1eb0c0950461e48604a81f1ef417c540d87ae502e1058604a8131b4c36b8c94a80f06640685405a24e25e2a01c3d70951500631d8e22a5eb1bdc97a4905931224129ffc52b0a5a36ca9fec2b905c54fee89482faa7271b549c953f9836a05aa9fbc0ed02254fd60da8d84a7e706640ec53b98d0238029c9c6f70d024e4a9d7c6c105f14b1637d92c4a727170c97a537da52214a262fc6fb0dee317a9a2c52b0a5a31f29a0cca90d0232ba4cec57713394a9625a92a4a473035491c52eb81be4ee27d2c6351f493e5e3848f96a27f037c89f51f381b647ca881c4d522054b2e34893aea51b)) (q (ReplayFast.packedGroup 6 0x1cdc8938d13187141b64b48e089807031c6018969102e544c836852d25e94e360f59530a5eb25a46f8506d8db223cc60f8737224e33bc17495089807031c6c38c030a5a41b285bc5cb0c0541b6717832509ee1be436c8969102e0cf4438886f103a21046ec844f21520514aa8906d0d661b8c37085ef19fa1a6c324907387f218aa836c6d90df221c440e84f72152051485d857b089e21bc19e906d1b8a37e467e506d8b8a50bc3618245298940062a78fc78af61c726fcd5510c920fe4317852115724f92601c6f912d2205c19e8c031bf23f1c80086f920da37145f1506d889e1b6437c873710ca449c437884110e220743fc8ceb05d21b8c17b86eb03fa122431983a90c06181c2df95510e0a17bc0a2869b0aa215ec38c500198061b6460c8ce905d21cdc89394c305ed3f1e4b48dc69bf325a46fd4817a9a2205a6c3cd8712d24d126dfd5410a99361e06389691b0e36fc296955e9b7f38cc47994d1064a3714a4e4d8792d2361c60188171bde36fc6768dc585d244da6dfc5371b31122622784850912169413992f50a99361e60188171bde1b646e08dfd19c6364c6f58df90dc6113c43888310ff2218c6c386ea9807300c34586831831300e6e286851805361e20f8fc699f342dc64dc4f710ad2eb66ed954d1c2242a47184ba7803a00c41ee48f38df21bdc7064817902e15c42b38dbe902f37042b58dea87ff361c2b88d92864b0c943418685180d0c966eb868b1851031e06380c98b2e4b62063c69301920f249ce8be90e4e0cf44b4956128de023406388f30c0a07f490f820d2aba05140a88023068e0d8406884e30942112c19295151c3e32c45d68d6119f10c9634980c907922fa49ce956128de023406388f30c0a17fc1068023067a487c0a8955d06c2034427184a108960fd4389871502ea05145fb93d30c661c9c4b486d307fe0c9464d94d32972218c40b92b12a3220c2192c309064a1bdc5d3852d0a2650e4a929136974f4004838903f20e641b483a85a90c2638aa1ffd44b192617fc31983fe91e70cf436685d1065e54e438a938c87ff18140fe83ff22fd03264b49345174e03249e1954f2a2a387c479554fa87e2e9e06493c3067a55445d3522587861812064c69311522fa40ac956101920f0c912954eaaaf555c53a55678a5a14c429a8a5ea89f381c3428c1aa44b0cf436586cd0ba2172c912944f0e2a0cbaaa7c15912d22e9caa795151c3e4d14479cd6111e5553e0ac943f174f55845f48727067a1a4c4b486dd2a9e18cc30081fd041a55740f490f3068e1c4c27a862d174e2eb464a4ba7aa9e37bc369944b2a7a0ffc17b87b30d86381c2e28d970c8a2e9aaa7ce092a9e324a6f7c6f90dee37baaa7c3ff2a9e45fc3718cea87ff0ba467540c982b21a4c06483fe99f31b5c39b886f224e44b4958945b19f1512e37186e119cd0ffe0ac95610d260ffc2ff86070ba208321ffc1592ac2054419e8be90d2619544df820d2aba0bc40f483610e26512c1ff933eaacb443c29054038d26028ca015563977619146d555618d26007c05183d728dd22d670f86d91a0238b4aa688b51c6123ceaad88f32abf14ac6de48f385d21b645de8c2d03fe23caaabc52f0a6636b2aa7d54f0a6e555aaaed1a7041a0bc4197555b9a0214ac66955598ad2383aaabcb8903fe2feaaaac2e90dc60bfaaa9d15d0a45554636685d129e135862b785691c21353e6a78d60aa9f2e8c0ff8c14a9b70b541b54bad99da359c5d694db1839553670884f71bf94d169a28c7d194e14ac64a5345aa9a4d1429b8c74aa9b31dc2988c8c9a9f14dc6a7549d99c614c46654a759506299c2958a74a44b05540479511244a5274a9c48a9811a024c06188a891172624445554baa6a0cbaaa2c02303f609640684df38ace37caa27d5452a71504e047802929e10326064944f09e21282063d413018e0964a9c539d8062007c2e7939caa9314dc513554789961334a854c9b8df21bdc64d5545818e098aa9ecb5d0c8a31ea9b4c63d195925a6a9e927707b20f341e2833d020a13f4a8889692a72023c9b3835b2a8525a636e80c912d21c9c1ad924b0e1e17e49b4554386620ccc0489534aa8315eca0b553f811e02441995369818e4da4357553d86ce49dc1ec83c5067a04149b384fd2a224e04a9c553b89fa1b429b3c0bf03b64d9aa9cc33d2a6a00cca9bc15529e154d617882f3006554be19980912a5d44de36c9136a8c3443c23594610a5154ce2b38e209c3f1be437b8e1e99eb1be437b8cf4a8df51bc25355318572098aa97c72706b644ac199952d858a1c6aa95c7050e3554a619788d30da1549e437912d215154961748cfeaa470f4ca90c39708d1544636e9510aa3f48fc278550daa1a1a0c3428c0eaa3b4ebc2a7551b8a7614dc0828a62aa3338743428c22aa2b39043428c3a9bcf379c34186851821379e61c868b1bcd544ea8686831b9d542617b81ff175d523e0ff82f6a87b17442e59224a8731a146154fc7884a12125fbc69328792fa636e869320112aeea48860493d333bc2b58cd6869f43cc1064325864a27a47e394171c5e381c1a78abb17ee14b40da8c390e461c741a3943917d10d3e71b8205166636041a781b50e461c741a38d110f6e516a7e3c9e9064a38bc70392d90ade541c36c8e37186e387410286f90e6e449ca2d8d1093d30c944f483a91c5e) (q (ReplayFast.packedGroup 6 0x449ca7b8beca993125c0648e1f064a15bc36a86890e6e449ca6454f7a9ee516aa64ccb1294a34526f7d12d193530662cf8718864b0324063952518360c946f78c192a6e311467494c92a7319045b255378daa1cdc89394a5192554be29d8a72aa4b125c7044bb78c6a19045db4c198d121a0460c480b90161452a89c82d0f6554261d883af1b1948069008834aa0f0ba439b9127291e2ed224bc497018e389c24b8e2f092e30ac24b80c9194a0814a838da11bf5541e1028e0f0d021bdc2b48c2f19fd539e19e802d2a6d2ebe5cc856b175d4f962b78c9295eb080c57a520380a2480a6d0d4e724ed33e6a8386850d0230c2606c3a908a51d663ac87e908a12f562b794dc8cbf170c32f4bad8406239a414c6f710511ea63d4883e892f1b6c063833d0e463034804867f092e22d4a0b808f028a05640aa81510af6198c9808125175a2f5467c8da1150e14bc7004da1a9da535c6d093e52a1153b62b78324a7cb081436c88710e6e20749f2852b1be151f62b785671bd93686a3e8da1142214bc5fd547d8ade159c6c84da1840a1b646d086f910e21cdc40e93e590ae1b0446b4da199923684709c2e90dee44da67cd3011c252f5636d84fd24ee042473b83c12a2e194a5d6c35b298a21440ac8723067a1bbc32586af19be0afc19783890d9e05d42928433085e443c2514497981a1c8c36d90090cfe031c5d6849717aa33e436c94d727ca30c46838e150ace1c043de945b03fe2f029f2d3e5040a512e1018b48a7cb535c9f2856f0ace04146f853e58db21c0439b87bd1072516c6888cd1020a40641d78cea99f331ec082852b19252f5619e815927ca512c3678bd50ac64b8419980930b3a0d8433180d0892f2eb460687230db6402433f80c728fa53b424b951319f236c429c8a86aa272ffca84c539143933e6a6b820519f2159c70e8cf71d82239a67cc2050db21cdc893945b148e14e466848e7a8b6266447344978e461b6c804833d02b2512c36782e717aa158c1998497068e06040d68cf906d953b6a3e86d90e461b6c804867f018e35ec6c08bf919861bdc10282e905ee1ee43de883b0e0240642b783a924ee3592a69c20529734e2c473547d975a384e63d8539146937e637c86f71c252f5617883271bf12eb660687230db6402433f833d17aa4e24082947d028a0564a5c836110a21c74162857b065e0b9ca698bad29af1be437b8e1c975b15bc36c88710e6e20748938c9b1759534e6f78325226d51f673b872328f952468a18cf9a62e0be25eaccaf0e461b6c804867f018e1bdca48814502b24e240828e770c6652e41b0871d0af6534c36b856f19f22f52a69cc8f19162f4c5ab86d50ace53b2a5cc72321be52e409a939ca97339dc32586af10a20ca433194b8a9a3086c30a54c58e462144a61c4d30e3952e60a8833d267d52463918c0d271239dca3ed0df019204d4a3e86cf05e20bcc292806508660fc4217910f094602340518032a8fb0cf4a0994f1066a0cc401182c306c64e74068544ba7ca0cf4a0994f1066a0cc401182c306c603429f2c59b08ae15829cec59f25eb0fd429351d989c6034285dc81b0bdd42a61fa86ae94630414518506d9cee0bdc3198f6c9ddf0ea493b4a33820a28ca760c6331ced303636d8723018e0cf434c870e97ab32645ea94ed16b130266048c0c9d0f1b54a3e4df990a20b141314de7809604426c3c2c920b1344e2ff8055041933d63268e7692d31bdca6b414b8a72366a063c9690296031c6528c930e4633d2687c69b0af6542a67ac52b261231ea66fc2c5249530de28386d097d3132c2354841898211aa416d12d0a9d052e0638841125e031c420814b067a20b40ac88b4905b25a43958be9102e1934279950d0c8e1b6419e88b506b6505c0a8815510a24bfc2bd859f024a1abc15f82c9071206b466f882d09b230dc2978a64905b20b47438cf51dde0bf47604cdf8c9a36342958dc6908303244204c3789b23662420c0c712d2052c3918be91cee205c32686472a1a1b6461b86f70e021ef44208bad99ee308c1748bac908321046b2852b1aa9210636c86f70e021ef466f8d0f1082306c2958bfe9a1f38142958db49083113c36c86f710de2104438881d0e021ef42e2942f0bde1a6ca8588510af60d1c2a690c30d8209b417b4cdf981e33749598b9c986f30dc37c8e1c986f543436c87010f7a30dc5e392b31a2130464d385fe98070b9ca484bada91e2ec2192c5671be1052e063872317d20c9436c89691c5e1bdc0a58be90192205a0a5c7010f7a30ac67f82e902951dbe3b78dfa929f07a4317494d8ae215bc63f48b586b654ba3b7c5751bb11cc62658468818f0324063457f8ae2371a063c0c71962031c6528969076714b464943ab8b9641ca0a5c2f703fe2eea063c0c71b0e300c0a58e2085db4764315424787f211220a5ce1f1bce1b644b48817067a21c43fc881d20da13dc12383ab0afe42a422790bb028a15ec2d28485090e37e46e28bed0766113c36c8de71c3e1cdc893814b1a1e0bb4a17827305ed15fe36c8de70e6e449c6088cdf05d2523c5cf43ab92d2205c70f906d048e13dc36c8de710e2207419e8ddb175a42ec0a2857b1bf222d2123cde70db2344a0a5c4f71c3e379c438881d067a05941898cdf129a253c85483ab089e42ec0a2857b0afe37e40a58d0f0ede50bc12387309a27) (ReplayFast.packedGroup 6 0x448e01f91229a271b340f68d12a9ef06840798124a9e3068c8a952ad805a4ab2a51c3970065293e5278d1b0a6234b2527c52d29452936527852d1499093632e824ca93b0e8c2334cc7a93a14dc66354e7868e1ede3db82f6874f1b3c36683a6a8131b64a0454e5899e1002398c50d02ae53943988562a9cb15742af846902ae43e29b7c1530abd331e6638ccb0a5a334a53aca751e5a4dbc80754af83fe08faa51c5371a3151ce0ff918ea8c306ac2934bfb97fa14b45fd51cf8b9a19ec8d386009e97013c8e74c01980230b42958c1c9b2703342004a75a8c23d2a275c4c509d523164c488c484470b241114a5d94ea297429d8d9294eb14d42968a5e8297555c53a814b1bf9518611b822b1e79504e7ae9063046241229f3c0a709494b1636c92c49aa3556c6764d4f9a9e355c6b3852b1aed353e6a785310a5a35427a5d03726de3d2a9f1c2f507351d5e02e8756a7bb014c08853a781de47729cbc0cd03b51dbe9229037046a3d2a2bfc76f0ade15fa9c5c6d101ea1492716cbbd043638b296cc50d0abd23be1a488eea48b08cc11e8f3c804b0d0c2e6869104ae19dc012815927ce1c5c19940258b9a1a4412b86770cf613349228467004a024c1a192d8a5ff0d0c8fd5245a48a173434882570cee47244d452d98d5203441b19230a48b1b74348910486af0d5c922523182a20cca8dec6911ef544562858468a0570afc38d5019840a53927f9c641169138e671c85310a6a284271ccbfb0a7a284a192c0c7111e031c2c69267114e4ce41b18361039e24fc1924e1f891e1c3a3d4c4f70ad21ea2706d36d05ed37fe292925d0a41375e31a8cac8cc309143304da982b2158a330c44b0cc1323e44780c6864b1c941928ba58b6a16f42c892d0874f0e9ca9a45ef8b8617ba31bc6371c7d2bd631f864117212a166f8856b1b8d29fe3208b8494670ea47d24a31839e229a416c7290b1a20b49334a1586b6499a4f7c58725b127a661d8205196123ce39681d10b7920b67369231237a16e23d4c82d10dd0a163d4828491af1fa43fe48978e52453a44ac72925fd220619e836302a20cc224bc3b1075e3622244c3612a5a0cba192c4e501a1031e2448325018e389a192c489092e031c1928e390a5a14ec6ff8105150916562968e00864b2204063832519f203242ca8489020a22542b38e14912b1bdc6e2853b1481220619285950912031c29d8a308b2b031c70f84898b2a38bc44080c9112a0c942e186810b2a122417386cf112e307c08289e9142d225e8158cfe912b125c2ca8e32910332942cac48905e60bc436784970b2a0c9428c810502122204a8d853b077a225444b9534910327c44f78a8f006614e41de8dba8b2b122417982f105ce1b3c2ca88d7064a041429b853b2702146408483a911e6220c4408a1091e7081471248d7864a23cc2ca848905e60bc4367833d116a023c46b48f597d25182479c59509120cf40648325020a4d9c47986810dee0b9c36788f50ace44da47ac1050b861a0488a8a1491e70bcc17886cf11af041429b853b27021464513810911030ef4019481b8bde206c2a84595991e165424482e7092e30ec34086f70daa081446b95330e6d1656192848905e20b9c367849702b2158c0848cb10b2a23d4a394595840a0bdc3dc883b25c64062244c3250b2a122424b8ff3110223cc7068e3118521a2427e8af50ad629fc6eb4a298dee15aca9349e98d021bdc5144881864a041444086810dee3fcc2ca848913d2307c50b8be505d228a629e8bfd247e301c2b5913693d30c9427e88810b861a0437b8ff30b2a12241028af5205627a431f90ad143736a42f549e993d248fc6654a198da225a62ea93969103122424b8e328b2b3294244c8810b2a14ec2448ba50ace1be419289690d1253ec0828a4491031a042ca853b09122e942b386f929ce0cf4a0983250dbe286c27e81050212146444093b107523e9450c4a1b8d022bd24b4c105143512262ca853b0a5a25a42448a33064925a65e98105141d12262e186810b2a14ec29b8ba50ace1be436a938b020a13f4513851912d248fc1d487f9103a1cdc51488390912114a9c5c3b30b293196633923f18c92e962ca8325174a04147f995192716285629d8a14a7173fcc27e86df0da216fc88accf72057081417482f70f7220eca814e25a71640625d2c3251fe6327257ac6d5040a4e1a2cac5950ace1be424b8cb1174a1b5439b94f927c5165624b8af50b2a388257ac325092e389457a8ff38b2e4f7257acaf5193d389624b8325020a0c44063820f0dbe0cf471294f1066a07e4a9d4e2582e605647f98d6f036e29e22cac33d2826056419a911529e22ae419e8159066a07e4198835925b21654aa24c8f892e32c261cc3f90881305e225902a974b1a243408c38864b0c940638ba5274e37d465080c91c1633ec0638e250dee1b4c61286850ad2541a5d2d3a7064a031c2968ba5019251f25d2cc8f19ca1b4c6ff86f7182e1a1439b9127174a516a9d3c325018e387e24b8e3a864b52bc70f80c9064a23cc36a94a318522f5c60f86810b8615a427b8be50dc64e9aa51c325295e032447995590d121b5439b912729463292a57c3251bf5387e19284971c621a046fe80c91ac223cc36a8ca721ea52ba192c3250a5a387aa64c6cd0c55387e192856f01921b5424b8e1f29922f7461c86810e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x211e36e86db0ca11cf639e8846acdb10cc32b566b8dba1b6c32b56698fca2032b33d1c72b2d46668cc948aac331a24b0c566583a216e2b31d1590bd1598693390fd24f60d741af918a80b70784155805aacbf1f943ef50d1a1a2565ab2ec49507c5596e22384492cb3126c9545657885a10cc77a56559cc610bc72c56538b8225c2094c0df025159460e4858f0b7120a63408828a7ff1b2438580c1202e0d92969c6e325a5380e70193ff1c515936298964cac9f369c9ff8d94ac9b14dc6fa564b8db61b7c7044a719bee14ec53856498a5a14d453e56478a5a14d454056458dba1b7cb21ce010c6a3812b20c6dd0db657ba40dc683089e15ac40d563f8c5a18c41fc8656ac7b1a44b1dc5d30ced534637294d0a32f465ca575639833e505ab1bc2e90dca086ca47861510561ecab1ac5d32c671a8433b563181da4072a4bc34921360dac1229496ac5f15dc89b562d8dbe42fa9bed37d0ac958aeae18630ac530e8c2aa846eac4f0d6c1c256258ac64ecc2ae5619840a247ab0bd6170a625862b11c253220d5886350862aac3f00c48b3561d8406247ab0dc6950c01586628c8a6caae7134cab956178a6213f453656158d42542ab09c45f27d958462d0871cac1f134c265929caa4f0694a9355838d4218b281dc50529393cde10d958293af40ec4eb8f36a07740ec118822d205140ee80a8237207506f62d481bcac1b015c06e82a923a1582e3868180804700c40148023003a0cf4aa5560983d24a9ab03c6df0e1d1fd61c883ef0fea0ee2b02c04d0159580e27e851900a6497a900c56909ee170c1d893a9089e4802b00c0530a3152c6a588334abff1a4412b8333065e1b3407c901d0cf5181e3498606a5b303b496c48ed80760e4423d88ed2bfb034c03954c3a9861abaafdc2c504d157e6372821b2a1d1cfe84d83490e7d418eafc902f20c608ac82455f9abf208e41179036abf34084119900eabef1c9cab8871cabeb1b5c2bb8830abdf3124af78bcaabe72f0c5af8205169557c60ff820119553126af895f317812f9eafa8c4903fe2f9aafac20304022f32af9c635178957c631e86411c6957be71d86391c7d57b63218e3aa74700f413b93a325190d461a880d080df00e403755eb847a01daaf4c03900e1579e16390588f5f06f43bf87ae9e2f04bc78b55e5a55a042a789c12f02563c4aaf1c02d0215026e01b809aabc315ac59055dfa74e042aaeed0f3254d0536074814cabb71a9412d8676abb304d492e55d786820602aead35f04c1574e265855922654a060d1832b250157469af911eab9f1b9c32b406f846e01baae6c747102214faae5c393096a0faaae4c03700e1571e06684ecaa431304a90431d85de0c729f1c1a502b93de604480871ef12c9e018802f27c52be60238213041a1a542ff49ff964e27fc0db8af8874f0e9c197522b81c648aaae2c5cb0c8e1802ae1c1f10582459aae0c045022148f621a90d48fdb103491e469d8fda1a72ac9c68d2b251cd618195bb00b21cd2adfc45f0ac556f62c5855ea56f0b241134a1b8b124adc2ae491f923e1acc50d491f923e1baa10ec0dd043a01caaddc2ff0606064c8c255b98996119aadac6cf0a45284eada8a170a5a284aadbcc1d185a14bc50f55b58a7614d460a48238b0205343b68822ab671a3c98555b1a13e1462ad7c4650ab955968789564ab5b0154a5155ab892213baad4c7290ddd4a4e2cb9292ab4f184c3069078ab4b1a0c5ce55a384ba093c06355a18a364d7aacfc17702bd46de02b91b6ab3b07d4112559b89764a8aaccc4af2545565e25a839307d1498e210847b24c50996132826103f219d2acac5a7031647ca079c0f32039564e2e68676ab1356243ea4fc7868e3f1aac8c0dd00e538961018e2491730f3434a88b8ab1f174c963558d92f244a40b5558b8692561aac4c79f2b0f0bac18e55858cb21abaac1c2ef05fd102e2059090aafb019403085050b2e14a29d7c7b50df60bac9d786c2aa6f3cf43098f54aa1f0bbc1a482fea5830cec9605469824e0c329efd2c704ae53ba963c691258d44fe257913ea51f029c94745ef8d0217ba32fc6810cbd43de39693de962b43dc58a540d8d2e50327bbc6811eed4bce34992f2a5970cec965528d81ae4a324ddc68f13754e96391957ca6cb1a54a9b52998db251a28a0c6d32281107636a93a4831f06140c7400b80b2002a094c41d007601c2003c06f000e016a08fc129227e10443b3811f0026001494c493b810e24ea587d50f04f71bf413d9365161d543e41887370faa449ca878370ab030b74068557f8ad61cdaab7c7252add55f638c82cb0e3955ee356871aa52f4a5c38f557980a60f72abbd129232555d638d82c509120ccc07c815ea5a74b4c375445788ae1572ab9c2bf269d55c61af835d01a127b6392835d0e360afc4f6556f8b1616eaab6ce410d0637a2ab5c04900fd55a633b955f8f4218c2aaec08d0126129aaadc84d24f21282aacc52529ca148aaabc0fd006555462e783c50bfd354627b851487ff0ffc2b785751b15331e6638d50aa9f0d243db5541820a4d9aa9bc5d104121802a17c44f285d54ce01981552a850a061248280a5af161c96b552d84da0daa80bc08f01220cd213ad05304ea405aa51c0932945549e0d58330aa4b055c96c550785720afc33b550384920c6a8e7c5cd0c02473ca7dc0550bfd) (ReplayFast.packedGroup 6 0x492c33b83470635589e39383392c4d5c462cb850525cd137625784dcacdf1b643c1870110761ef4b37570f8d12081441b87b52cdf59bc2f5570d9bfa1b2cadf570b8ace20a2a84d5091b320eb46e3411f895e047ab84c187037538361758e0ca43b1cb490e57078c424adab82c5912e071aac38c51458792181a7dbc727070e0e14ab9871a897312e48a24fb1812a3dbc7d882771f6d5c0604a826f04e95bfe1639248a5bf00b40188ba725be0f8263acc73076231d2b34c4bb0b4e0fa4b34853eadfb484c38e56fb826a47f4b088124a34b08dc8d256f98842461eaca91872db95bde02581808bd31cdc35b85e8a8ab03c4a2a54818676095cb47802529014b96972914c9feb03b40af4ff181da06640af4daf809602aa5dfc67b054613348c846379b5e18dc31f8bbe8c6f18dc71d497d8d1e25f27f7c2030bda0bea790cfef1fe23c841168ff49fe308dc1158f1e9fdf3fc478e82311fdd0a1614285eaac931a4412b833b0545430e36c90c2a7530d6ca624e25876238929a7c3b1275141ae35b90ac8637091418d45ed933217b27f3d06b20b60c5c7f3501f9f86383a7cac02f003e042a538d64914e13e4604984cb269d3e2680f8f951f1209b47c856f58e0a1c341c256f39b9e1a1c70a56f1834a454a111c2230ced4ba6396834125d13dce2e985cd0c9d3c5e78b8f72a93f1a2ca4f56ef84fe47bc17b56ed8d2a181287ad0f5256546be07491aeadd71a4412b867aab3f26ec1e080330bb6097c6fec45f24b537ce3478697018d35866b08df31bf94f9e19e96068f531be436b87a8a6ab1a5c9f3533185964d5282ac0ed2b3d40a61a08388a03f407c82a82732051407e13b826f203d49be071926ea28b0e449984daf9b5e45146de534d85124d32b74c5a90b095b261f38442ad8700e411b80730e921ce4b645667819e0b8a796c0390f0f599c0394207845a078401c96c3040e1e1c3a4400f80924442005c4af030e04ac206800b001e3cb2005c12b081a061c0055211895e101490856e78b9a181269bc3951a6d105e20b931ca6b3062c9ac56e5a89a4c6ab71c55f08dd098e134932504c5189e31386d08cdf19bc36856e184625642b6fc7ff0239462e15f918aadbb036c0978070849b0ac4126400b80160fa2b6dc80302395b661ce911cadaf4d7c13456d5891a13b2037c0dd00dd51860d39460ada71054af456d187220fbab67c2c909a21abab66c4af0ffe45cc951478f8f1e1fbc9e456cb85964474268802b01a15b26154826d05b15b1e0c482ad0fe15b168b9840d2b2d5b0e06f8072ad83039426f56bf897a087ab14c4cb2c515af621896aeaa431234a9056178ab2443a977d2ef2b0d1ebe8f5836903121eba191c3230686447aab3c2931e9534de217911c94db041408a4a5d8dee34da0a5c14b14ba559c29e853714d956de29b96169f6713f42914fad8a6a14ec6fa4f739e4604b47d64f2786763c9a7b7cf6f04e609b47b94f6f9ede09bc7d94a13942656da69bc6f90df634da8ebc6dd23ad5aee25785ab081a137ab5cc17b2cb95ade02a83e29dbf034c76f565d8096044a8afc04f0dba1b7c8af541380a6044a8afc3972cb9441e06f842709be456c038500d8922521279dc6db06123ba2796d15f00163cae00983e8845f08bc8179049045a3d72117cf2b046a08bc7964f2ba01e08ec79e4f27a20e068c19741c9839216e2502c76f282527e650289f895331b44193867a940f15bc2b98a9c940b28140db81b3153128165bf81b1154127e65038a05036a27e20aec0f902b9275e4eb8f3b201a3c9c4eb8f3b201a3caa5a8cb51167a2e0279dc9d7047208ec1178f3a9e4f08cc79356b5882210147b256af80924352a4ad495226d28a63418a289e8f06d48a649e7885a17fa481cf4712065abc31989e70b960304014916711f5279e7a388d50c7a279ab57c98d2d5e3d1a45bc2ef069222dab58c6932d615ace33f895b11595ac61e9955cad5f191446a49598df21bec4ac4de58da63792b56c3cd24ed42ee227868321761532b55c3070de55aa619c9016ad4f1a444ad50bf8d2e42fa8f1c0930122478a245c099091552662b99498884718cc20b8422a01b08d411e823b20193c3e18b836a9e1b1a4c45483c92ab93c2e78696a71e1609b478756a784de09cc79556a5a59a3d12b51c0c1017e025c1b256a182ce06eab4fc091011e5a6ab4ec091011e0cec199569b86720cca7a3cec113ed3c367868f2904ee3d1ab10c5d32c414b7e34992de9ea73d4c17b5699909a49e42525697806200bc17a56958d2617fab49c5cb2c555a4637b86830af220c25d6c6811759503e7bb90ab107e1ad4a07541985460a94a0c875aac3b0cec14482bd066a068c0684d698dfe34ce320961c95d32ba4699857315cd2ba62b6856715d12bce57985730ada35a20adc33b02b6094caa5415b8066056caa1568f8b9a00bc12b82f3258e48d488384cd02b6119ab46c091012648d2a05c69507b2502ab45c25706765a2605582a2a8f30f4c4a39479251d5a1e2cb8718ad0b15cc418568387623ddab3fce632cfe3c1242ed1a110b95a0631a8a8aacff104477e567d9bae32a2b3dd5c32c7d3e5e364870b0052024400c808d202e3e5c04b56798d0e247ab3bc0df01ba3b62b3ac51f088559ce371873328b559c65ad8ca104022f5aa74cb4529d23092b37c6bf05ed)) (q (ReplayFast.packedGroup 6 0x52470746b5ab1633fa2f1c6d31ff10d3619d81c91a7e0cec1a6852d1a5d0d3619f833b1a2e5d7c19d834303922ba4072834d15ce1be429b8ae3247e5ab45728aeb0d0e3714568434d836a5d7c19d834303922ba40728537069a25644aa8885247e5ab4167895712ba1a1c6f2434d86760d0c29b81c9036a5d7c57480e50da60d34167942506e21f543eb87b510ca0be417d86bb0d6a178c418434d86760d0c29d8537110e4e040da834c8bc71bac2f18cb32d5a32e2443c4fd0a320ea40298a49021648fcb5680eb14962944a43875d14a52216baf833b068607245748091011a240c4ac8955053648fcb5681fd12ae2574343966e869b13f428c975f06760d0c0e48ae901ca0d34419c171012a11d607f833b0e162c9c3e9972d26be0a6a1a6c7732a02449c432897905f20bec65986b52d5a1bac2f18cb881cb1b4c0e4975f06860cec19f870b16865e4c44280e518b6314447e8c5911fe06d437c852d18ae13f407f85190a6e314c91f96ad077a315462e972d0d0e20c438087d50eee0dc40b887d326be5dc2072c1c901ca32921a5d14722990396baf8c9d0e0e0cfc0e497932ebe0d0c5a180e5036a5dfa072c1490df61b4c8a692e50ee21ddc3ba912d230220cc3ec852d01ca31a41a5857b187e5c5c38e434b8aa216b429b847518c903960a4836d06e20d1c1a6834b0e3a15ec29b85510b5a022c23a84ad01ca24748dc4885af260724baf834316860cfc369833b0e0e5e545118885110e28b45178a250df605240da93f925ca1dc43bb8775225a20cc3ec836d06e20d1c1a6834b0e3a15ec2a885ad0a6e11d42569422af2b072429d8ca4af270d0c566529d8d424a7264bcc970a5a322a6b1c44b048a196c91a8d62af231b8431e86ea9e8b19247a2578f9c0e1a0c6e3578d8b965bb2ac4d58906d94dae1d496e6a2831714a68476987925b9a18ec4cd08cd063e371834905de4dac17c87b30f7a1ed43df918110d21f54aaa831d22820db41b582ab031e03a409580e10ed24612453c58d0e3a229c0ce96fcaf17023414d57898d06321abc3c02f003e044abc2cd270d0e3512bc1c0170042044abc0d4e513c55dfe19f8c6e83ab16e409b819b03a95df60a4941e98234d9460849e78866279aa89c1492a26464abbdc2031c195ddebbd877ca41301542fd9208a427163490941c9aeee1c1c2c681c906760cfc9099266aef71d7c14f4fdf81a63f7abbcc4fd2d9e1874292551d8ada05ac3b98771224e44b4a8e41d583aa16e2bbbc343067e1c1c2c685b903aa5dd60ce9610ae731c7493d9739114d5dce37d834923455dc604a82cf05355dbe2828522aedb15c42bc8b28aed7035404f576986920c72bafc33b067e1c1cbaf4ac98ade2b22a5cc2eb040652e26d0c2031b415d9e719852f1c11507eabb97349ae7507c6b95765a80a1dcabacc5052eb145c668386811a211da68b88768951b2a1c3408a8caec7029408557618a0a5892bafc59727861c740d196fcaebb1bc4b018524aeb74aa414d53f59c664fd459b4fb99f721572bacc5972786519e9488522a5af4b5c2c394669d1714142cb968727864b6c94885291d161a84a4257578d921b3cb6b53378b3e4cda99ec6a126795cb607f8107006544aea9f912aad430614b5056fb8ba65cb27e2d71d1f895be607596faad7700ecb7c400b81c6002ab5ac0e32d75103e20796b4ad9f1b7ca9d55ff867657fa140c68505015836044960cabd70374af5526b833e49aa398c02d0e6159962bb816e928312d44a054a78e5a529ab25c72d2cc9407e2d1901e8c5318a4b6753ff817e4ffaac1c5d32b05576e2eb95daac8b5914b2555c981a65722afec0372bf956ae26095aaae0b1c94b82575582f636ba7f8c1731fe1495634692549ef302147bc575389fa58020b1c1a102c555d61b09574aa8b0bc4aa25533867a54caa5cc6812971522636b9488883b1b8420e52fb81f24bea398c01b0e61534e34294d291cf1a044734cdf86ba337a952c0dd25492f562d18bd4916b0ce445a543d8b9e50f2a60c59d2981273633a867b09a22732913c42d244d1f4e02887d2ad430354b5057518216043c0299302ae9f04fc040409b84de026aba6c62d08015d2e030808f03424292ba4c1a326554af616286712579160e2c188210ef1422e8458415081a101c7b1508ba116108420c8f66a117422c2138f6092d304240808968ae8f10fc21e8946844f0b1c11357458b2e4f14a4292daabb357643784fc5818e1a5c80445578d9e505c2ab8fc4a957177c32850a98e4e1c74a55852106ba42a27dbc7271f6d5d0e3728f36a6231cb41a0931125d15d061de8518ae7f172c979573d8d2e4b52b9dc5c129a15ce62639330ae4f13f4b9357378c961bcab9ac57702d55cce2f58999231d5cc6349845b0786129a9b7d36f01a21674afb536f8b361a9ca2645998b324dbab97c1ff040232a2b96c6a1253a19f434887a09f631b5436b8d949ee31a2cb424f6f9f623dbc7b8572b89fe161c94395210a4645742db5729a55a4efab93d5530b715c9629280eb1bfd5c8e9e296871a6e4c0a0fdc25f03f55c861ad86a110a15c7ea5a930e9f6f3edc38e55d989fa146402983df005e0e5429095d90a4944f689e82feae3b1a3c804571b8dc6466e369919aae330d6c7db9416ae2f0d1c18e571583fa4262b73c68d2dcd5c4e101966e8637) (q (ReplayFast.packedGroup 6 0x31a6047940698cb1c0c2da4c5d9dd2316662c8af595ea36c43228bc098b336f4af68bca98a738cca1f8dfa98a309b47c24aed808e2bb486a4b67810a022c7c045558aaa132ca4e4b1585aa30ea578c38f16292bb69e98af115d92c5602e84bd22e92bc69e9804715e12be6392957a8a1b1434285803295ef34546c283491a992bb657681e915e7011c10985cb15f12bc60f4916295db10f45764a7f9af629fc6c24aeda3b607a49e98431008e084c2fb862a95d746b417141d58e521414736858703aa148a574c7252e712b9e9df94130c092b96b7584cd258d2b8e026821295a315c4a714a579aaa2c140da8daa94a71a442ed82550ced294619d82572381292e36c8577270d2926bb68b110ae63762194c091257505760d1832902b9289680d8f8704de409a511c5d90bb65cb24b3d78121d12596298852d17f9257610288cc9283421cad390488cd31b2c3348562923b1c6cab9871c906743fc14f480785ca41823fad48905f11fce5b38b6f0a5a2d922c2c9410fe6565a2bec72706b640a2142c68905aa080414244758d121a1c60741c9a7221b2c97941afa7960f2432a40e581ca0d0c0d78b3703920394baf81af1446247419d84750fea350223ac0e52ebe06bc7108475029203940d790ec88eb247423a8a23036a072407283432ebe06bca7a86d906765cd43b987710eee449c403912d230225e42c286f90e0232fc8c7857d257d16168c98d3a88eb072407283432ebe06bca7a891d067611d42c28d3b0df220cc52b895d226e14e468f96ad247e351c3438d2890670cec0d780e5123a20cc4aec2e9197d20ce27e85192ebe0cec0d780e512ce259451181b503920d0ca7a891d05f232fc3dd94250eea0b3c4194585835e0394baf85851c4122161a48a488b0b24745118149036a1c1cac483470e3a15eca8e447581ca38240d7ca23123a11d40e4975f06860cec19f870b0e0e09ac4ab8b15035e16144428a2512ba34ba524d13d06d92576383833f06760d0cbaf81c908ea2474511870b12ae06bc2c2888504d62c5451281b502922572512c1b52efa13dc51281b50df21b6452487bb0f7a1ed43ba88090e021f540b897350a2a0dc406b852b007e120c86f809f1dbe1d443af829f149604f40ee4a4b821e04d409f8f10949325e465e4a25824e043a442ca2306860cec23a891d15be2a945988aed05d257e43e087b505f11616baf8343164206bc51181b52ebe0cec48e8d3923261ed43ea888506d906bebaf81c906861c1c385833b08ea255c58a8a23123a09ac70787070e16255c69f8b29029206bc6fb8ce32b161f2c5d187c32bf106be0a484f72efa464c0d787b30f7644b43ba88092562153cb328515096e11ec01f976b0b0a20843a64a2383920cfc6ba8a232ebe0cfc6b64a2381ca288c19f8d8494471c1c385833f06760d0c23a8a2312ae3592511c33f0686247419d8d1715f625660a4977d2326169c6f787b2923b0cfc637833b03925d7cbc98c61194a247464e49578dde13f493b975d12b22c9c21794e491fb0d2492c95f890af1b54414447581ca215c23a8cb08d6b06940b04475867e039442b8d85039203941a1975f10ae53d435a833b0e0e23f427e89571a82259469d8967036a1be465f8979284a1eec1678a230eea295c0b8809508ea1462511c6d90f7a1ed438087d5228614e41a38d1f0e3648fc350956c92af0394baf88571c421ad4baf81c901ca215c3fa8955aaee3d1a3face110292340432dc97922725da22bec4f719364ac428a852b0afa196c23c85e700821fd247ec1c901ca0d0cbaf885729ea1ad413590ef0e0e464c3d987bb225a46043ba88fd0292388247ed58727f20d1c708954d2001215e35a81c906860cfc38388fd12aa255c42b81491445215e0a491930f661eec89691810eea561c8a683471aea1bbc2d38c9b10ae13d46b292772eba34dc4284a23944655dc9fc4a238292464c3d991812ed233fa4aec7c719d5256627e86f12c06148a4abc1c9067634fc38386ef0c8e18cc86f89550d6a23f42b686f9229e0d0c19d870b16f234746a2852b0a725c4c6978a550d0213f493b975d2c065de407f8d4b1a6e0bd49af963c92ab0cec630833f03921ad447e8c6f194a24760a481b5189a1f1e1a487c72ed123fe1a4949091fb5d7c19f8d6d03921c1c19d975f0d6a327437786471c1e38540da8d39176233dc17582032a9d22161a48cf68d6b0d0c566834301ca2cdc383833f06862bec37786330c8e2a941a1833b15da2b7c1a48343165a0d0c1018bad231e2ccc3d9918124660914350963c81cb039429b86b48aa31b8c8a5434d872a4cdc20040e581ca0d3417586fb2ebe0d0c13586b50aa2063c44288fd15a65ab491f88ff0ace15c458448ffa47e44dc56a868715b923f68c987bb0eea0bac37d85731e8e44dc66496ad247e5bca442c0e50d6a1544baf83430a5a0d348c987bb0eea2c6c7a38df08aa31ad419f88850a5a35546b280e5069a0724baf833f06862bcc91f91930f761dd43d9912d05d61bec89b8343067e23f457b8d6b1ab205248a6816f0b4e11f42a848fd8d0e356a442c1c92ebe0cfc1a18af30d6a03941a68885110f5ab46aa48858a5a357c8c987bb0eea1ecc8c0912d05d61bec89b852d15e205248a692bf1ac6169c2a846b583920cfc6ba80e5069a464c3d9918103925d7c1a18b290d6a) (ReplayFast.packedGroup 6 0x17046dc8db50d1e1a8418d45e78db60cfc34b91fb1b5614bc9808a64892f1a3cb19440f9b320c64391840f0c661bba207c319004234742078da30ad236c45ff8c7b0d1208147b7966e889b1a3c94e440f9b461c8c36d90bf1aaa31ec58281490cb6334218ccd991b7a0c64a1f8017131a598218ccd991b46316418c8dbc87cb1a5c05382a286330c646d885691ede36e4340919b1f8650fa18ccda3004236c468e831918b236f43448bff0d1e0f946da929d0d4258f422c8251287e005c4c693210b2603421f2c4f718f61b84175917f0bce107218ccc591f6200846d88d1d0ad213dc3478f6f06321c043e683e5081e354c35090fd1a9d103e7b7909b048a5c6cb1a8db687cb333494e86a1089626942bd9321198d0c662b484f71ede170418c82ef21690c66669852d19960ac639288a6804300846c64265802e103a010cda31b6209940108d991d820ac2010c0211b710ac61d8844f2402343c1f242659b1a366401093bb1f623dbc68e8db11b4636e46de85c3089e13dc1d88575105228a49c986e92435008601082b113621b6cb0a85d301f6069499186d08043099436382b10e460c6422696150d424a74337832300421a44ad0911e889b26c4158c2b10cae0e96b109583219e5bea158cd8d0c6e45141588d911b36365c370856b092d0c66a4e855524ad0ac62ba8637228a3ec46d883b11ede594c6da426584ca433c158954708ce0e9422683191b19113636d86a10c62579c42843199b32368c7d884f71a3a11346d842b19b1a099486782b10cae5882158c2651b4618dc8a28f6f0ad63464158864f0c6e45141ed8fb11ede13dc68e8dbd1b6a36c4a8486e10b823fac82e83192cc50ac62b58637228a3dbc3398d190c9e18dc8a283db1f623dbc27b8dbd1b6a36c4a8485c10dc23bd4b3182e70da1099613282b1064626c2226cdb50b823dbc73b863319a24d3c17786e522b10ac61328d8d06460f6c1588da28647174c350867c856315ac8a28fb11ede18dc3278db11a3219647b784f7076241741918feb211e113433383170632422438b867d212a16fc2ec82b12cc6539484686110d3a572a333cd1f0a5a163468d431595d243f2132c265062a1b6c391885126be1aa4333914304c10c566c682651b460c54337c6a12a564a7218ac56b228a0f6c7d88f6f0c6e193c33783151a33366c6cb8cb38dc2466a18ac4f7076242247f58f6f1a3a36f46da83150dc21704b31466f9b2a36cc29692671b4d125e7b7919a84cb09141328d8d1b4645142bc8d1d196631ea132c2c304ca1c2434895d48647424c847854b1fd5099616183db0646098413281f70e2e1a8433786db092d0c8e12a8d190db61c8c3878323160934661ed8d190d8a19d438b86a1092f18dc3278f011d1a3c1c77a854b1b3e125c6c84d19868e09148a18725102e36347d88f6f18f6451443791812466346468d852d1a3d45163438db0a28703943874f3786763cda89ec25729de5baa89cc0172b3e0f544dd40b1816225dc02696e685bf541c16f5103a2060cacadf51038d1e117c38b8678a1ff4b9cb0986cb20353dbe7b786f71b71406e22f8dfd250215827b7d01b1ede14142cb93c3278a15741ce84c908021a844db931b0e4143b600b850d2b5e00ca336c58b0d96157433690608cd74fb4a50866b27d1438636890b9802e47c250dc4ff0b161c9450d851925b65b542da48df802e162c46f8ae920c1425e350958ea0c3162c990505f86c21aa438d50398b1a3fe27b7c6f91ede368a80dc6f91b453dbe2cb8f6ea0031a3c7be4f6fa82e3dba7fcc6a10e313e1e2cb94649edf1bec68e49f38d221c3a4e8c5970a4526de2e986a127de19da4d8c6531ced269637c90b892630f0428c405faeaa05ec085810f01e21f12010c5d30d22557c33e4017802e017c498930100424e0a1dbc38f076d263e396834122f524c69c08930931308ac727493193e640e44e8852d136124a636f91fa921b3c2c0968f6e920b0514bb448c58a8a119a446c6952c59222e1a4952d2135198e37c957e8aa30ba42a841d985d21be489b40658686029c34b82a480c30d0c34a945680bf017c03280610a4e163433140c58e4a1c6a031d22f2b91017e18489051252017c9c0888c80bf222c06289d1131224a4031806500c2017c29388c50af606b4486957d134a24c42b386e305d225e48a587bb0c6620bc22484d50b590316062806100be050c08281d891174e044454989925244044db805f00c2050c082888f21c125ce0c581ba9117018402f888a925344044f993390a5a16344e8488b9116050a482c12727092316030805f0285222e0e7978280c7018402f806302863c5c4454063931224a40d69101131e1b8c4b9806300be2414174914b284a49144624f858ba63e0635086309ed3097c19a4f378d22095c97683330d921b343878f118e264b1a708c33906b654fcb8c440faae23eda205c40f1ed6102c84b4b6b8dc21b8c5b54d878d9a1b3c3178d87299137de33a867b058a57526f7c2c32ead103e881840f1ed137963e1950e9ad70f24b4a4d6383fa45126afd48905f21aec36092f69ab319341e686ef0e0a4c1a69dc639213134a636e95112855332636f93a70a2e1f4a43cc8790605227e1a685248bdf0d2479b889f2f210f967bb83e50bdd32fe02290d4997353a4b384cb382924b1264dc65d20bd)))) (q (q (ReplayFast.packedGroup 6 0x845828b3f0ae615b46d58a1b1b452cfe63d8175160a36f46d887c700423164b0c8bff16a636ac5b88ccd212e36d466886e1167e59ca5b8cd3317212d4e7b787251f86289c8cd4b3f83fa467c16792ca8f8f1f1c6aa4a5789fa28623e3c17524ae2c1468e8a570f8e5d646d147c782921f1c6684ae995d21c62569c72525ad298e96c975094c315b42bc8d88944f19fc5d2833b2c0d26462b58afe930b05d4582466795a615cc665457d8afa15e42b98d8a8afb2c0c2b88afe834f1a84390417580421b7c0d3872706821c3c333835b2d3e25ec2be8991275221444d88175057e5c8469d80c692f70d6c39381c302e6505cb4d83290e3505d62be835b2d3e05d4aeb896982a2445248ec59f01a105d61ad8297052215f40ba969a8ccf069c393897b260225a42f386671362440473b80970c66083c04096f917fe24744c28a611e26289c39381c306f25314abd80d0944f289c0968fa894c307fc1008c78944f3c4c78e491d971a2d4c5b88b8f05d6534a1bdc72706f624724c2ca61144e28dc5d68a6292ff25fc4c0c98108ee11cc7cc4981a0de11fc7ce497f9f3e41f423d907092f7008427e8dad0042069c4bd95d7020a04043938bfd0b2e53dc291497b8042069c4b4807b250a070c6d681050202355c94c810906821b7c393870f0d1e229c90c93c30a320ea41e095530b3e3e2438d90b3167e240c4c0897b12fe5c2c4c24b3f80421b7c01980d1123a07d4abd8b3e9f135a8c8894b3f8c6e193c7c489d7167d36b601081a712d2364e27e83410dbe1c9c387849f0a31355e1a086df0e4e1c3c0e88d1f2bae123ca7891530b261c72247c58b2ade123c96d471f8b261abc38f4d1f91c2127487b859122260c349744cd38b3e5c0a63ed2930cca5a1a4b4c02109fa25a40104bfda9e258448a94a67a2a6575a508c5910b260d7406841a780421b7c0d389910e4628447e295d8942320b44c8c021020a00846de8a65111e14ec6d541a7804204146aa92571b62069c39180210dbe347463d8a651b5606dc4c890bf17fe08148c787b50faa44ec5c849918e46576401049698dbe14640848907964e0f7a471cae92a15069e0109257034e240c4c889812a82241c1a1961911c5069e62c8021020a069a226c45f0899069e01084fd24ae069c68f8d5718fa36b45338cd311ff0bac47f41a7a4ae00840d38db10212040436f85190b3e165c6ff8b2708021f4c01983df211225a49af82e707ca4cf45fe853b2a36289ca698a1097fb31dcb0c8bfc834f069c082802087cb0d0c1f241a7804213f4010810902020c2c36f92810fa600cc0fa935f1b26148c6ff920d29ee069c03f87210c3e08bc62c92449b27148c6ff8d9324194a0608481010dbe5a5c1d085291432365c90680cb019a069c3578720a4b30b8c14e5257911e0082922cfe716e1490e0d285972401486e1868e10a403271c0af82f32a5134eeb25895d0b26346241fc58b282d1e5e10093d705aa20fc3cb8d3a99931a6ca684017802e3322194c017065131a600b8c688a1b005c2864e11802e3842574c01715d1288e00b8a229a53005c69447d3802e1f4a48ec017123947c600b972c939b005c4e64c11802e30424b4c01712d1478600b9748a3b3005c98851cd802e4dba7dbc0171f6d3e4600b8f90a383005c96f51b9802e515250cc017143146b600b96ca8ecb005c3b2518b802e56b28bdc017231545d600b9330a2c7005cb0e415b802e056a8acc01725b9453600b942aa28f005cafb5145802e56c28a1c0172a950e9e00b83a686a3005c1a85115802e5602889c0172ae143ae00b9572a16b005ca9950a5802e555a850c01728a1427e00b94a286af005c1ab5095802e51c2849c01723b1423e00b9534a11b005caa15089802e4ec282ec0172a2d3fae00b91e0934f005c4d349d5802e27523adc0170eb53ec600b932a9f4f005c99f4ec1802e444a6dbc017255d36ce00b92d09b4f005c9554d9f802e4a826cdc01721d5365600b92429a33005c8e640d1802e0342687c017214900ce00b80328d3b005c84f43ff802e4282010cd991a321c8c36d80211f620ffc6c8869d1b6231ec6ca8ba5199a343c19d92049b2b3dbc39b912712f2334218ac0170b1a0c521ffcd190e461b6c0108f6f1b2a3f141ff8db11a1e31ec37786332e262e426cbc5d9186d36564168d188cd7162c3354d199b7a34646c8c58d21fa005c4c68ae89aa73164b8d4d4fa1724b1a68cc52d1b55343e3438d8c999b1a046dc4ba58d122ffa4aec0170e4a2e92374d73d2e3a0c922b2c58b2b7a44542b043738b2e1592010cd9900420dccbac469d8aee15bc58143738d3a0dcc68e86e90e461b6c85f8db11b562ffc344856f1ede257463d43738042165c3748373220115961a08ccc86e71ba42b2930128ca00841b9810f199b4c04282946506be542ca9292932616049433294850a51263e00b90f72316263a2b2c6e90042165ca3287232d0e1414b7e81a3034e159429496d91ced28a600b80cd2b8e3e9a453c697220920a61b58245059e26a2374cd990d3a50fc6de469d91be0082337c0172e0a57da333c69728d5184610185c105d252fca18440f8a36575218dc2692bf60b0c38d43198ba655a2010cd99081e0c64010831b1b61179e1a095b2863734742f38bff0d121c8c63d82eb040a1bbc17b86330f665ccc8c085bf0b86) (ReplayFast.packedGroup 6 0x8cc506853b177518f61ff84d50c7a1b9c88593bb0da62924ba28b830e6e21c489387f9160e18d46eb8e3d1a1a386ca2d844f0bca1212583cca91b8a341a31ec3ff0aca4ba49f743ff8aca0ffc274863d15e72fdc988463da5b618f44f3c9e7163615cc6fd49e78ade15dc594463d8aca506c78e8d9d0d02189e703852d1c5d0ffe2b286330c7a139c57993650d2a4b3c36e85cb13ce18ac6c3936307fe189a579c5650dce240c8fc95ee8c7b1b9c184863325ca0b8c583936522ce159431992f10c7a418c502843b15e64c1a583cb070dce1594af793bb28363672967d267259e43f28fcc3f924ce163487e91f90a4d514667d852d19c93676a6b8d9d1b8a50b61d98ca49b3b36742968cfea5b74c1c31a8f1c85db0fe49b285cb05da245a281c3c70d2e1f1498285010a065d8ca3752d99b8e15e458d421d855608727d6d74123e1340e37186e11a05361e3648d8697330fe45cc86cf0246549c2934e1981a249b42d0852297071be437b8df90c6a38625bbc6fb0dee2dda586cb0d17053ea637194ba99c728fc29a8ce2924f13dc4934dd39f524b6c6e94dc3a90a54842234b839b862c625c0cb810c6a19045c14c91a96e3242673ccfd0a5a339a537cfad14dd2ede5db92d8a84704149f7c3f927d313f4b92494d929a32342ba8c8299ab335466b857519c533562b8856f19a94e0e53885052a4a50b2995c02f23ab141c6ff4f678682070ca30838897330fe48ea4ad595aa15cc2bc8cd695a3240c31983f90a0a361ca418f670eb92a6e5688b990ae62a6a586c5770aea2c324a7c94f07fd36b619c8dac95ab2b542b88ada972b2e5466a857915ad2e562bb857515a92a865ca85772655281e5508a0717454ba636f89030c6613f41fc81070eba361c7b3c12114313d8617483b10fe93676a9c8ce48acb159431d4c73a5d20a7257ac68318e515962b28af50c66172cb0d93ef12061a542ff9551002d26c619f87272c0d1596a1193e927de15943198f6100423d9c2e586df018e26c427f92af2d2e1cc417a81f5279a521494949b1a70626c46ce54319b1a15e45824565a8a218cc9f78f6100423d9c2e593e913225c142b253e9a8623d8463d8f611ede4fa46e25451a8623d849f793e90c6600847b3857d18f63dbc6e254319ec23342a15c6972c0d2c46a1595e1162150ae2bc856d1b9d05762c5815c9ec33d84a11c88f27dd15962c58565255e05760ae93c0a40306949004f678b964e027b0c5372ac5295e29e85371501108e2c7972688371b7c52b4409884610247b0841b1ecd501e58f856b161937362b68dcca7df4fbc6cc93ef0c8a2eaaa00c6dd0d2647ea9f7c903062a50fa6a5c6fb0dee352a9f6d11324cd4fa66dc868517fd4f7e2bb857516212a862bb856f154141860e880c69f731b2c2c58fb920c14ec61a18f7e97ab2f54a6e8569183d4ea61e19694a727564c91a86a708cd2bb6576936295935e2465749ff95922b142b98c8c93f327e431e89fea6d34da45ae5385970a18f46bf53838ae2159c6e7538187a65a529b7c72d21794cfe34a8f7aa67b591ca978dfaa673321c657844f19394cc62ba8dce8b7713942dd4b95972a15e454e532b8aea2a6a988d31125e14c8634a8c10a62318f4983ce2b0a5a381257fc02f003e455434a8afea5e34bc45d552f7977615bc5d5509da13a2d22978c52d17754b9606784ee8c7718ec5c8863d1b6918ee322863b17894aee95d8baa98a714dc62942238452088a57fc9030c66269c8ac85fe94fb0f3497249ff93fe06c40da8a7c955f2abc3458afea5d3526c15052e58c66554448185ff0ba247c2689c6cd1a26180296fc5cf12cd422631f940095db2bb42234a7ba1124c0a537ca7b0a5a29ba6bcc3bd21292e066bc863d1701370e2bc8dc29a871bec6a152d9a5b22ed2294c4fd0a514b769da84cb258d4b6e2ba8df4a5b318f471152d7adee02b4aeb4a718a0a1662504ca710c7a18d47d68a08a5a3050c08190d4a58f13fcb1252c58d96157295dc56f0aea2e62957c6df09fe1b42955d60100654a861679256a50303941514febac023faa2ebc5d70a320f048f845d78a0247c22eac5d70baa47c292bc29d15c60a82922d4bd195d0f7eba983df24ed2b262bb8ac8a43306ac06851d98ada544a8cfc7252ca20342844c3bd23e141c62bb8569163d2ba63928ae892bb1c944ae85b90b26343a837c4d301a11ab635686ab01a13ea62b8856f1b85350e37b8d429f3b31247c6c3f92c413c76700852d1c4d3c4e19d93de9603141c50c4a6181da04324c8ca6113222c026d6c357228536263df95549aaf15a427b880b2325354e2328674999b0d0c659c0a703012e96978972a971f1cb40e8902896e3074447091d92c952b4e35186a501a1289e31a8cb2936315ac6c549858dbe42f23e3c5732335197e7c6855282eb1a6c124865e804300844c2857324ae36aa010ccd100421f1c51393010e4e05d46d88b0514ca495c6d581b318f625e43dd877502d61bbcb9189b10c66368c5c88149175a3474b908db8944f1f1c0ba8a27160a15cc2b68dab1b4620fc5694b538752246a513cdb1144e3dbc6de8d5319a1289e3e38ba5067e289a59fd4c30e35289e3e387270042286e33f96068f8f35540ba87c7160a15cc2b68dab11be368a3e3ca1b1cee18cc01087230f8e3dbc6d88c7b1722289cb894a1b82ea)) (q (ReplayFast.packedGroup 6 0x2e8a57ac3ff16fa140c44385350a764b4ca968991818e34b2443d5290a060ffc29e853b1ae2221c969888f0dc60ffc37588630da65414b568d1b1b16031cb488b028a070ffc28185511469140e1ff8b7f0a06244629a855112220c52281cb7f0a7a508437186f707fe1bac43187b50a0649dcb5695052e5626444bc8af52e35140e37183ff0dd6218c3da88370da649dc1d48f7712f231e42818c8496ff14ec29a86e307fe549c37183ff0dd6218c3da8d7316fd5086a109528945728ac2968a2eaa531b8c1ff86eb10c61ed44bc8a34a8435084a969528a5a71b8c37588610f7e0bbc1a4830102564b4aa96c93f062954a629d85350dc60ffca93c6eb10c61ed44bc8c8ca8431b8c1ff86eb10c61ed41a186df1ae21a548fd8d738a7614f4b56897918ed35c61ff888f16ff14ec37186eb10c61ed441b84fd0a320ea44bc8f771941296652c8b7d8a6a3594443cb7d0a7614f4443888f0dc631ac6b88d7328412df629a8b7d0a76223c5bf551d84a63202a8dc20328b5545e0728f7eaa270d0c36e91faaa13172cb67550793a64ae445d54f58bf6251aa77d1dd143153a603293fd07c90bb632482eca9c71b741a1869523f55376ae1829c940329ccafa8a00a8bf0a8ca2f82a4a9a34bcc084810122b1532697994bf82120404b589158843b08c410e4bcf928e427c9aa4b3d967a2d441008bcea97b29c42c394bba41a148a892d1250da152dea6f971aa9474f144269292a9430c5406192ce990b2b2cb488c84923b168448e549f8d063372a4dc6850d062f8219bc1fd07521982131c263066d52562e29142a9071a14b424a29819628a27fecb2d157a5c3c5664b099ffa2c22a38c53d2b6d498e0699262a5bf172c96f4c7d8e0a31f27c4c35b1f1117be37085ee8137034c04d506b8d6241aa8e0c02923814b7625892dc8fdb038c3f641bd81c606f208fc0db023d0eae32483aa922f192448b4a7b92da29ea89ec33b22794ea62e793a896cf021c5b34def864e37ba9d7c6d9275d466636c9198961f1b6458749158dee24525dfcbbf0ced17a636a85e886df15cc1b7546f8af2527a8b1c08d22c50e9ea9f83a6a8d7032caba5263807e498a411c191104551560149544a34b00e48d2506b8dfa41aaa03c2cf2e01470600e91c0a7bf0384b63526f831649ba96ec18b2dd11ebe07087aea27325b489c50bb8ad642ea8e7c6912d15450e36c94be8fdb12bc3f641bd831606f2466c6fb1199300634691ce92cb2594600415bad3a056a640d53f228519861f28661251d2fee2b68c8092cb2fec4b2853718294b1e00f80a500a651ba08ad2c708d2033408a92dc82bb1b3c0ae95bca70b014c1f1536387f213f46ff4c538d5609921cdc6d10736145cabc46c38dce314a288c6d30b8642ac28886c2a5b333fc2b78cea99c33804afa8b2c963f159c2b98b1e95af2b5c2bb856915b12b5e670856d15ad49ee672856f19f54756b8d8cfa87fb00bc1fe91d49f4f2aac2b98be49beb51f46fa4cbb86c60d847d34c11a496167c8894b0786b62cfa57fc1d101da575a398cd490c6a351231ecb710c4f041418645658df61bdc65d43ff8aca4b6493d83ff020a2e0a2b2c56507fe4b6493d81050c791596583856526c62fdc2e583ff25b2240c319862729ae352c06393650d2a3044b0d8aff0e612c1e2b2936317ee49ec1ff810525b22c1a313d2d90aca49ec1ff810526c62fdc2bf86d30e021ef496c856524f60ffc082936317ee15fc2e5863325e250b495982ed0c4e14b46155363a4f60ffc08292d926214cc62b49330a5b349ec51883fea4f74b649b1927b0aca4fbc5db853b1b994d8e447927aa5b31594b56927b9c264cf28fcc2930159384e48183149b9b5a045434ce399d614d45234af398364e3c6974ad18b1a499c1bc85b69493501c2bc8dcc8c4f1b4c5d5978f0e021ef4a2d92b303fa586c60d43ff8c4e0ffc93d489b8e5a226a51dcce30a5a14ec51d46279492189c56896ad0ac92b46a168a490c4e15945798ad126212c1ebc7852d1c5e1a0c6ec4ad1a67a292431386dd07fe1594369863318720ea497882ed15a25434a6b887125b220240ff8b069493159452489e68c4f1b9c98a863d0aca47e491f93bb25b6189c31a8e131c79189e9dd862725b547e62b2863d247e4eec2b28af91b8a506ca6b46279c2638da1ffc627111e0ffc3138565149348fc5244d63966218d459643ff8c4e159491f86270aca0ffcb56931287ff189c2b296ad0c4e0ffcba294d687ff0ffc57c950d1b89189e2b289030c4e139c4f346278aca47e4274942d0aca47e427483ff0aca18cc31392d91ac618f2974cc470a5a31128fcc56512064ba4273c4e723f24b3a974c627285a0ffc3698b832a1a1c043de8978a5b7341c31a8d0c8c4f1bdc31352d98c4e1b4c96c87010f7a516c5c152d9a89e4a5e29694389ffb159c5854d9d9b3a2b142ba8ac29b3b15dc2bc8c7e9a1f4f7c96c4b8399fe14b46754b2999f615cc56e4aa3954615e45cd4b07a92a306a45cd29707110ffe2b288b909ce0ffc48193ec95f3341c53ec64116d927e627391130cde164c57c8d0e9173159431988b905da5ab498848b987fe1594373863d2bde1c9c91f8cd309dd18f678e864125e10ffe1ff888f07fe159491f86e707fe159431992e50c7a4d9434a88b914fa08949c2830b03ba27e41718ff71ffa) (q (ReplayFast.packedGroup 6 0x2ece110916907112e9602983e09747034c06d8f82973f403c7c58273206928f65cf823114792e7e8298c9b20c91eb63d68f43081a3d023d6c415084e41423c5c02f003e0432003c0dd05560b5c3d687450f16001a143c28727192df626184f088173ccc79c865d1e5106fe06d81be881310242054b29a4ca4a6a58ec421082a419c11b9030929f1b2c4a74b1187a613ca585c6932c0d2bce5cf844f17652b6e32390e689b313646f44ad9857e1aba563c79104852afead48ab189fa49dc21797248d8750fc3618d98955737c42b68b1a950b4cc45424a9f8ae215ac2bc8b1c946728cc2bc8bfa953b2a742bc856b15692a76558856d180928fe51f8ac70ad22b1251fc5770ada322a518ca9f0ad22a724e8d0711bda15b458c45038ada15ac585445b80ca0f9415c96d682af4a4c9e1845b02ae00ca19bc3370a0634424b7c4e928b124461d4946e8ccf586455545038a060cdc4a583148a0724444e8896f066e140c96c83d3020a199c9818adb0ada33ba507d6b125e603fc08391589223274437f896f066e140c1ff86e7122249ec97489fb9a661fca488c1050cce2ca46238adb0ada244467746678a6e159c2b9810515b24c1433349d193a225bca82896f066e0ffc5d18cfb1dde215a4b7c3370a0627ec4b789d1866e2e0a4b7c3ff0a060cdc08286f712de526c50786d310e21dd42f18c4718862afc4e88bcc92df0ffc19b896f0dee527c8cd85e30dc2311c625853705da3102507c6f7198230fc34185e292df0cdc281896f13f733540828ad493a306d4a6649b5996a14b465b496f866e1bdc4b783ff0bc631324b7c6810d063362482c6eb0bd3218c43288370bd122f6048808d12dd220e28289d08d0b1becb8d45138d7a145219bc3371105144637d919a866f0cdc2888a3f2a0a144c48283ff13221b8c37588630f6a1bdc45e95f512f21a1245ec8bd062926464da8314920b144c51f8511066e24142898337147e1444a8286e30dee0ffc94b8990920b541437183ff0dee513c4c84513962228fc2889505066e283c06389048a2328fc19b85130a2126464f3919a8a2333e437183ff0dd6218c37b89fb2e3614447fe8ce10aee324cb0c8c1a920b1b8c1ff86eb10c61e7c579852d1a7e4e3c61545138a06283c19b810514621bdc67c83ff2e361b8c37588630f3e031c28980c70dc60ffc37588630f3e26445be890527850cde51f83372a0a03941ff940115eb1b8c37588630f6a2b2e4bc942c8a231b8c37588630f6a49dc1d48ba512f242ac64c856d15950cde57a83370dc60ffc37588630f6a14444bc93408a231b8c375850f10c61bdcafa919b19c21b8c37588610dee14441748acc95eb0cdc51f83ff15ea1a5c07291fb24ce4ffc18a4af58dc61bac43187b515ea49dc5d183a912f242ac6504af58dee4ee457a971a974748fc5bfc53700410cde51f83ff0dc61bac43187b512f20cdc6544b7d97aa159c9c78d2a964b024404682a2962f07f4b3945138a5a144c69e938f1849144e37183ff0a2527ee37183ff0dd6218c3da86f713f62bd48cd8979248927ee37186eb10c61ed43699277075225e48558bd9194227ec5654af58aa227fa19bc6810dd6218c4258837066d29365d29276941f0ffc37186eb10c61ed450743378b8642ac19b8f50947f293451f86f707fe543458b971b15ea343a58bca3f162328c42814af58dc60ffc37588630f6a1bdc93b972b12f25e24588971a949b293434a86dd01ca47ec51f4a598a6231ea526c6e307fe1bac43186f70a061b4c9dd8a5915ea2934b8d4af58a0628fc0729057062924164828d2e94b31ed441b810524ee0ea47bb8979190929361ff85511b3920e641c9682932330549c78990947f1bdc1ff86e30dd6218c3da8a3f14b25c6c4bc9788947f140c08286e307fe1bac43187b515ea293451f89791905293637183ff0dd621943698dc10d06198c5268dea95eb0ffc28181050dc61bac43186f70da614b452688172f1e20c2561c5c5199129664bc94de947f1bdc51f4a4da52652149e24a45811a4292289c6f70d02144c8554a439bea51f42b48e0a9483382c2b68b24947f1a0c2ba971a947b3d5c7af865d1e911a163428bda9473037c0384a378ae23482519cac30ad62b1a289c513233528b6566856d193926fe082833b202e26fc8f84a2182ba1b42507c97918dd28062bc971a93f71bdca4149bf85e2094c19a8f271fe9181e34989bf0c0d221e4d396ec8a07140c4438a450a7a14d46678ce9247e49dc9f78cdb2d5a0ea468594871a09221e28188838dc60ffc8b08cae8a07140c671850311061bdc1ff88872a0a28e43418a0113f615e48cd86e11486223c52b93ef146d2806a828a3909fa5ab45108a370bc614dc2b58a3f297a28f2443c50311060ffc52084fd0a32221c51048838a06338c281853d0a76220c44796ad1995220e281853d0a76223c4414911a606221e1d4940e910733ec665868127de49dc5198cfc8a071bdc1ff86e30a06221c48888830dd6218c50786851401283e37183ff0dd6218c3da8979141d27be37186f72335220e48888870a061b8c37b83ff14b21bac43187b5149a29cc44186852e3615a44bc82b113de28b2441c8830629293637183ff0dd6218c3cf86e71426031c9c78a4c92230ffc281888715ea2df448886e30dd621a43ed85350a76305458b81b12276) (ReplayFast.packedGroup 6 0x44c68a5916105d632f26d6cdad0a493f7e1ad94172486492a52cca5919253b9e67f853719a13ae6652853718f52efe0a48c9c840f1b9c19b82071d725b9c9e5868d079203941e185cd281a5a3436e8ee7177e094432a929d092a0b8c1524f818676095c5df4ee788be37f412a80330a1a44c42b1485d90ba3f7a75cc3372dce081c6a99759066e5b9c9e58eb9085e081c2e6968d0dba41c412a89a71d9f14249c54eb9866e5b9c1038d532eb20cdcb7382071d72354e8e7804f2c9103e627f85cd28161a3436e8f4f0d423d24a2482551aa603e49e14eb9a7961b9c32a8e718d1a17349c74207866e081c9e58c411ce2069e36e8f4f0a0a165ca2481a7064e5002738c3371ce2081cb9f93cb0c921a8487e86c29ce3081c19b93cb188239562e68dad1f013766178946e9a5707fcb3942079a56395419b96e70d1a5a3436e820707920f0c1eb908f068a47ec36142079a56081a6c6cd8d0a6e376272ac3372dce51d473883c91ca939c6a3a8207840e3956a3e86c2840f0cdcb73897727962e6c2ef86e7080610e421e830918820b945a38aa1248a2dac8cd8ecf1d4639c475c8e55040e3b9aa3ec33728f75a3418a53e18d624f82a3ac3370b9a1b74a9d420784ee081a695c33727965b9c3738d2a9b5b187c8678eac84b309646d6546fa79631040fd4625aa620ddc197447588ea18925cdc63327960ffa5a3d3cb2dce10f41728a748c4b2d1c3458b9a8c37186c312840988121114010545984aa2efa93ccc2b0ade306a58acb151795380e84984a89897312c5e345959506380c7a18594a417174c350963e9fc321dc2244b29812202340608fe0936f111c5944323936e15541914f4f8d42564a53cd68d27fd29ae53c844f14d53076426920b0cf12ca60108b2924f230740104f41935a3d041158f4e962b2c546c254498ba61a84ac190fb0c6150fe319958318910b361b0825d0599360e22c80d09adf1c143024d5d9aba360c2278d6ea8430f0c303527da1e649f2a07c9b7034e1a84b725401936e57440d353ff8d521a9c0685069a526165c83451f9923a451a5d7c04d23f12e865d08baea773174c348938f8d423d2494e90cf0c61496e92d8bc0a71b08047435383a6be0c6a9bfc72706ba55ea165d71105954df6673919aa663174c35096fb2c7d4c9e6f186871c690b2e28285972d0e1c7416586af266e13349be52d38ba61a84b1f8f498d42570cb1e8f48863f0c7c958929b848a4a5e22592349f732fac3458cdc944313fc7dc8a20a52b117cadf85610d961c444be41af835e5b9a932c68719b9496e3438b9ca48b2d243458b9ca24b4f2cb738d2b879a19525d0c5670ae22e5a518ca310ada15dc5d04d238dd6466c43186f90d6e1bec68d88371a564d3c69150e98e4e444c1c450e78c6649541ff471f8e4e032c066835f0e3d2c7e7fe8c3a94832c7c520506599be4d22062c7250d4258f47fc80c504a24192701ce031c4d42c612b8afca157141436850a59c821a0471d5091a942151e2a3831499c333846f4507b8cf619d43549348a0e34e4c1cb9234a0d352149c150678a124492832c59306c9085e85882170e35414e1d88856a0a3110c327504fab721c62818c6770cf21764233501b82c2068c0d2871c9ffb1a2c6f4446188c23e0e35386749eef473c02596489ed7389c3438dd89aa72f5404890b91aa600ca7b2d0e90cf536964b68da482af48dc0ab4f638d6634827a8c68918692aae55585770ad22c8255acab50aee15b46094f498ba61a843d089b70cee5bfca954f439c061a242968c1a94b75da452d909a99cf1b843718ce6956b2acc2b48ab48cdb162c336901b27813cfe69f856f1a5d34b62ba8d2c9e731a3c8fd4f33a9da383c2b48dfa97f32fe43448d7a96571a1c3448c0694b709140a2970c836306c452d81b7165536ee36a96529b4b42e49574afd866a382c7fa4a5b94b606c457e4d8f9b76363c2278da49e5320c438087d50f9a525a71cc3b128924d3a316c5d3264e1e843164e0b865e068c19a4cd989321a62541ccd91875280e5418a029c071a246154dffa8ea129a6fac58721d937b62c385209bd7056428584650ac53706b8d94509ae735cc71d4d8bac9e59347014d738d0e37a26b8d6431c1134f6347925b04c219d20d8c1b3036235da541ca83036a296a534ca690d0e2a1a69ac5731b95348636a947a8be317c498783b11bc530663538c189a371be437d8d349a1737642968dc69a0b04bc8054cfd88ba496a677d767152133a6231929499c30ec47044cdb88ea30c43458dde99b31a2471d43a187421492667d277072a0f7a51eca3d12690bf67dd906905fa4112665d4e5080231e663c8522979b0f6c5e64cc98b7a16e426284ec91eb443c6ff802f2ac911b647a802f08d92f2654383af14e52bce5798bc8994343ecb924c1d983a10ac20f84251ec52ca6932937f1651326e87e84c7259d2c068ee8b010065322e426920b1d5932162e996ce983b307421084191ed530767b284272121287e71c8c1d0a66287a63cc0cd2419312e3408bc087c300bc1f048b9a22622e2620d5c32e0e564a5eccbd91e7930fe28c96b10d3930960968fb48c1f3d042038f3e8c1b3094306860f20f53096820860b20952fee5fd8f430842413a5fdc42708323cfa5ecd04108224112130c2c504c12f5633b8679012642e25e6c4090041)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8c932966e954720fc28888390bd2080cb3945e9989a20fc28888390bd22a8c62f8bd3296d17a6551883f0a2220e419f87270dce012456e8b5514a645a42f4920b1f5117a634885e895bb1a442f490111f5117a65e994df0da61bac43185e92c0e315a2f4c52d29be320c1d885e895470124393883f06b62d3c9dd8511107234cc024883f0a221c9c1ad8b4f195e1bdca6f93bb2e363132550c35b2d3e0cfc39394172c22492c70884d3222a465418649ef8dc64ba241cc04929c232a441c89ef2776350c2f149ef867e1c9c34880492c0e3c7241cc72706b62d3c9dd94e11a0e27bc71b4511907e012456e925b0a2228545518b77111e1b4c550971b0e6e34445b1883916c92a8e92d8a15067e1c9c3488bb915422a8c81c8b6a95471b9c6918b610b163fe43284511a4b62a8c5b48a150dc614445ba4add80922b7450a8c451f861bac43182030f6a463cbc28d32988b2b7450a8ce518be32bc4478c4498ab236c62a4c45935a37d43718c4320a631126facbd32335339687e8a1516aa499a5e9c687190d2d868cd8e430e1d2b7687e8049195228544479267161a2d549dd8d431a8a5c6c1758add2c5e33925aac6a10d4e24ac8894b4fabfe1c72500c24918b520fe41f80491402336c5a78d33167358642a88b38969f2d74a6f8bdb167708045fe4a9d97ae14b45e94a01907e012450a8cdb14022d8459d86df1442586454e868496772a84b0c868596761a1459c4a018092336c50a8df5169e2d345aa8a950df628026fac04919b620fc5ed8201111e36745fe4b618092336c699883e95ab0ba41758b60921707fc618483f809220fc485447588ea2dd43428b689217242c3718d0692172f046548cdb15aa30c241fc0491952242c60486e7107e350c6fa8e6b2e362da2735cd43181223ac6a24df5961a29246ecc6df144123aeb8d8be7119920fe19c835b107e22d447591b302be00b400d802f2a623202475c35b06721c9cb1388eb0711242e0248cdb195228544858b7515461bec2f1490b809228544858ce98d4243f2485d267068e340c6a28d071c6a242cba1496990c64ebc4304357a596592404680a112d20d5c57286cd217205549764ca38af22a925dcc6df23792ea65dc852d175125a612b913d2d363c4c266896897fb41ac7b1919a968f4c0c6514aff87f2361c6424a679fe630c2517c999123527b61d88c86935b35a46ce4951868240a44a8838492bb5a5c7fd463d83fe40822bec9ad1e823cc208ad76126060e5c08a456583a20d0496b41a7a74e2b9a07cc1d115fe299a058c1052a9228ba024c049034e1b9c05880f9066e18f4b568ee6834f03e402496e7034e0f3477343998e4e26120d3c88f01f302c40d38337068203e43938f7e81f303e40248cd50162069c19b8b9b0dba1b9ca8680c70e4e15949be85cb198e28eca0d8f4507f23b3c5fe81cd139d03e605881a7066e23840e880f9073227b44ae43d187a20efc85a41a780922e0c36e8b9b016201243468c6b19d633747e18cbd0aea1bec8cd92ff1f71012602481a7155e0cda0d3c6e701620124012857d0b9a1a54b738343034e5164b4693cb0dba4ee45a386548afb5b9c9e593c519d2165c9e1940f24e1069e55780498162069c2be804917361b8ca8680c716ee466c6d6cbbb0ae22e726c6c5050b2e42a4b434d0faa1a2ddc95d919a834f01243718b9b034e343a57ac25f2129069eb7393cb0dce31040d38af50ca9343e36992451a1d15f62be947b11be01245cd950d0dc61b4c687c6eb10ca2ec43318b9c99c717346ec4ca383a632743318c8698d70cf48fd4ba7820a2992024cf7100912e5666991f8968f269c2178ece95eb10bc9e2457da9c602c2103c3bf2299012610380490afa2966b568eb88afb02c419b86e70c79081e0248b9b040d0e660e8872d1991081e65797890dee1b8c6438c930aea466a07cc6dd26dd012605886e727965b9c1038049079a19541cc802501f239c21ccd6e7079a1b9c05893cb18820b940828d8c80931b9c10383092796310434680b10092324c296934518d63d145a38ca3004a17bc62d40498d1a02c436e92ff0dce0c249e58c412dce5a345a382e50caa44645d38d8d14ea01241cc8df5026636b2103c0b10d1a1b741a087270e1d074e5ed868b190d02c62be820701622964675852d19fe252c675853119c6074c6684a598afa343c0588b9b14b2381cbc789ee94b315f47b88a591ee202c41038af5124614d40e98a3489cf13dc40541d383a6139c9cd4af58afa2e6c57a4acb8b2e505a058c0b117365b9c2be8b95189a33ac9e58f6f0c92343437083a9159644c46a98fb89597178ca4494fe9017202c4bc40b18dc615f45cd86eb10c61ed45658b9b0dc61bac43187b512f215f46878b9b0dc64f2c7b7864918821a3410386dd195a2d7410d8f7b190e2b340588bdb0d160264735919a98af236c62b4f6f9ede15f4668853119d53dbe7b78f71973615427b7c57d14b13636186956b14e915f6b56857c97bf192485b457d8afa081c557c6950dba44122bec88f17362f7c29b8cd10a6e15f47b786d30dc65c6c3758aaf10c62ffc7b88d8c97bf223c8b08b9b1d7233fc37186eb10c61ed4959924317bd2b5637588630f6a4acca478ad50d76466a5efd38f0a6e3dbc2be971b17bd4e3e2a88be4a4873ee49598c2aa2c3223c5dd85371721) (ReplayFast.packedGroup 6 0x2ff45108a328b1318442c480491bbd07ee17881fa8b1325442c4896312ae23ac308804929c21b4c49880e51eee1a446838d450df63ca2498c8eb0c220124a70893112e225b461849719262184402481b51c4d25b604c93528b13223c2c44963809218446544957809223ac34586270c220124683818f19b63ddcbc245898b12254609c83368b1325442c480490c222c344ab8b2d1952341c70082e9120658bc37d926721fa33a4398836327fd255e67488df1a061bac8cd88630df21ed464c897919e11626475868b0b12254630880491e39162633f86110092254407286271a0e063c6a285890d9247ea4a8c611009230c2498c61100922cb2475c139009218446bd4853876214523f9c6d30faa1f5c9f088308b1359248e792ed25824b2c8b1801b0346057c572858908c64b12399d2c122924b2a342c0991329184634286111ad2214a308c7330fe61a143208139066e24c437186eb10c621a43da87db2a36254430892cb059e4724475836a8c2319045e886111675254602486d30c4e3152498cc4324ca34ca482c545219d1cce3f9868502723304371864118ce1ccca8d47f38d0a1a1c69987f310a726b4a6f8dd914651fce34386850c821acc1d883a917fa34cc09c833700921b9c18489050dc65c6c3758eeb0ca2214c3f980c5a12e0312482c139066e01243738be71eee30f437d919b25a63ea2342cb9d02720cdc02489050c6a328c4988aa516da2f1434286a1287e299cae1963c92971b9c53f493180924c4a482c905126215e42a88a969263241434385e2920b24142bc8a94920b1a1c35983a907622d345ab971b0df24c0c5ac48eb868e3c4a342c26b29fa02bc34248538df250b49818c9c907f33a419b46b38da6241435986b112e1076698181d91c3520e62bc86871ec11fce43286d3168e324a34fd33d09fa1d749b180f519091a161028e688cbf1a1c685462797a632a2308c6890d0e2f422f1c5e30d621aec8a545e98c725cea0fdc5db03f5160e54f8b088aaf0f4c61f4511804a51e224bc5d3092d11862ec84608a071b7c90245018ace140a266c5d919f911d6280893086af1b6c4ab43298c922bb217ec56d0cbd09ee37f827a80bf012c02f42978db21842145c88921d90a2688190fe837b0374b61413980920c8c288847505160d6c1448139268e06f435086ab065106f63938049064614441a0847505160d6c09c93470dce0a240de829706ee1c5c1af892b27fe263c34f41bd86ee1c5c1ae835f068205941b3854505fa2224194917b18a612ac32890852016420c0c585a90b0606f209cc28b051211d402483230a220d047ba81390d56444a09cc049064614441a084750dce3dd414582890e2e0d6c1af8651256e0d5c8a393ff098e4eec52e90f70d0a0a2c144871700920c8c288834108ea1b9c7ba9147098e13443288627027211245e641398272149a1abc35d05fa1abc15ac4cd25250a2602483230a2211d4145835b0aae4d1c393828906be1c6415a835706530d6c1af83412226023c046960b28310ad634896a72c1e4452144c72700920c8c288834108ea0a2c1ad85e90aae4d1c14b837706ba0d7c0b286e70ca2089c495902f2092402c7749115056a0a2434f4297ac5a0a5c19481808d3f4eec19186e70ca23bac40b937c856b03e414b936e851312ac84382b504d6196434887190996346426786792106569c14480e30d3e3e84429803d27311a168318aa28aaf0a2c02483230a2211d41a08f7522260d5e2cf944c86a31c9c60c432981da53c217ec6911f924732145c47500920c8c28883410e4e1b9c4a882dd06ae492c34283290fe6155c38e86ab05fa58b41458105061a3edc047802712c63f9c9b1865685fb2fa427787272c2224741a88019005602341c181471342252c1f1898105f91fce37380490646144423a872712a20b74b4f891d0e39155e37380490646144423a872712a20b741ab94c324950ca6393832929861c74355859d01a225b41c193ad127d0ca6393855702b24b84a6083292d351a1639389510acb0b744708d3a86af11d402483230a221c9c1ab924b0d4224acb0893fe88eb012419185110dce1a1447588390d320e6423a835f06b6159441f8d0f0dc61fca23ac69907320c8c39386e712a2400c8d9917b11e6031c23a48eb8d0a012419185110e4e1b9c41c8699217a1b1c36288eb06ba1c5c2ae9485099a11a4357803122d218bc6c6865691d71c9c961483980920c8c28886850d4e3e2437386a90e4e0b844a8468580920c8c28885e910721a641cc924b06b643f423ac8170d0a11d441fc6990732205c52e8cdb064620fc37189b511d650b241fc81719b6348a41cc5e900920c8c28886e724960d741ad8839289a2a6c1868a9d0092336c3738651107e3bac551cba116d6466a54dc6e700920c8c28885e92496513441c835b06ba336c0828817153a2a6c5b58d22953b174c998963f2c3e56e254dc651044e20fc1bb813f13ad20fe113865105c2418a41cc35b06be159607c80ad0aca006ca784685902e20e4604883f15aa1a14a698ba8907f30246994839995e2a7440b938d16b614b45ab45e98e4e5a1a191c7270dce0ffcaf7943f0d42174cae1871b064619dc38495e68a2320fc02485110bd22a6c92d8b5d10722a8656a91370df62de241cc6e7154117a641f8511107217a4101906b1ad2)) (q (ReplayFast.packedGroup 6 0x86610c865b03b1086610c80f907fe18fc37385df00421a7caf7421981f218fc2ef821903b203e432084e5820a4bc222bc59b08ad123e3478459098e12821e5c49926dd058e3478319086618b207cc1630dbe16fc0ec83410dce1c9c1cc85030dd20f2c0e881051a3e1394247859301f10f2e0ec81630b7e177c082923f14ae00820b1c1d90b7e1b9c2ef865f11061a5c4538fc90d920dec0b183cb09131a5c7e483410e4e229c364837b2242430405395d701da122444d8388891353c44be871725cd0dee393834106b62204244941720de1c6a0b1c7270d2e3f2445380a706360decaeb80ed02c6444c44d431b93520c6c032488383b2220c0e6865f0cdd220e39381d90b7e0d04441870f0dce247c1c5830d11720d6cb51835f06ba23847c481638b3e3f4c99b8163273d23861a087270716369c09a891d266e4e7a441c6e703b20d04393891f07160c3445c835b06be2384aeb96f901fa220c8a948e18b7e1b9c0ec83410e4e247c1c5830d11720d6cb51835d0bbe127c24e88e11f110fde32b865107ee110a48fd28b11712386373891d19a64cdc29085070a4e04cc82889b691731c9c0ec834107120b8415f924a91371c7438d81a5057e34648a9855909490f2e0e6893f0386052c1e582dd222a424c22c935487971a5c05389a900ca095412882130796380a425c45f1b5119be3738a132c3219b651585350a76323232fc1d90b7e196e2b281d90b2316442c684e48b23238432d85910b263e249ff924a89cb23840e8872d068243dc33784e51171196e47090f709ca451a2dfc1d90bbe04e42df8109042607bc0f696ce8b7f177c1b7813903fa199c393865b0cda197c37385df25d24d148c686e3192242b4a0d8cd30b7e170c2338caf2dd64cc232dc1d90bbe0dbc2b2c5650cb519b632f891e8ccf00c4a0e465b91c2592c5088b8e8bc74ffc789431b83d60c6a1b7c20f0271086644d802083b30dbc2ef85e304320cdc37381d9212e57ba0ecc65b109607642f1833706de199c319868f0cda1aceb1a95c32b0519b631a85df1ac630d470d86f90ada53f232dc36f0dce177c98a42198432212c1b7863f0bbe00840ec85e3066e1a3c4b686350bbe2e046b18d490cda386c0a4865a8cdb19b498286b2909729f41b7421986de18cc2f1833703b22b3462686e31bae31bc63089552b061f2c10c8de486df212c2a8884b0dc6178c375886910c6076419b86d512ae2b34b88836f145a3ffc64e436f8fb61a3c2ef868918de2f6c19d825712d20dbc65249698d122f6c19d89230d1e1c944948f39169e324c36283610a6a2b948cf8a3492af178c425833703b22b3437186eb10c61e7c4aacc6f18c2296c5df97689097313442589548cf31a3c19d82572c920294266808d211e32047058cbb27fe116433c484b8bc6586419b8cc317d6425c686948b10c621a43da87db109525566268adf197a178c661833703b25c4467b91311f86255467f484b85f20bec3e3c2e703fa1cca1b7c1b506de0dc417892a08d6718d498345e38bc6177c31983ff0c7e3e740104667ae220ffa2dac6a10c59128e27483c70b6a14642de962922da128a2f1c1d90cce1b7c45386670dbe1acc32c89811096255c35986812c321f1c3718fa70bc51f1e359884b12ae586434086f712d22fc43e38aac9097199c36f86b30cb2212c4c0c3391fbe22d2425c9570cce07642ef884b0dc648fc5bf8c4690971acc34089570cce260434086f723361bac5a1886309fe212c95a844b2c49260637b89810f8e28045eb49819582092455449698b8625a43754957911e199e359866712ae170c34086f7135a1b8c8ef8a072e35255e35986f70d02255c333ca15130215444c086670d6626b634086e713f5260633389810d65199e33381d913431a5c7e483148ccf1acc34086f712a226843339619135a1b8c17487c72c5e30524d6cbe50a5a2f8a333c66705d2534c55b852d15652686359895113031a0437b895793fe258a165c58b0cde0b2a359c6b312ae1b7c45381d892af1acc4ab89810aa234424c0c72712e226024c7c96d198d26064c091310dc62e0a4c0cfc32261255e4ab8cae92e30d6c5a7495792ae50b24b6c5d30d4258d41fc962a92c727bc8cd49578a8e0762359c6b32c322faca2596728d67258c4ab8caf12960764b888b431dde1aca4b1c88f12af255c4b196191e8634cc48f8b450a5a2d024b1cbdb12ae27fc65781d90d12258c97486e323361be464b833906b654fc39394c1282e40042cd86c9091203424b1c9ff0daa4ba437186eb2336218c37d8c570a5a316a4abca1512a3025c18a494b8d122f6a498c7dd240d0a2622f96eb227a1b2c14448eb8a62324a0ecc5df03b120fe017815e8c2307f448f967324c90766308864103b22e72308c6110b1207f4b39858903fa499448f48398c4e2ff2308cc8703b323ac30881d9107216240fe8687123e18fc1b38337004218cc7c648398b1207f4343891f0c7e46343698021176e3434296853b28b6590cb228dcd224e13f433190f314f6386a0ecc58911d618440fe81d906ce20fa0ecc687123e46343698b311a1a15e4a2d88390f721ef4b21883b0e02076435b8c0c8c234c4c343858903fa2ff4a6f86111b3923ae475894b064623ae47585790d0e16240fe8bfc91d723ac1918afa91d72b342c481fd2cf1184636f858903fa) (q (ReplayFast.packedGroup 6 0xc2471f850d2a6e2e8c47c88671f3101865b5861313520f94b338343038232cc04791b1041603b41048bcf2386456459e83c3251e029cb98917b265218c49d4896f00c21952309c1c1068632cc076845d011e029c36e8613167a0f0cb98928f1ff60cb4a2093228c27019415c8b6b05c507060e0845d0dba17349d3445d88ba1734a06968d167a0c8c019445d878611720edc2e3135107060ed86950382251c1e18aed01fa2dda0e0c1db039e3c345b581c129d203f459e41c183b607040e7812716d6029c0b2869504d61b7401593a90786173cb98928f2dda443c3b284c10f6225545bf840317ee257412789a92386472418483371c7e1434a9b88671f36184c7c5450d9ebe219c7d141db8d2a544c5b58f0d272e2dbc5c0846f16ea500c5c793650a1a16640ed4b8f928e2dac2fd94e896eb2dac786926b2a4a2dd25c0cb6b272e2dbc017801f07860e8c9294b7f96d6193427894f529d12dde5b58b75967a53a25b7d355251e0f242784b6b8dba229a5b4d1930f6644b48c092b125364afa414d1930f661ed48c087d5105248ca5b2c6d71abd2d8eaff941693f715cc4bc81b313f520f617b883d0f76114c289c8090a2527fe36e89fe96c3091494b855291b71b6446d4b5b8e5216dc73b8b5b22021484293850923e92d6e88e90df005e141c8fa852296b3101cacd87eb1022150a5abc5592b712d56262921896a30074af14b4781124932582cd1501f2341a10fd23b043e41d4309903e94cb083c758898dabe62634af894f917b926365e195f11865262e37394210091261e0e88b8f2632575a2e4c3410dba1c9c8fb44e79b22139a00ac0151b7a008431983ff0d1a55442e493ca89cf36ac00a8dbd0d8600546de84e7160a14ec5d3487987ae5b9cab047cf8d26456491290b489cf139c63d45c78e0253548cd44e7802a36f40b285c70b1207f4273967319a1139e00a8dbd02ca171c2c484e70c6600546de802107fe1a34aa885c9a4aa17344c6801689cf00546de81650b8e50c46cc852d1b56172431983ff19a200842e6868d24aa26e41d4928709cd172600a8dbd02ca171c2c481fd05f61ef4434852d1b563f0c37545c7802a36f44c685c71b3214b418a8daa8b8f171ca828db089cf139c6d145c782ca00540ec8dbc86ab191c37942d18d2a173401282572dce3e046fe8d52823313f493b83c519965c92034c2e9043621e4959401598f61c8c3778723168e34745aa8d5506b61c6c34d8e11060a29945c88cd105d200844c589870c66191c6da801517fe2d444bc401584361b9417492b303fe58dc3dc87b30b8e17243ca87bf295e090418182ff05a201a408d811906aa1f3c00a4b5599a200845aa8bff1cee18cc3238db51722086c5a64b558db62d1c68e872300421a5496a4b518dca086c01087b90f6621143df82ff068e1c6c5a2869b228236e25a6d2b305aa465a5a3ccd1004239dc3238db50c662e4463d87230042464c3dc87b3108a1efcba183470e361c7434d85a1228229e46dc4b45804a2d3a140c2d503fe0a048f79472968728846bd4b4198460b545d84b3d841608240194b3b81b601da202c47f080a1d443f19173071e48441dc860929552c360c080ed2b811a7634e8b5118da07fc5fa4b0981f20cda576c08d0126129256ecf5b0a963c6a560c12b025a3c9255bcced0ade3402330c6810daa215c7438783075207f4424866095674bb436696ea8cd71c943354aad8d265042554c6dd0512173412b940d099a423c9768f2721461b42551c20116dd2a7e3968a9d8dba47da54dc6d9270d2a5e31c85c10c2d2a561fc972491af4b3448b44738a3643ca14cc47311ae1142026c04d26b6581414c85ae94ff4e9c9994473895a11cc43544dd880a1372214c7610fca12ec795842894fb06740cf946494af2c7452b84071e990f8600d83e094f74e5c2784a5b857a214252bcf41204928ee11392b710a128ce3278637201528b626991d29457410425d904694432f0416a8c30942f0a8c9fe82a4942736dc1524a118d2a5b9ca2f4a0787b2518a2c1d0f30b05280636d8723217d27fe346936e939b171485d460787a6181a264c4c91399088e0f4822293f744a40b849ef9c6626de2b78e08936b080c74349ada7ca32924c7cd750ade35924b4c2d517b5255e4ab916b1691255e100820516b925566ff84f2923f1a245a4438b8e0a1c341c5463f821218fa470ce330ae237a245cc3af18fd117622e928e9137329c2b78c949107359c2b78d7690971a241028d208d3f17644b344d99c6613646de4583a6be5a22280ca9f0b06140469a469d8bbe2cf21dbd65f076d0a5634b82950b1119be048808d054119b612980228cbf3a1c657465b81225e2a31fcd79228918b634e8fac89cb1ed48c940b18162223c07c80b10a8e0cda191c25507c902c62ef86e703b203e419b80b10c7e008432095ef09ca1a7a185c45d006502c607c833703b21b9c2ef8323061602c41a193670c5a07f49ea86670cb648fc33696731475196e32b814b1dd213f408490f3006518b61f2806504a20b8a2dfd1a12bf902c62df832303b2177c91f802124ee14f429b83a901624dc450b45bf8cde0c8e0ec810501f20cdc19186eb10c61ed4a168b832a364bc2191c68f0dce1b8c4c78ce685171a3c19e828b1bba212a145c15925290866a92828a81f303e410c85df0645) (ReplayFast.packedGroup 6 0x3f3c0379413005a039c07780eb1f6a053c2e591dc829f06341ca8939109a1004a7292171916410c06784ab208e0a7c2a587630eda1fa40a78455062609a449a406f801e014c1ca83dd23963c34007805323960e541ee806100de4ab407e8081005a003c02991cb072a0f74030893903be17cc2e685cb045e031c133884d242e24d450541df9d6e4e9a037c00f00a6472c1ca83dd076e3f3c019915921aa01841e391c11a6e412c0ef85df00de470480782e10196033c15c82bd28aa49c481a903d06aa0c5c4b29345149e07fc5bd406f9e7a403c2388939206e29d403793a30e963e2c401849b22f241121e3c39524124124b578f3d08560f1c5028b89171614b43798b92878f0b8406782bf2e990ede007805323960e541ee8693011e03b48ac8ae7001e014c8e5839507ba1a4c04780ed22b205a408680331d6e05dc03081792d321c3c28e835526c21f4c5cf8964821b014c076810d25a20442086c053021a5abc0a1416981da05cc573400f9272143c1e39045001e2adc7da8aed16ae3cf406f83b714be04140a18c77160606b429f880d10221d843a3829f2b9257a49fd8168876f0edc8208a79072a145c1e3904516ae3cf406f800f156e3ed457689391d6e16ac2d28ff7208e067ca728b6b1f9e0a7c3b387472b9257a47c5900f011a05ec23991f103ad2dae029808f02e603b482e93b294f32d5c79e83c7208a003c55b8fb515da143c49c903f260604a43a0876116d616ac53c4b6b927257340944b57801e32fa576c419084e40fc575d6af1e792ade00783c7208a2adc2138f3d0266020255bc3c7208a0edc820800f0a1e24e428f90470b4a297c29f8131101e5b7c7fb43b7878e41141db84fd22a1047e49c913f023e1d9c53ccff7053e3fc47e743b7876e16ac2a0d15d1fed0ede1e39045081a003c287893914be14fc0998811227e3cf2007c00f08060f1c822850f1272091c82083b7020a040493b93ab1e7a44fc3b388110a7e16ac2d28ff7208e067c0b98fcf053e04947da43b7878e003c1239041247e100c822850f127236bc7c583b7207e0ef421e8f3d227e25f43b38811208614fc2d585a51fee411c0cf8b5703ae3f3c0988441853e3ed21dbd599007e11fc1db4247885e49da007c403078e411428789392092240c0078105247e36bc7c5824707e247c422088110e8e572479e843124ed110649c8eb70a7e15042d2858908e6411a123c6f309fa41242208449079a04cc3ae95ee801f0f1c93b83cd001e091c37995ef2091003e0079276878f0f1c93b49b7886a3cf21e3c3c7136e290e26084ee936f26dc21d8f3d08060f1c91390410a1e410c5219047098a13ba521c393127259a44be8ff7146f5d547c549b789e60f1e1e390410986547a1e3d2771272126c2468f8b20860f1c4db89e78266431a1e3c3d3078e279c0108413209228dc20a93ab1e7928de869814293df0a7c7e749e7927249dc24d83c7091a3e2c821807b136f3cf44bec41511a30e4c25a88d12b9124e649c8ff712fa24e44d6c8771fed0b161629034931f11dc868497d9e7a4574612496fa67a33ba4a6c4b30962412c87590469273049c09788751e7924c642a8f3c91df11dc26d489b81d23ed2228cff10a8a156422890428493015c9ef8248910712b48214867a0861514256893108a11d967e795d320851cc68b996be8b33059c7e7400380ae1ffc3fd874524de000c038457f82ca059c7e780ed274115be76f928d04d609bc80792bd20690c6e2d3904685031c8ca8592490e3509263fd92ea83874b640e18599050209242b7873f05aa4bda140c2810afe32ba140c5990afe0c6c0e18281131d16664f381c304d615fc0638f3e8aff15fcb888f3288af1b6c3918fc48503115c14092f68adf263c18dc57f25ee15bc18d87651ad226b22b7c5c913cd0c6e18d89ac891324e49eb431b863627bc4f386dd06821cac8fb857e86371d944f3834106364c2c4f7431b8afe070c799826b13ce28dc3478f3f08ae070c12489e71e6609ac51b8205063650543dc81451092305c95a431b838608148c794a50635115e703856f1c5d0c6e65a856f196d070e2bf927913ce1cc422b831b0d2e12244538fc903861b149ff897c88af1cc42bf927916d625bc6b080f914850c6e2bf92790d2e1cc44f388a70e4e3f2436386c908ae16641bd911506351cc6398857e902f056479b473192de205c4db8730902f1cc493c88670ade1bfc6498d3325ed1cc64b7927910ce02c44f38883156e205c55b88831ac2219c39889e706860a2c0ac889b1c6232cc47381ad12f207f43da80650faa514a433c9e700c21d92398c73113dd205e40b889b10530d2441448179a6215bc6a04731931e279c398881700c202c4521473187fe279c3988cd514f2374c0248025129a07f4433945b11de4aec1a487b30466362253cc7310c824aea398c3ff13ce0a2c030844d0e6259f40588829069249ea4b7c96f24f128de14580c692df279c500857e90cf219c6968d2490cf15bc51b47659c0215bc713461381460f5c253451183fa2e6a286c35f2c2111766c28cb11a2a2cdca138e32838329e4357406183820d0c65980ed08ba023c5b580a702ca11c413585df0c260f944d4820b04122cf48ac8bcf2362599c1c693a907865cc48e1917b22a61ec494793290c6214449998337024e018457584030c9a)))) (q (q (ReplayFast.packedGroup 6 0x1bc2018001086a4104acb87eb0ece0a7c7e78003207e003c530813b1fee061c8c28005029e11c423d80431f15053e03784032b2e1fac40887e70fc2000c81f8391127216141dc854503b23fd42a181a50635047e7da9043000640fc0378403001e24e479e803b017604743a08761053e053a08ecf3d127201d4ae48a05045e45f47c540bb800640fc01d806f080624e40b292631f1605ec0bb8ff71f9e48bcb6e4003800201bc2018939087610b479e904100063ed405d904311a2565c7c587eb2cb21d9c0bb89ee81773cf482083171485000e0008003091a290a001c06f000210b4820843b1e7a100c49c9043000602ec0bb800a817724e405d4003a08601bc000842d208210ec79e84031272000c05dd659001723447c54003801e01bc00084392092240c1248ff71f9e06142169041208612d421d8f3d01b6100c49c81650006411c26281a901a20a9c3ab400384d25652000c00f208a064481f8053000216ac7fb819f032240fc03784031272000c046809312063e2c8219049087a10bc79e88d12081000e7da9045000216ac7fb8003208e064481f806f080624e40059041017610f479e811f227e15143b3829f1f9e1564821858511a211c451b40bb9f6a002c0379045000216ac7f08ff6801701bc8228191207e00042d58ff7023a100c49c80bb016a12cc25784ad09ae25348259041208640dc21784312092281479e95eb0e861d243a787390ade0b648f48f8a8003064481f904500de003c00582491f6a000425784ad2082410c2178431012625345028bba8493014c0cfc0eb057100060058191207e014c007811d208200040c68fcf02e64fda0cdc4771f1504760019047033e064481f8053208a01bc49c8395085e10c426790491e7a240c06f80d1054e24ec7e780ed02e64a149f9825900650006822806f080624e400080130e82047451c8f3c823b21dc005c191207e4114037840312723fdc071811d086221548208fb5095e002c0c382a700261de43fd92152d820d9c171903680271f943b083e90026461208ed0451fee038c0019047032240fc029806f080624e479e819b04923e2c08e95c9037e050c3a581a9100615fc82184ad11dd09260718939011a02a46d78471092a410c04584ad09b61ffc3fe87450fd25b74af48009201e0fbc8be828f126a40dc6cd82492079066e79e90451fee000c8238191207e01bc201893902ca06fc7c581771f9e0614915877d0ebe066c22041bf81c624e401b95c90e861d1c3a7877f013a4cd4b5084710ec9066e0b28f3d0006411c822893902ee3f3c0c2922b0efe147c89f904080074114037800302ca066c7da88551e7a0b4c0df8ff685a7003c0cd8fb501d6064481f8053057304c408841bf88065654b6d87808337000c0b29045096216940378403127206540cd8f3d037e1d8415c91851fee00148c3419b822e15ec0c8903f033601ba001d045096216942bd8191207e014c037800f00063fdc8718fb5057206fc0cd8f3c837f100c0df42b9832a24e43b08821053e16047e785451fe106fe06f84b10b4a4712001d045096216942bd8191207e014c0378403001e24e4071818b00063ed402c81bf112629842938fcf085e10c41db829e837f06b42bd8143033710c4293411d801e24e4530859913f9000e82285a500de100c42a8f3d023a062c07189390ffe200400187450efe572403b95e9037e3e2c169900f22fa40da0c8d04500de100c49c8451208e169425881911fee066c7da88551e7a04a4b5d874b02ca200c1e3886a833712c42d292dd01c624e441387d110021e0426d83e12e1106468228451208e12c42d2893903363ed40c881951f9e05cc7f881990a8a075c2c0813b104a3cf43a2812883231144823904503363ed425885a5075201bc201800f1272064414f83dd0ed61d9c82088130fa21d1c2a18581025215142a58f3d208604ec21b910f209230e492a8a08833704c40cd885503ae0ae479e445188aa3fdc43b806f075211547fb84731f6a411449c8f3d02521d043b087dd08a227ba22ac3a900de11547da847390aa59d222ad0450b56038c037840308e60f1c22a8fcf01da069480e886702bd1156822806f08aa3cf42d58403001e24e414f83dd0ed64104409843707f2150c988904888e7061c822893902ca48ac3bd874f22463e2c0bb97771f9d115682285ab01c601bc201893902521d1c3a5877f10065c240b283c709c10f860b283c687bb20ccacc43c788e211fc6d78f8a876f3cf449c875f0ece45dc3a382a72b9201dc7c58a0506ab467411742b9927205940bd90af1f15077e32b8c59209101be0378cbf207e3cf421084e682d332fc79e414fa7ee3f3a037c1df00de410400789392d5e3cf420a82b908e2053c3b38317208a12bc1aa80df1fee05a43f7874b2b925ae47c5416988e2077c037904100a6003c49c959707d2410c1c6800925fa124c84f8ba500e23e2c2e8874302d21d3c7e7809d053e05948718fb486ab12bc20a87ed0ffe45cc3a283e900125b7218bc939093612347c5897d20850ae60379041082a003c49c9579072e410c4be95971f161facbaa92a902ee1dfc7fb81651f9e56540c29047245613ac8224269a2ca565a0efc06f001e3adc07880eb07c24b7c9c5414f8e8e24e420a913f2b92411424d8f8a80df014c0078eb723960e541ee8471076e) (ReplayFast.packedGroup 6 0x21aa001c00500063e2c0bd939b00010016002903f00063e2c0bd8ff702ee3f3c0c2800102ca168c49c804d1e7a00ec06d81bb0efa1d142108070809b000c7c581771f9e05fc025816500020134261843500fe04cc7da84ed01d2168c75b8491093a410c2d790470a9612dc411404d80063e2c0bf804b00023adc820804d09d2127403f85af0266149a026c005207e0e3c02e80031f1605ec7fb81771f9e0614043817f009605940008eb7015a0134907829326ae16bc8079035208e01040f1959b0fce1cbc42a889a809b09ac2d189391d6e40dc07081bb0efa45cc3c2959b208e013426285af201e13b41488041087e40d4824906303c64882002c0031f1605ec7fb81771f9e06140b28001000a126c05c809d21963cf204ed0410b4624e406d81bb0efa1dfc3a2809d2da6403a04ecf4b09363adcab3828f009a40dc81a8a2b2c1900160018f8b02f63fdc0bb8fcf030a059400085a31272411407181bb0f02200c0029041095e02745ec84de813b41140029041095e000c7c5817b1fee00042d1893902ca038c20680b4800b0014037d6bd1e7900160018f8b02f63fdc0bb8fcf030a00042d1893902ca411407181bb0f02200c3be874502fe019c0028b3b2bd2403c8c1945700862ebc502842f24d1010e23884951106136a002c4272089000e00081650b46000c81f80051e7a010c7fb806f208a109c06989392b9206fc3a390470efe25ca037c06f1f9e05e40218ff7000a3cf4001903f0002023c06981650b4624e404e80b920821054ae487430e8e1d3c3bf81bb2b2a0624823903d098a47846ca9035013640da05cc42d2695027601b80d31d6e11c424c809d0b5e1d4c823877f2b2901be0218ff7000a3cf401b80d3012a00040b285a312720514b5081810efa1dec38387450e9e572404e840308e23322021c005000640fc0b2800102e63f3c021915d1f69010e49c818d008616c4823829f0ec61db40a685450a964314821404381d2063449c90a7208a3cf449c8741084e5722002c9ad008641140008003207e001404a81650b4624e40d685b70b7a1c1c0c0806f2082103425780b5816a21547da40b5830e5c24009877880df014c218851f021a041403f40438002000c81f800502ca168c49c843b13ce431c03d8fb5020a3fdcb84877d0ebe04344f7400581b203548228ff7039e431a001c00301a603544d68f3c8007000c7da80051262003e7e780010b4624e421095c90e8e1dfcb5085408017433c290400580063ed41d481650002168c49c8eb702e605e47fb80052082101c005847108fe11ec822904310aa3cf4b5d95c9208e1d043a385af0ab21f943bf88410376199405c821e801700fc49c8043126100160b98ff700063ed401f81650002168c49c800508e202743a9877f0376062c08f400582e63fdc047803f02ca00042d18939000a02743a687530fba1dfc0dd80b903160624823903d099e3f8c8f08d9b208624d4b68400588fe11ec822800b2085000e0008b71007e059449c80050fd61d4c0019123013a4104822847108f6410c867854500163f3c0c691ae8017130c0b28fe302e6411c7fb96bb136e13b2002c1650002168c49c87670efe0a7cb848fcf02e63fda001c38f080e00fc2d189392b32566c1f683e92b2e41148238609017212f482185b120963fdc91c826b249e40dc13793c72069000649c8eb700de100c0008003207e00140058165001e11c42488f8b007e010c79e843f086a215482490411f6a0e3c05a809d0ea21d348b9875f08524c7414f904720963f3c0bc87111c3d02d603780011272100c0058165001e11c400284911f16000c81f803f00863cf421a904110aa3ed405a80d525463fdc3f581730ece27ba021d5c901a64982007c00114860012005c0050002002c2488dae801700040028003207e01bc2018f8b00163cf421f84352092410443a813b1fee0354007900f0bca0e3c7c5803f098213bc23883b90fbe1f8c3f28751263a0fb404f904b0c124f1c5cf400f80163cf40378001086a215421f9049008a0014260809300063adc27786f313c65a54af793cd129e53ba005cf8b001603b47e7806f080624e4ae487410ec203ac220400b80020014260806f001e4efc2018f8b127257243a1874f201e13bc2388edf251a09ac5cf903723661d6a002c0431f16003c00280bb0016001442a800300de111c0218f8b1e7a40fc0b2817b1fee5aec08fc51f208d02ee075965c8087002c8248903001e001442a800300de111c79e903f20860e4400084031272498cae480d308f605943a08edf11f21f7413585df0bca403c02890e304223fdc81a816704de12e47e790372096068415f885e8017001442a8f3d208600040378403127210cc820800b208601bc0008433208212d4001903f000a215479e803b00ae022c201808d008605940bd81771fee3f3c06d96dd2d7606143a090470fe213140d482a701a1010e025800f236a00168218003207e0004037840312723ed40028433087e410479e803b01762344acb8f8b0fd61fbc6d787670e9611c414f96dd0b0a3f3c7fb854503324152002d043000640fc037840320920014025804500a23e2c79e900f045e179447640059f6a410c001903f000201bc2018939023e10d482095970fce1fac3a78767053e3f3c002816502e605dc7fb8f8b007e03549ca40059272)) (q (ReplayFast.packedGroup 6 0x1c34382838b25160e1a007c90301260c2419b907f138a27c422789a280133044a26400583c60932001c0e1037100060018009207e00147da80eb000241141e39277276e3cf403b803e800300240009277000a3ed40758009207e000c9db8f3d0842010a000c00f2082130c0028fb501d6002481f80030002168c49c8eb70e8e2044026805924ee14749db8f3d0842150c031904912060ffc3e981d924aa08bc5c64063801240fc00180051f6a0004007904124ee4edc79e84210a3e1004075861d277e043c09885b91ade008202cc00f20820024001839f0a325e1a026c7430fc2003c8208009207e000c0008403086a13a42198f3d1b5e412437a803b1f1601341c6839d07e6410c23d91090771013600790410866412448180010dea13a421a80051f6a03ac004903f00063adc02686cf0d9a1f4c807822f0c0616242f28bc2809b003c82084351e7a000c00084e91b5e3e2c06980570e8e1dfc3a28741000a3ed42d1893922ba3fdcb508fcf28765d2c153851f208e01349ac855b208501360028fb500025d2c1538003252250ec0079041086645747fb84351e7a13a46d78f8b01a6021402b90470b7215740c587071b8645dc12e84bf065e1c4c8254005801e4104004903f000624e475b8005005e03bc07880ed1f9e013402c8f3d0076018c8228067245e0472033c4c3086621b2031c0591e7a00140768fcf001240fc49c922f02510166002805900020024001887502763fdc82280e3207e0f1c02680ed1f9e168c49c829f0ed6200c2704059800a0134077802f0036009c016800f20823adc21a90c91602172c010404d81e203bc017800f2082002481f8eb70806106420f804c800b002481f8005080610840b44005822e002400180051f9e01640318f3d008a48b2031cff7001240fc00180010b4624e4033801302861d1c3bf96a123ce3e2a02cc0051f9e00042d18939053e1dac3b388130e8e14fc287804310ee3cf2021c0031272572401fd65d1f15001602c8009207e000c01f9047032a010c7f89303021e04ec79e8063208a12c4002406380064a140048ff12606043c09d8f3d062615140079041098631a408982a70002168c49c804b00a23e2c80780852b92034c3a080bd0f3212fc12582c52095010e01f8117001e4104004903f000600042d189391fee16dc0218f3d0286004c3a388110a7e143c0874043808a48f201fc08f022e01640079041001240fc00184cf034a40744e38ff501a2410c28c8545054e022c087803f1fee050c0c3804521aa10d482284ad01c61d6201fc009207e00042d185b10276411414c8f3c802700ecb6e400f801e002493b400f8006003c7c5801301763ed2009c117007e000c0078f8b01521a5c1f38009207e000449c8eb70a4e161c2c780e520aa16bc7e783dd2089003e1f380030002168c49c8013208a003c7da85270b0e163c2d88ff51fee018c7e7400f807e0004009904509d2002404a903f080e003c2538693004100fe0219043096a000c6d78f8b001240fc23d803f071e101c00085a3127248ec3f387eb0fc220441dc81d90a85010e0018daf1f16004c82283e70002168c49c800f1f6a010c51585b11fee018cb188fce80c75ddcb50400f801240fc203800312724edc79e95c90e821f94acd904701e6003a021c003001240fc20380010b4624e491d87eb0ece204414f85431f9e162407693be8027002481f8407000600042d184af078e0364b6684da8013004c82280092082432c79e8415002641148658f3d000659647c58053127257243a087470ec22044021850f022603ac07689ef1f69010e00085a3127214fa009c0092082000c49c84af081a010c3ff87fb0e8a5b1482180631f16572479e885510ea04ec7da8ff7030e004a031c4951b5d010e004904100c601bc20684af09aa014c00180010b4624e404e8f3d01be010c26d8f8b08e25724abc83e30e8e112440885fb0b12150a04ec009208221d409d96b51fed01be20684af00060e5c3c590432d8a1ffc0378f3d2d5e04ec1dd8ff72552066c3f6406f8002168c06f80430336136a031d041081a12bc00180010b46018c1cb847520864aa47c580d9131d018e2879041081a12bc26a80010b4624e429f880d101e1f943ff9597208601bc2c3806280df51dc2db4063899656e48c884711f16036426d400980de018c0018001001241142168e6d2826145c05c939103bd00260048f8b006e018c00085a3127201dc23884772086433c88384b10b0e411a03bc939084e57243a588030e8e1dfc3a1874f01a6000c00085a309b612c425984ad208e412c821901d012615bc7e790372d4225347fb4009800624e40548daf2cb212542389045208612b4b5e8f3d01be109c02187ff0ffa1d143f495e900e201dc807800922fa0a3c1f78a051a6e28f2031c0030002168c49c80e701d603b47da8fcf00b2021c0c680631f1636bcb2c9045013a46143b5880315d6010e0019659208a36bc00085a301be109c021409d892a410c2568939080610c42178f3d2092037c02187ff0ff61d143f88077054e0d543b7406381d63ed40768fcf072a24e404e84030862018c79e409d81d63ed40768fcf031a03c407780e70002168c49c8eb7230a1d7c3b3877d0e8e5a847fb807b1e7a5724213842b009b411482484c310d9001600180010b4624e41e3812922b6) (q (ReplayFast.packedGroup 6 0x5d45e386f705b105d65ae804d154a0c5c5dd8b85036a15cca808171012a4fe40a2817508622d2419d825725da592419982e703fa539a218c04d16ba2e141698a0d01fe025418b8bbb154a06d42b98099161e2e7437c9139176105d65ae804d154a0c5c5dd8b85036a15cca808171012a4fe40a28bab16ca0ea40ba8b4901322c3c5ce86f913762ec20bad2ed07d25922026c43102ea2de4026925b248a56940128bc688632db45ae8979224e05d45bc804d173a1b6433180c9176105d65b6804d062e36b45ae82eb0df605d45dd8b85226e496cad28bc70b9a49141a186dd23261ed43ea87b3230219fc18988d511fe525c84d8a0d00a2082412280fd05ea00cc7fd867a82eb0c5c5dd8b6d02ea04145d5836b8a5a4c045e54175941a0c5c5dd8b5d0a762f2c39586fb009a36b421884351b8901365ae8317177611245bc8b6d06d6283402687b90f6621248c0853b179623fc5c283412b6611445e38bab08aa0d1c50085c910a22d240ba8bc088ab0c5c5dd8b5d141a23fc5c295b3178e1cac175950328562d22228c36b141a143c218436b862e2eec5ae8449020a2eac2968bcb03862db45bc86fb009a1ecc3da91810faa4c045c283491052426c6e2836b04e22d22224c3170892115c5e54449862e2eec2968bab020a14ec506444188522d7221dc705142d10d633f962d248910c618b8bab0a5e2eea214c97916d9108e29584e681ef03dc736441f8ad6249a12cd68d04b102d611b80b48007062400144198ba61a7a207c57510a50e462bc83908027108400943f38ad249d21f4c0ef277d0f862b48d5087bb036465843cba4021ad21e3c09115e90eee854944c86fb0df431243b9aaba380a1dbc69128b10e8628383a0817f02fc51443b39caa560a1cfc57710150e46345848a86ab223c84843298aea38e20a5d2770295001e1188006863f100c50f431b86522f7a18cc4f7029247647e392ee862f235418a42d99b8a2db2169c2d906ce0b4c093933a85b32eec16c852f17550b661b382d3024e0c1c9bb42798ae609dc13c93ea85a72f2c5ae82d905a62eaa16cc53517950b4e5b681d90aa22f0429e8015839e0052165c1d106821cb409386df24ee108c2de8b71241a0f2c18695a9157e515c4e585f9199d03dead4926721fa2b4450a80f6858b510c8a642b98da6171a159c2f124ad0a9e2e6968d2dd600948c58aa92d1d0a667168d0085270de41138f1f025647f478a42918d4258d484b825105010a3e0308aa884fb49dc6fd40b98d42010c05c4269ad2e365a12ecf912df628b212cc0f105a109362998dfa8497080c16a970f158d09261d686870c86080c9b6951a845f329c4bc8d00843f37146804211a7fe353a0b4c16917d9078e19f89f283bf4bcc02441cf879a439a0e5c72726f506fe2c6950a837717a498682b281ef0d7c36d858d24ce06ec0df918901ee00bc88e8520837f149cada861f27a106ee3948895242506e659a8b23089e2c4a0d6ca6b151d06a602895e4833f53ec300419b956a28c451f8d2b15ad06662e78604832b45548d393ce832305245b4418d86b24de20c5c60d128106165678b35165e2b845d68aa683032a4c65c81b50d3905ce4c6902e82d32a8c684415d88ea4aaa0a7c1cb26fe5c14068414d84fa0bda0a1d4bf270104ee626821b16b9036606c942d12460c52098c8190f960c7a05cc7270dba1a849bf80b91ff1047e37381af009103ce1ad8727168903a607980e9195e248c392811da4ce30641b1836101a104363b4804881d30364a168659066e196407180e90dba0ce439691f726725e2406c8c93193a15a427b86f90da621bc8968dbe81eb1b7499f40e3821a03d465786f701c62b241ff80d91926321c2ba8962821b03d465786f701c62b241ff80d91926321c2ba8fc3233503d6074868d0dba03cc39291fb0b163fe465680f51ef60cec5ae8c6f18c217bc62640f581e61c942c58ff91f86036464980e3190e15d40e980f518c21bec9b4919a81eb03a436e80f30b9a19ac0ae90aa81e70364a1640f18b9a5bac104820b2d1e119401940e3ae2203a434986dd01e20cdc0718f7c81e303a419b85c9066e0364649892301c614b41658ca481d332a407984e701d232b4a458ca9262603cc27380e9195a170406c8c9310c620dc9a780f081e7036447540e987f203a465280f3193a14146f640f3995203a465293130da63f0c05886eb190e189c432866281e302c464340e98766036606c8c87111e32942b880e90b1207f407980f1107232a2079c0e903b232a487383cd2a7903c64478a5881d3223c65281050a7628d2071c0d90e4a50b2070c96916b9036605895051951035609280f520cd02f602580ed02ee042a05dc21b000102e63468f4f081e0c6202cd1bf00b1002e81d800a816b037498f80390f3902b63488f8281531b6487a409d825a3c7a03bc0a9013a01dc5e08ca9186207fcb398d0680ef02a404e895700ee2f6cb398bea80ef027405480ad12ae083c17280b518de25a403b40b5813a02a4b0c40ad96722d72054c09d2532083c3198a672bde31641ff931506122be40548689294a02c432082050f7a2e7475187010aea2bfc5d540a985ca2d0c31e8bc0813b0b9458a820f131a01de184902080df59bc32f4067a87238ba031c6bb20d9016639382e1222640aa026cad505f1010e39393d8807f) (ReplayFast.packedGroup 6 0x3eba088ca2f294902760b8809c80d30134088806910fe0c1439586ef0db6090427e93e92c021874aef4267a74e423c17a424d840618e4b8f4111822221fc182872b0dde2ac4034824190fe0c14087413b827632b2088c069022201a443f830502e33e54087840129ca13f463c4119884e139a088c87f060a027207bc41509cd02769f4810e80d715d41018687076220f2034c06900d603dc04e406f840601ba07bc72b229e03dc39586ef0c8e453c319887f060a1b6c08885e71f8a05c493b83a90482046454342418db61bbc319817109ce14e47138da11c5d05c67e284e7049a2a1c5e48119951a5dec52a41118e56453c27386ef0c8e21fc18295d9022204642958a728233453c29c84e682230934540409d80d21cac377887f060a0274329811909ce2a2c2998e04813b0274035872b0dde18cc43f830526122ac46868e351c0a4c9c10192f90be10276035872b0dde18cc2f3809d2612343471a8bad1c79027639586ef013a194a035ccad0e56453c43f84e7060a28d4299853919260b2c652406980d2182443f83050e561bbc329811902e201aca2e972505b65394a5d409d86821cac54e406b80d205c4035860910fe0c1439586ef0ca604641a086cb0a122a74120829305fe0e040e890610102182436d8a7f0222379c00e822504ce243404e42ff8c12141c16d824110fe1cac377865306822a7428285090d9e1b2c18281190db6020453f839b0222379c302801d2c16454c063837d2c96261c785851b163a139a16dc72b019a46cc2008f668527142443f83050e56147409291b31ecd090643f86090e561bbc3298341153a1b3c365830502321a3436d8a7f073618120b8c6090e561bbc9d88652813b13cc04e821b148d027627386090f5a0d345fd406b90fe0c1450e84e70c1214cc43f83050e561bbc3298119183501a623e887f060a1cac36d8367013a24bc319864d156201a45f58c1b1862287410d85c112ae01aca2d85e70dd21ecc6a5811b85d21b943df882b22860c0c30b84f5022e4542034c87f0c660c140ff860900d252d4228406983fe1b9410d92b300d21ee441d879527ae09040968a86813b21fc182809d08fa1cac1b386ef26122ac4319843f2e8e23cc08d8e01150e14bc713409d88fa21fc182872b0db60d9c49786330c9a2ac404e90bf0237080c2e0829302360d1c0b882030dca0ba410d887c8527080c0ddcceb0902371a08dc2030b82046c0b8d26519ba4c3c4cc8328823709ac035934314d206ec34d885080d7086c17486e5040617044c1945b1ea61e443e088430f72015c035823f06060bfc2f4861710760ab408d84bd269e267c16d409d8c1221fc1828e01150e341c10d809d091205c204ec87f06f2089c149812f23fa02720b8cddf13be0dcc925946502e2385434d857b1c6e13dc4e64383aa7e0e0a0b8c72b2c22492ca62817089131cac36d90be89031a1c97c930e88ff03ac4b393a688fb1cac377887f060a20b46528a350a7214bc6498ab109cd0e463fc839088ef4f5499944758c1e108420a904c88e70afc52d445593ae0132228cd0727ae343204ec09d1f5511261158f2e86530bdc36083288487463c69f406d85aa01b40db82430f9244ea220c155099a5c7485c868f19021c4c33b443585d221ec4bc44318b82212a214c34313e50fa60e1878286d71b8c893886528b6144437543178b82546c10186391ed9045627f87c50229080631c82d50402122216cc57704060bec7f785130f750b4e101804c8393072402442898d0e15c4b89424d8a7209320d9ca75009905c635480d081e3356408c404d82d605d49808b6d02ea05ac39580f1169201345528b5d062e2eec506810f12f227ec3dc809909fa1bbc41d8b9d2a0a14643198b53178103c60ba804d154a0c5c5dd80f103662834980816b97962db400acb5d009a0c5c5dd852d175615440ec8537002a2f02078cb5d085205d40268317177603c45d5836b021d03c607882890f7a05d45ae804d154a0c5c5dd85730db216245e5872b02d6496c38086fb0dee2de44b88bc682d705d4395833f0d2a581a078c04d154a0c5c5dd85730f761dd40b5814502e220bc3d9912d02ea0cfc1448b9d05a603c423e84810b5a15ec9da8bb1029215246df8b7881e32e740fe91270f7a2d740268aa5062e2eec2b986d911aa1c0433188cd0dee2ec45bc80f1178d0b4e02881fd062e2eec0268aa50ae62d7492d8213119a445c5bc42898dbe229c0bac04d154a0c5c5dd8573170a06d40ba867f05b20a245e3909d1896569419d82d327f205c40a2809508821ed43ea837106da0b3c1a382a5264a0144104855707d10b4e5ae8773224e10a2144c1750dfa01345ae8b8505a6283418b8bbb154a06d42b988d50862288c1448b49248a247c5878bc102e24bcca59877285130b640ba8317177601345528b85036a2d742b9833b051242c41738b6d05f250943dd82cf0eea52b4528443185b205d433f831717762eac2968bcb0db61c8c96a8bab08622ec427b81750dfa0c5c5dd804d154a2e140da8b5d0ae62d24b94891f161e2f049b5899c88630c5c5dd804d175614b45e586db05b205d433f8289123e2f042e681a685130a2412c925a85b301345ae8b85062e2eec55281b516f2464c3da87d506da0d245b64175862e2eec5ae804d154a15cc5508317177601345528b5d0ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x2408a80c906ae223c08280e526ce054409292fb0bc5049608a815500120394082888f26ce1a44b1684fd0dbe438405080510875048612b943b25da0ccc17983630249045636f84fd00123ddc879811527863fac94941158012095c07780e509fa146457e907129d61b341cb96ea80130024052c72301ca50ac0778f7f2bb100ae03493888013002419b802b00960292015c009066e1c9c44680ef1612223c082946c801313f436f8009020a00ac83480c90212116c879815680570024082888f01de13f4015830f022a4e5c53d812109b211b423e915d00f6052e7dd812d1eb1048634b80a7094a251c1e0846e822b223c07784fd022a436c5be8520822b00240158105111e03bc27e812109b211b41879007022a11f2090c10509fa1a5c05388f50949045683e8d5d036e38ca015c009020a223c07786df155e229c27984d918b2195c007c30d210500264fb8009001e00ac2eb974501ca13f4ba981210a46168408a891c8243039409181210066045448e80d107f6148208ac361049e02aa025c0e50e4e505c1ad85972a7e51ac48e402b81de0074016803105e226fc20d94a2801f002444780e509fa1b7c052802b0096003c00e90f30b0647b4167845c801f0294bac804b001e02342eb8dae809713f436f809126be146459391f0801f00ac007928080571a5c025400f81fe041c27e86df21e6057410986df09fa03fc87982f50da2041c01585f5001d029607286df0e4e50ac882804b81de13f436f86952c02241c28c402b8dbe00cc17a9159186d002644780ef01ca00ac393942b09e613f40158115014a007400d82f50dbe1b4400f8019003a039402980510096011450885dd0c36002208ad21b0055029618680a48157320441f8332814b039401587272856223c07784fd1c223a2c80d846d014a136427980ab1fca41f408a81b91f3d0296bba81d680570c3c44781dd036200ac05280ed0215029644780ef022a1a5c1ea80a512aa12a2015c88f0362077418793c30056223c07781150d2e4b1a015c88f01ca1b7c015814b0d9a577a015c02b004d052e36f84fd0da24f0c44781b103ba0c3c077814b02b63e545198697111e03bc8ac83d301d6556c29490f10b3e13c488d415b83620774187846d035a40146c7807f26ea2bca0a5c0ef2a12008436f888f061e07740d884fd02963284212900a82971b7ca84888f061e07740d884fd200e052c8638f2300423284215900a822b13cc26c900681df04549f7815b01de1a444d840ef82b613f439380ef05ba0eec583892b123903be0ad80e509fa0eec2cf80ef05360d4c874429b89fa040436f9277079a056c39383bd12f605ec9c1829b21e60e2a077d2770dbe04541e683cf021603bc83343f5a3560a920adc88f022a48fc07286df02b60fd40ec833726ce18fc08089f314a60d5c3888a71024a3eca1fac15b07ea49dc1e683a91c7e10bc91f8d731c7e2384af78dba885f045437c86fb085e327c63180c90b2e298a217d23f24ee0f346b98115079e0ef41d480e51a2a1bdc37d85c112f21ee43da802710761f5422981fd1b0a3534720908f0e65056e1fa811524ee0f3494c83cf077a48fc2178cab1ae635f46f08a891a1238a40db82e90ae25dcc6a39491226e0d1c37c815b1c2d10be713853b150d0fd693b811509fa01a4b928387885e5aaa013c029004e10fa0d6c30f03ba0cdc0d681b12009045608a927686af00c411742bd824250ec019909f1566051a117c6910bb608ba08ac0ff0dbe039408a89f30d220ef40838105247e0af451191f104aa294c18e871302b65d6215ec691011e02440498ab317aa051c3888fb283df1a4410981ef045f095418e411581ca48fc08284fd020e0fd415e8589022a01a44fb862d0dbe08bc09e96030eba4d7cb44870507120b7459f422fa47e041427e810707ea0af42c4811500d227dc31686df26be03942c4806913ee5a2438296f5070e0b7488681c7030b4e740684115857a0ef408380e508a2547427e81850eba041408a923f111e11441fa83cd0752041c07286df26be5a2438283570b1212020c2c105022a48fc447850108a200b452e802907ea16241e684fd020e039436f935f03ea5a2433f87052c061bc494c87010eee1ef424583f90baa106c31782e71b0a18cc17c822f030a327c7a38c62891716241d48481abde1202228c3f5077a2ca48f843f5879a13f408386df24510e2e17a927c857b0f3427e81070dbe48a4082923f09fa16241c583f5085e39dc4fb92a91c320af4161829a8717041491f9745077a0f3427e81070a4a0484a1d838b06b612240148450891300cc8479622871713f429087150b3e1494a308107020a48fc07286df2706051cb449603221a0e2c997975a871744541c5448194ba4eec71f8dd11b7638ea23ed293035a41f20dcc167037111461098b2882bb039427e869702ba5ac448c945e8617024c185431d8cee0c7433d443f80664d9c085442792ae30c2202cb87154e06d45de41b18362280a097cac1025d100694994f087371c0489b87bd05d60bec5bd81ff17e5090e1218ca4870336147199433166d0df633680c686e72c245374351a6fe0342194d0a52ada0184a8a42ff86a2451c00486a912390b6e07c8a6e859701a418642bb880a4a0a149c1e915c50906ae182bb053905c608791ff10ee2c32097cf19025e) (ReplayFast.packedGroup 6 0xbea076c68f08b2123c33a40e384b25202054c083010e0d9c19b4087810625d40ae8083015225d409c80871382172445d817d039226ca054c08301520134bc889e50b96038c0438fc30dd60ffc32290e70d1a139c1e483bf063a570c48b40e3809a02a404189d30a6e5e4427389e50756476c48b4087810625d407c80a9009a038c4a486e30dd65e444f289dd0106021c04483ff0c8a2e6c87384e703fa0f24a0a80ed0171057607c89dc8153218c045c7b5124225e44a44085821e1b7caef408383ae25d4041808b11e1020e04181d702e9020e04181ff1241020e16a8085011209fc3d1912705f602a416a8085011209fc3d387752572020c0438ca511be05740b740fb83fe0132052c2e9010a022416a81ff2ddd022e4fa80a5045e03ec04181d7010e022c042816d1226240444e8ca5121e13dc0da82fc82db05b407d89b3010e0214b32817d0ee6501449b417d810e022c042821282db08bc07d808303ae021c04588a5116622bc958881f0eee541a0aec9130ada227207dc0fb13ea020c0eb88df113a240465292b9036a1dd43ec92c91f0d03ee07d89f50106075c043808502ba2524391817d02fe254c19d816d12d65d94b32417f82ba05f44a49765257105f64fa872311be25240ae80fb010e021469f833b12f21eec3ba96651bf650ac141816e82bb020c0ae88a082db581ca1581b902d9057617489f50e46020c7c385972d0e1bbc1a3976f0d364f143198899022e0f9c30f89e50dca086c180873d0c3103ee04183132eb103b64b0825913b902a645d808393ea075c1178083138203b422b872304d2021c04586f902ba159c0b693e702fa1b6405488dd125a03ec499417d8df2021c04588d91212243c345821e815303b4391826908ae05742b3816d27ce1be40be88e513261a2c05488c882fb1b64391845702ba159c37c808701164ac440c881d224e21c447892b30d16231a0aec087011623a449e8ca5132e15ac0b693e71bf64ac440c91272566232a07dc68b2889020e076815904d2031c6f5833d0db6020c391870f0cd205b40e1815d255d03b61348083010e022439180fb2a8e03b40be94652a1605fc7ed91751f7a3de404380892b563f642d489d282ff19c410b417d82fa214407d87230db6020c7c3961127fe05fca1b417d81f6551c36d817d0b2e50d40bfd69721e105f607d826901da1c5c0be8f792a8e1c8c36d8597232249dc0e1816d206205fc902417daa8e1c8c10b867110a206ac7d840ed81f605f42ac80ed2de105f6a3293a503460d9207dc26901f605dc1308087011602247eb82c30502022c04380891fae09a4130911f03d63f340fc87a11fa21c8c10b80fb0db61c5c8598fed02fa0b7c7e08fdd0456169c465426184d203ec39186db010e022c044885104fa3f5c7f487a1042e098485988d31fa207ac0be82df1f9a3f047ee822b06d2230a13ec26902ee03ee39186db011602140448f8f16ce085c13e946510a203ec85988d31bed09f6042808b01123e3c5b3911f005a1002134c3430db600240e1872302da1c3a12ad2ed04ae0bcc1998363042108be0418314843f53649584213a5622054b3241d780d227d20dcc5730ae222aa0abc0c90012055c0dc8c2a819306e46fd80c90bbe14c401041b98a6e03242ef8020836f02c458481d90c22095c348833d259659243998b25059e0284179873b04220d1c91840c981622c240ec80f90bbe1b9c0d681b901de070c0648f6b194a37ec0db83b119ae375469994a90df21bec1098dca836f3e9471540c981f22c240db81b901de070c0ec83430dce177c0d686d303ae1a1c06c80c90df623349be81fd23324b6c7948d7e819314b434381c303b2177c3738d7126fa1be46f880c91a5d075e37383dd0162337437385df01f22c240d680b1036e06e488586e30dd603bc0eb81c310c6236c0ec8d3326fa1be45cb821381922dca0ebc0f90162371c6ad926517a60ba437186fd016207641a186d32ce61bac0fe85e110c621a43cf878d0fb6525c69384f70192373a0dcc0b102ae303c37385df01f22c240d681d702ae30d434381d9290e06e429683a90df21bec93b8bef0192304a0ebc0b102ae301c6138b2b1f4a0ea41d8827c836f1b9c2ef80f9161206b405881570da619fc3488c7d036e301c6138c1f29e6198a0dbc0f916121a4463e867f0dce177c0d680b1036e075c37c86b90d76308420e83a9076249dc60941d781621b9c2ef80f9161206b433f869118fa06dc61a81b98ae2289a0dbcc0517c2302c37c8567295106b64b6869100ed0576084908e82b71a3c25084a901460c2a0abc5df01f2049613581218dce01da08ac21f194902f689b83dc813b0e54a7540098242039404e8105111e0024348839926ce1b7c08a826909fa042408080bd087e1f4c12a92808243039404e8105111e0024348839926ce1b7c08a826909fa04249e18101087e1f4c191822e813b03bc090809d0dbe13f4072800924ee0454090975902ae5d4c13480ef08fe04920abd0f30bb60eda092c26905ea0af420c86d082435d4c36f8009022a09a435091e30ba6294c9d38032822b002434881150e4e0e644b841158012095c84b8691111e03bc07284fd0dbe045428197110cf2133487980511902307445485d7212a1c540908528822b002412b869101ca0454b16812525da0ccc3668f10824b)) (q (ReplayFast.packedGroup 6 0x100c03786f904e60cfc077937d0cfe4d048b88b17053909ce1ff8cf9233503560a7871f0036326c967858d273a319445180d4829f057c00d82730b1a0fe429381470b1a27e40a785b684e709bc13980f914820d7c1ff801b080601bc37c827f050733e46e0923f09fa07e42c4427f8e4e334c07c937f07fe09bc201806f0df203bca2886e323365acc06842738e4e5844393871b04e60cfc3568f7512320a54592427399f2057c393871b0d560ffc04b836f04de006c201806f0df21b9c9f6923f03865c6c582415f84de1c9c19c835b009609cc9bf94170e361a840af88b484e7012c19c826f0036100c03786f90dce1c9c50a81d301f2340c52082730b12140c13ed5ef0b2a466a139c04b041d068e393946b160d006e00d818f81f209bc3938b2d1c2a036450a8d45111e0c64700401b81f2006c39395cf00421b9ca368d8b0a6e13f48448519069a227cb7c8133031d006e0d1827326fe09bc13e86a104fe0ce41ad94172256164c00d427f834609cc04b970527d909f687e8272834709cc87e833f04de1c9c07c827d0346292213ec0f904de1a846fc83ff04fa250cb59971a84fb0c54139d5cf04de03e4520827f06b609f413986910d6509ce39380f9067e09bc68d80210dce0ffc1398a1b1b1509f613780f904fe0d6c68d8a412b9e008413e85b5074909fe393802101f209bc520871b0d4237e41ff871d26fe09ccb59891c84fb0ffc67c82738a6e4752137c5970e4e1c74a2682b51112444a134cc4f04362d7a130c4051c7e0a6410d8cc5036a2b8212cc6950b9a5a3c12b9235264226e2124d2b3262e44ea120c6f924a108be2c68b5b21f906de10280ba8007062415680030efe06da111c3c50331087eaa891f10ba217fc00b8600842f01441a74213833e469a105c20b281a01220ffc20f0b1107e636f90f3225d075e15c86b10d7645fa0e9c7270672505c45a835b1596031ca35815f8b42006e0af94cb0035069e36e81a6839f1a543649104801b003457841c9801a1cd20dcc00d236d06de00691d0831f41e420a8f5c80d70ec4101868700d61afc3608453288e103a0bfc56d230244b40a48b61257d055e9e98240821b31d41d688b881771a24b37406d805601b470a8bb119ee04346b6830515b602ec70d410d993a33dc0368e150e461b6c73b93db0c66386c5d886e504362d34611869525aa34e41a4843480db01b40ab8e0e80db01b46f8852b00dd01b64e18c9d0bbe01bc20180691cee18cc0368cf71762194c1248bad1b9e38742eb868f0d42125c12f95db050101b60348d6d111e383c64e8e770c6601bc53b8bb1040601b40048c2280df0434710806f09cd057617d86ff0f7220ec043406f80de327444b8e1b2b5218cc67a8e15176217040bf406f80de33d470a406f9c1e01bc034818e80df057470e868129ae32740e18e770c6601bc5d8418f9cee18cc0db415d82ba063a031c6fd00c506de64e8bb1040635b42ef923f0012373c172820f16823a7c144418f993a386c2e087230dde18cc5d8817f840633dc174951b043641b43d986fd023505763258f8c821b0434273815d06b6499c0ae833901f238540c7804903fa33dc64e8e0f02fe073cb39418f8e4e2a7c5858e0f02ff14b46f8415d993a057407c8cf71c2a0f24873855082bb34e40ab81391b9e383c2b88c9d03fa463c46687bd0cfe1a0c4348e1d176225b4bc88e1a82af270c18a410d82ae043464e8d391ada139c0bf901f031e06dc70a815d193906de02481fd231e23343de8a8510d2073c375418f9b9e34e4345818f19ed05fe6e78d39193a06dcb79868b0092308c0fe817f231e1ef443486eb039e0bb498841b79b9e383c2b888cd03fa012470a815d9a6605d2086c1b702ae327469c84e717ee0f2470d90e70dc21bac43187b5231e07f4086833682af05740ab81b913860a3c19b41b9836e055a0aec15702ba06de0588e1482bb055c36e8693193a139c4e18bf70792386c87386e10dd6218c3da815d067a47ec06385cd021a088c07682df03fa0b3417b80d105ce22020aecbf71c361b841e490e70dd6218c64e86d316420574a8c94d72d0a20c47078aab0e4a128a0aecbf71c361b841e490e70dd6218c3da815d0219055e0ab84e7024201240fe8c9d184633dc6e782e92ce61a2c0e790e71be22a141d487f482af06e40db81571c2906de0dc833b203e0cdc06286911c3624a464e8e151ada5bcc31a8a850fe606da0dcc049041207f419b82a721ce3274b398cf682ff1b8c0bf8649074a0cda0d1d42b13a102261ad808916c505fe3708cf2817728ec05d417d92ba119a0b6c2ef110905860b0827304ee3b120b0ce9b04de3a7205bc275280e09cc810409d873a024c216848d2a4202dc029809d287a005c9e540e9a4064cca05bc48d2af102ce20684e68157101c27340a9ac36221c32a40a5a6fa3ee4b3981d281172ab4024401b82c2057c00d80aa81130d6c1a0872704ae1c747898333034a4ffa043c6392919020eb1787c7149500566448acf01322f72006c00d1182020c00a800d8152021c041808b10c65e444f2800d212e03a447880a5129100364b089210112021c4a4909b0f96449c041873f0116218c37186eb0f82543c11980b3001a02dc0b6948b294a1eaa0b6c0890106021c4a4909b0f960dac04588630dc61bac39f87c12a1e08cc467415d83fa) (q (ReplayFast.packedGroup 6 0x57bc06c8ee906ee1c0cb0880d901aa03e4774837701161c0c0c740f98dba1b6c53240d98dba1b6caf78f3a81ab1b7c010408b8dba1b14364870b0db61b7c3848091012603040618903246e405c33d8e431d963c0435788ad1e1219744f089f1135e32bc4af89bd13b21b84175808a818b1e4cb8a40a580120082051c6550285022e27b81c6808f1a4414840218346022c0238e010116029402380d9004214b467d8bb52926388a023c04703b1022e05280210116047c0fe81628117022c12f95930d4e48d4a8880a5004240ec2e6811f01f20312045c5cd0d1a5a3436e80a3246a022c0cf82c481171b9c01086550c6602942e6808b018b07f406280d881470294346968d0b9a028c06a86dd033e081c2ff40d58b9a022c0fe86e70c660f74062d6731705028e01082570d1a1734373811f0caa084a010c1a30042172c023868d034d008605280a3032a0082051c1a30dce006c0d6404985e23da2023c0a5018a011c19e81a300361b9c03b82e50dba5a340908c41059a012406a815502a2028c220825f0656469c3e740a38d1a184c1eb80a3280611641dc84f081ab068c145801b0dce01dc090833d01aa014443c40d580361b9c03b81a318825a342e686dd243e07ec045898b229901260d1801b018a011c37380772d1a0cf40249155255a03540ac911700a200ca06ac01b014a031402386e700ee01240fe81a30242310431981c30766035432a41218d1a5a342e686dd067a49549e5819f1a26300495691a717aa0cd4a5886a7088244ca023c33d034619640b2801b0dce09ac3488025102e095c84b80c914a20a8c9ae865118920c2479d88bd0cce4f5482d8fa100020abc0f287551eba011c0f784410911032619e808d014209540aa81510421031606480c50dce068c2e6868d024205f422f844d20f606ba0bec0c5034617343468121009241ec23186dd10b240ec879412183461734030820b009208242cb8218818b02940d180c502420324030804906ae459c0fe83b302c71b9c9888ce70dd6218c3da82430a5a34bc8c783dc819302940648f1c82431b9c00d8077014a068c2e681210c6605f4375816303fa022c361417d8346029400d86e70dc6339c6638f49122d058e37388630f6a090c296819a824302940ca81a30b9a1b74062925527962c9c9a493931ad6139a062c1a3019e1aa406281210dba1734ac98ead04b605f4a0193a70615048600d81a30d52031409080cf0d22294c12889ab2062251ca1483e4818b068c35480cf014a4b9427880c500c2294c12892a707c90316201806f0346058c06285cd2b26022c0f58858818b02940648e27014a1be40e186e70b2a14b46b8937c814b0294062834303970c5408ed057127d031606288df00de14c46f840c5814a26447e181a319d21be42b480c5023a384c8cd835519b5047636e868d18d502960d18547014a16240d1811d00520064b468214823b068c392811d018b006c15840a5814a006c37381a3018a072caf786e707ba59cc0fe83550b11072e05281d91a0d029605281cb01b10296052801b0346031408f81fd2ce60362052c1a30d22173400d8725018a047cb4686dd11be18cc07c8259014a05f414689f28397006c0d180c5023e07f417d87bd10d23434373979102d5038e14780e2838f15a445841a380360cda0cdc3dd2ce633aa0b9c0670395040614b86fd062d019e1ad969f2c720ce40338727258606144bd83510345019e03387270d421c6c1bc837506b6478c7fc85d326fe097413240b7959e4dcc57740ad84ea02dc6288f9280cf04040348067015a57bc00d87271dd2078c0a7c20f02e502b603481010ca1019e1bc924b06fe0de416581c707064ffa00dc01b155e019a052c6a708c2413c0564067803602940eb809703fe5414361801b014a075c04b81ff04de053c52e85c907fe2fdc91f819b07fe4df4033852d289d07fe3938a9d27da163493383750b75075e0a7801b014a172436e8980832b100c361414f80360406b4682fe814b04044a8826f032a040400d804920ca45549c98a5d03fa053c052937f11ad065600d804902bf1b7427e8216829f54340e183ff0dce075c9a240a5809207f40e183ff01490406393801b0092285408080c70dce0d6c0c28e1104de0c3408181948203006c393835b0e36505c36e833904de0f2c45a868d1ef903e63198d6b0c750356201806f0df2029200dc7270a1a053c1b780f901aa006c08081cd04e648fca36410184de006c1a080d5029e057c0638fbf020207fc082827384de03540a7815f01f2070c6fc83ff19f237020ffc01b1b26379a080c01b01aa057c08080fd06e5057e00d83410e4e057c9028f9705fd057e1b7814f81aa006c0af814f00361c9c1a99029031f44540c2c71d09a61c6a0a7c01b01aa053c0afc1cd00120b6a0a7c35b01f2006c39383532226053c1ff8cd31a061bac43180d909ca35120a7c42927fe1b1438c84cb0159035600d8565003616441b7401b829e07fc137801b01aa063c347896d029e03e4520840300de1be491f80f91a061b9c13e414f81aa057c00d869112da24ac17f40d581aa03e41378a41029e0ffc00d840300de1be414180ef0e4e09cc59f835f068e03e468183ff04de100c03786f926fa1bac9a09171115a218417487bf0602045c0c24273819e09bc1ae924b15b2337c07c8d0307fe) (ReplayFast.packedGroup 6 0x16c4ea80130e82017474e96e11d310176201805902aa3ad41168074802701643f2878900e6004c02e407380b23a7474c8e9b046245ba02dc40300e61d043f287890286100c02c805b00bb3b5475a8ed3071e08b402e405b8806004e11b805b00264f2475d405f800e00f40068071011602d409784390082017c0f8916880e70164b6e8e9102aa3a3a02fc2c70872100c02c870b0e120a74039874100be100cb6e80590dba1b6c38481551d2206746db898d01f201da0aac2372b2101ce02c870b0e120a7421c84030fca050c0398ec727923b220a1c4031d524f2475340738fca100c02c80731daa4f24769407388061b7436d823701ba0aa413680730e921ce416b836700ed04be20180591db63ac42238efd046e037401c80730e821f943b087892b96016c7808ec32a4204bc0c340b5811601c401e8403001a001c02c8433085a3b6c7588041046e037403987410e861d843c4874f00b63b0c0978ecb016a196431481431e121974780412f858e024493689d523c23a24097829f1d19050e02c84331db6370c8068471251a39ea045c03d028610cc304800d0116444c79d414380e200f4201800700b2050c76d8eb1088e3bf411b80dd00721e1c78080530335050e304884681af1b1c04dc4c50a4101c600686db0dba398c328803d0d8e1d748fe8e52807b001c36e86db0cae398c75881550371004e02c8ed500b63af2006c0130c12001c0ca803d080600347268eb11d5210e40208ea702fa017e02c8e9d01ba1b6c0388127061a3a82006c01300b21c0c0068e511cc6026c115805f1c9d026e006803d1cc610e472c8013032a396c02c8e510806182404d8e4f0f1e016a04dc70300bf188438d400d807a100c0ca80130c12016436e870b0e061b6c01c800d1daa3bf4776823701ba0ab403987410e921e2439c805b1d7a188477f81bd02c63b2477d80910582367c1c481431d25003601c8013032a00f4201860900b21b1400684391db63bc431794c7046e0374156809b059201cc02f87411e0e1f947c895cb1e01003601c8013032a00f4201860900b2111c0068ed3046e037403987410fca1e2402d8ebb0c425afc77b405f832e063a006c0390806182402c838f01ae3b440c4822d1d9a3ad43108edd097a0fac3f7874b2dba3a4400680d3027a017a006c2b700b200340c98e8301d6213a0c4c0390806182402c80750e821f943c483eb00ba12f475a86211db901d6201805900e65b7403a80d31d22049c02f40d7871e00e42018609046e037403987410fca0fb202ec1e1248100f60ca800709ce069c273800700b21b7436f81b91ca2395c72d82ad00ba101c72c83db091a126c2388e5d1c8a12d401e80d704ee21cc0c481971c96437473041b989ce016436e870b0db61b7c3848421082a3bcc76a83db093608dc23882a51ce609dc42e8127063d069e72684151d51065600981950dba1b6cb3641959cc60fe40aac4e702aa014c0ca4187830e3b2a0c7c415097606e20c3c659016905debaa80d280271c0c009871c82c7065c25f81b881d308dc2df928c81a7016406e80d31cdd004e36287030e12004c0488093018219ec59f4013898a001c02c80e90082211c7318edb1d62037411b801321ba367c2d884ef080611c403987430e9e4a3473d80590e161c0c0bd805f21ae04f41c2401380b2211c76d8e63000e3ac411b8ef101d23bd436e870b0e061b6c74b838900261d2439c8143a3d609ac03b4041828639640208e4c81d31b7436d90cd01d210e432740e9800e01647318edb1d623bc477e80dd046e00e404d90dd1b3e16c420192e500e611c424d87431cf61d3c946409b9cc600e402c8edb046e0ab436e86df1d2e062404d84b51e02039e1cb848d2709026e73180591db6037420a81b8800f063c003403b80b208d41198e50800f001c36e86db2bde001c0d383f90c66111a008c6092bdd001e0d3840302c6016436e86df000e10ccb2b8e631db600ecb048ec32dc21d043a187490e9e1ce400880e904d60872008c0591db61b74b048ec3055608c406e801106ce49cc16b40118ec2016476d81351d121b74b048ec3027a3a5c11880dd024e004477881870dbe461414f80e71d1a4efc0bb931b02ca39ec04d8eca800f069c0e38007088d06be0f495c3022f495c1074007834e1b7436d86c70ca2001c08b875c800f1b6c36e81630ca21824107826b27aa246402c86c50e061b7c23b9609254e4efc0d78127027a18c474081eb13523a0c73f84c7000e13bc2dc83691b363a120e3c1a70806058c36e86db1cb63964731838f0ca218240d68e47035f1b7436f813508ed06b636e93d5041e016438586df0e120fb43f58477254e4efc3b3812707ea0a7c0bb8e48834f59ac273819f02aa398a0cfc6dd0db631620cdc6dd0dbe0e5c24683e282c7058c0c78ee0832b1b7436f842d2395063e02a80590dba1c2c36f8709041e199c94f83e309360fd20b1c0590dba1b6c7668e530076058c77486570ca210cc20186091dc6048400096e102fb1d043f293c882c70164766823d0099055621584211de9050e01d80391d4d048602891d6823f18bcaf740f9877204e206cc0f91d41035636388550eb9016606c8f9700b2035416e8703172903e636e86db0d8e3ac432b81350eb9016606c8f9700b1036692380d50e0655ec17140d58dba1b6c32886dd0db6)))) (q (q (ReplayFast.packedGroup 6 0xc8fd408b8006453203ac003296101ce00195dc80e3000c85f406f80065672036c003274d017e001900880bb000c0fa405b8006416202cc00322090156001870e809f2a6c6e281688083000c368403b8032444201cc021009e010400481a9003600ec19b968d008249dc1e285f700aa13f401c4055803a006400f91f0809f0414004803b0346013c02084e700aa51c434685cd078a0f6402c802d03d607b46d2831c80b30f641064055801200ec0d1804f008249dc1e283d9041a00ec020868d0b9a07ac46f831c809f541401d40418076068c2e681df004100f6959804c8077008401d81d9020a02c4667932b07bd00ee01d8021001230c201dc01b024900e600186d121e6099a008c06d002238840ba8cf700de19142a88c9c806f0c244034035875e139a009c0032e79004600d8e20801b176c016825f05e201246fe947e800b58ec2e9967a8007000c38586df02e2000c09f800d000a5d3c001400d801a000c77486dd0db60354af7400d800610dc00186c710aa1492002c6dd0db6195c36d86dd18b9000e36d816b0026003430480050006016436e870b0db61c24008820f054200dc01a8e5f1c9e394c01d8e630cae00e401e804107f2396a020c3a92d9100f620186dd0cce1b7c72c965522be5adc72d8e5d08e20e4cae581ad22e6391c3ff81370fda392a01cc6db061900d638480590e161b741079257003a0a8433393d50db61b7c11e82311d7e3b0c32b80350c1200e475d81290e821f9490883f91d7900e636e86df007100de009870900b21c2c36e80050022083c92b801d0542199c9ea800d00061b6c36f8ed91ca23ad4766967700763b6c32b80371da600e6b5b80a7022500de30480590db60fe476a84af28d2276a01ac12708ed004e00981eb00a24a7a009c6db000a05ac008c011002639341188e98802708dc4c4401180b2394474e822d1d69003600280590dba1b6c32895ef1cc63b6c761823102d5001602c86dd0e161b6c38480050ca257bc1148e631db600340088eb1053a08dc5a4401180b21b74385870903d2045a006c6dd04d6083c02c8edb1d6209b476540058dba1b6c008800d041e0014726800787ba01344ab890a800b001c008800d000a1b7410786db009a08dc75080d90619004600280070c46398c026823702423ac2006c0070006016436e870b0db61c240068e630cae004c221400d800a0034026823702423aa2006c005000e182400180590e161c2401a86211e0a59fc2738445001a0a94758915f007205540088f00806b000c36e86c50db618ac32b844300b21c2c3848013801a5372008d1c723750016003800300b21c2c3848edb1db2188c76a801129ba01640018609000e394476d86231daa188476e8ed9002639bc0088e9d0dba1b1436d870900ee263409c8471006a00dc769915f1dae19d48dd8ab90fce3b143cd8004806f037c90891730ffe137201ac00300b23b647288ed50822139c36e844322be3b5c1c9972f0311004e02c8edb1db2037c0088e9d0072104436e870b0db61c2404a82a500ee263409c84710026570c0b04013813e1cc43a8401180b21b7436d800d23ae0a4c1078ed3006a39bc13582ba800f016436e870b0e1206bc02c80071ca21b6c74e823b02d5003602a91d6800f003411e8006801b016436e870b0e12013411c81af1c99000e0208003001a18cc22383f90079001e36d816a80070104216805900b6013c02f800300e2036c0bb8e908007001c01b800d0c660104216965b0dba1b7c02f899b009e016c009805d0806240c001803902aa00443a3877f02ca1b7c9ee817b024e3a4c8d295951dda2d5477d400381ba059402b842d00ba100c48186df1d5212d49ee817b024e3a3caf580030e8e3a943bf8b552b2a3aba01bc05f009e016c003800d008210b4069807100e63aa47338037002101ce36e86df1336100c01c81550e861d3c0088e7323ca0594a0940118dba1b6c00892a480e3001c00680590dba1b6c76a8e9d047600e4008894480bf013c02d8007001a0104216801300ba100c02c847109c6126c069805f1daa3a7411d8f2c80bf034c11e805f1d52399c01b878680bf00e40aa87410e861f743a7928d1ce64a9425a83930c12182c1f795851cf9013e02d80410806001c02c804f08e2123424d8eab1dae03a473a404f80b6001c0068041085a004c02e8403120618cc02c86dd0dbe017cb2d915f009e059477c8eab1dae0f8c01c8155071a1d043a387e50efe105c78184c709de03442d18db3030647cc74a405f8dba1b7c4cd805b000e003402084032826034c02c816500be3aac76b8e75047249fc8d091e480bf1b7436f83972709016e0068041085a004c02e86dd0dbe016c0738e5c80bb18cc36282c90c56590202dc05b001a016472880071c9a08e4020842d01ae240c319870300ba596c7a584ef01a2059413585a31b66392c2dc87af0356395a02ec05b008210b472d80071c9a01647288403001a1b7436d8e4500ba05948f2875122e60044ae5405d8dba1b7c4cd941280b701042168e5b072612d406b80071c9a0164728801308060034238849b1c8a4a343a8874d22e61f7498e95cb07de3994304865905921aba020c19f001900f6b20800c8027003431986dd0d8a1b6c08f400d8d8e0034261809a801b01c401e8403001a001c02c808b016a04bc21c804100be) (ReplayFast.packedGroup 6 0x63627981ce826f018434a978d0d5a3d14b498395026e488a061c0c1067a1a54061818d0549030e34a823300ce0304061802500c2090c19e808d0136028427780d102a20d8c8468199077e073e0f0825d20f9063619e8695018208cc03380c324b20094030809b07ba05540b082cf269a073c1a3818c839f065c37b90c30345063621d871c81870cf404d95a306c20a7415f872081830cf4119869501360f74012815500c205840fe81970dee30bc0a1408d8d2a0304337941705c5019e19e869501360f7436c802502aa01842bd808d00ce55040c281ae80cf019c061857b07ba1b64012815504d20616996816881870cf434a809b004a58b41ec83c50e2a0df484a408d839e0872033c025067a0234393835b02e6019cb4e81850e36445456c818d2f19023604680c3019e2472046c02502aa09a4227806104c20cf434a809b032e1bdc0b08235012a0234050826d03c2121c3fb8009042109b619e809b123a568c1b083a707e2320211ac269004a0184130833d0d2a026c184823484d301840cd423589de25fa119c33d02b23dfc1348233046a1c54b4e8333049e0342134c159047a029400880930d960e8c34a8489167a014c302423d82b208f20d2d37302ed06361ac81a5031a0a1c1994265819a030c26440a9967a02a2126c24d134257bc0f4801b03aa0992126c01b03ae01340f4824d07b909962e0826484cf3dcc33b4265828240641ee42158b82085421842618996090a12ed0810a963f9212dc985061d09461e68b10813b431c12d86f503ea092c1288f5509fa097478b851f01d602740978f5729ee2b7212dc6f503ea096c8638f5d1a0a09762d885b32e4d096e841956b02323d7212cc4c11189065e2b3856b032d00b611c8d3d047604bc01693e284ab109427342518826139a125c42b09cd090e2a2846a8023157c008423d8ac2004211dc563002108e622f801082a7054c008423788ca004211ac59d002108ce2cd8010845f161c008415982b20042116c50b002108ae282801081c75a3407141d3942a074a113c6e5226908960058456843b5aa41bd4219ad3a178a10bd68d051d071eb88801080871a8402140378c9213cc0f081c7006d005636c80151cf1085637f90188427084c0ca85790335084e10980110ada0652109c215149a084a10ac1690aee0652109c17b0ae60652108d40907d108360ce8ca5030e06240ba818f0ae222da0b8c597002102b60568a7502e1082e1078007062240b2104c6970135081e19d82b28037006c71d404f8036013a100c01b04c107ee00d8268816f006c05b414f8036053a00ac01b002907d600d8a9083e3006c1c041ef80360e6a08ac01b022907b600d88e08363006c0d841eb803611720f4c01b1c7d079600d89e883c7006c7fe41e1803613620efc01b19c1076600d8b1e83af006c6b941d580362a0a0e3c01b1629070600d8af6837f006c9fa41bd803654520dcc01b21dd06be00d89a2835b006c49241ab803622fa0d3c01b13ed068e00d8d84833f006c6e4419d803632220cdc01b1bd1065e00d8dda832b006c59b418f803631c20c4c01b18c5061e00d8c4e8307006c616417d803623da0bdc01b1c6505de00d8d4c82eb006c5ee417180362d2a0b5c01b159d05a600d8e0882c7006cab6416180360ca20aac01b1c81050e00d8d148283006c61d41398d260f0c0cc413781224252052d525002100e627f8010804313f431f81f900ba07ea00dc0a50072008400d86e72d5a01da03ad5c3044a089c011404180822b94b75949d06765bac12b8074814748fc051400d8d2e0cec12b800d24ad04be2ae801082534ed40084125833a3b0450941218dfe09eca1987730eea449c3ec82fb04f20dc208fc8310e0223343ea87cd1115045e34c809a81d31b644374087a786004203ec0c92c9100ee02880e880330754008400b8056002c880858d026a149a005c00b1cee34dc0df400ba20201a4183803b003239dc2198729229e440446f858d2736499c99b8355259e002c4f5813713aa3d9200cc7290076453c08f8e770c9a049c00c812111be168c09284e90022013451d806905ca15f403e8069010e04ec6568ca9040231ba043d72f00d2336c1728e770c661b9c08b8d0719ba3434661856b0b82021c16a828520da20d4811847b0d8244b45ac854c822f5cbc0348cdb1cee18cc95987b90f2a045c5a190991c69045e95987b3225a1ee43d2883b05d239dc31980690dce246c9eb906d16b2378c6bf86bd0ad61a14125899524c6153203eccdb17b630d45f58317186100ee933803b0e5243f438b85b8807708bc2738019024239dc880811f14fa4d442d893c12a165c1c8d68117009900668808019028200ec18a40199cee4e6c03e80190629048608f885b0629047e87e858d023e1ca42dc411f8242131c08f872914fa16c49d288e312324f6c0e04121823e04a448c81210b1a542c26885b722ea4f02094ccf5045d04860908125023e39dc2fd891906290496845844309cd048608f91011cee43943d8939a823f047c239806905c5047e32d8314822f11d42be8a57163a101c224411391be0042001c003069d03e6001858281d3000c22040e7800610a206fc00313e5036e00183a081b3000c7fd40d7800643ea06ac0032409034e001936e816b000c37440b18006229a053c0031431027e0018a988137)) (q (ReplayFast.packedGroup 6 0x3bc91f81d903d25ab400d86512bde1704001801b0daa001c10780530bd63acc082883b04261e0a001c00327d2009c00b806909fa5804183807f0de601cc329862300120b940d9403b807641dc08c8f54807702cc07b8f588007041c27e8105004e005c034800b22021c8c0048e77000604d409e813f05ca194c29286230c3e035c38d803f009a3c840c08055002e49dcaec80d519b2127c2498def0076010479a90130462409a020c1190b56102c614403b80763c2a01fc321068900ee08c8a24804f009c27e803b0de21bbc09a82470a4900ee93b80ef002e083c03482e509fa00ecb9b86f300de10f40d9403b81de005c013820f00d20b9427e86ed026a04fc3ae806f08a9009e03493e9070e49da00bc017007603c200bc03b00d24f6c32385cb07fa1c1438387291f9617fc3008027002d00ee034803b27b6191c2e587050e0e087c30088bd10b500ee93b83c509fa0414b008d592ab2497c880403183da0692014c1e109e63e7a002c0050d1a007a012c1550dee008e6e28142804317340208c0305a100760ca819102d1001602780110076031c19e8045039a00140ac80210092575cb7b8a44800b004401d80c700be174c02281cd020a0cf401195c300a200945cc80050e0a2ecc00e8029006201741f18ad320e619f4462855504b20fdc97a8079007d0016ae185d3000a19ec35286a32076016a028c03b00a1008e008803b018e017c02281050386008c02885d30036009447d86330df206dc1ee402583c23164012405f8076004403a81e9008a04140e18007041e006c01195ef0ca23acc80a843103f5014e186814e808b00ec02280519be6007a022c30d002201141fe805127de0f7a028c03b12dd0116af78651029d010e0e28151139d00ee008833d007600dc08b80770086093201dc0d3009d00de008868f064900be08081e8804b195c2798007041e40ca011c0110281007e00f8088804308b411b823a803f004419e809b018e007c0d381d503b2017c01087130e2a564c0128eac80430cf404d80c70b9a0084440832f2b46097c01180ed01a10086178802100470f0c1eb90b480430bc4179833d0136031c2e6860502b60084196803a80430cf404d80c70b9a1814076833300a2014c278401f806e013c37c802128120cf404d81c3003e00bc01b87010f7a008c00880c708961b3433d822901221b3c04f82f105ce07a41848d13000219540fd83d1157500f62118168805f004419e809b018e007c2258021038600f4198802f0df2011201ec33d00220084a04809b0386023401e80c704be4c6437c8871103a05142a7857b0e42405c44093fe807b007c225801100421be419e809b0386031c91a803c806f0cf43938054803f007c0088021011a1be419e809b038650240638871103a154c0a28333066a1b3433b802f8e26017a00fc0110042023437c833d0136070ca0480c7134a21c42bd881d282e154c0a28037005e007c2ec804f00a645543c187f7027218140f083a9090a066a029c25f0122269c90f96e6809f004403b403780425024008808d067a026c0e189a50af61be4438881d0aa6051401294172b46024406380370d9a423c33a80510d4e5bdc02990a12dce082a022cead007b006c01cc14307ba07946174037867a026c01081c30022023437c940910e220742a9814506620d1c4d2857b282e1be40a081a32812070c41887d529b60132012c02300220cf404d80c704be568c04893c70ce61c841b1832701b2360c462825904ca0094028804500a65b9c3288408804b01b487c402380220cf404d80c7008601dc008833d0136031cb1a825f2b461a8494e80432d26008c01b96a52b05008e1ce80c70ba609944ad8bf7011613c4a01402180220cf404d80c707320084b1a929d0d42008cb49839d02120f1a011d29907ba00440ea801b018e008c012817b040a0904893945b0285009600881d5018e008c37c81830ace013a010c01102820f7419e809b00220e64010801b014607640a1833d01360044063839900460f7436c817b0482449c01e40218022031c19e95410bbe08140104023867a55040ac803904760124084823721290086008810509fa008418781f90c6e193c817401180460d6c1b08011004a0cac0ed4025804600440388715067a0d6c104836100fa009400d8ccd22ba00240e1809300ce4e5c07e81032b6a036c24440938b861bdc481866080cf0cf46668697024a014488b91b90a450046004802306b600441a3802500fa019c044c159010d00462c6800900220cf408e8ae88023008c1ad834700fa1964012833d0012019c0ac8011047a02941168093091211a4b7b8103272d019e00d819b0346070c0bd86f70daa1a040c285a72345008e011941702e60b74b4e891c8047008c127969d00ce2474390406780460914012801b00fa1a6c2e186810daa002493381c31229008e012801b00fa170c340833d06660cbc0a28159004626a40338705040d019e38e871b0af61a6c40d80668047008c110833d065e1b34199802500fa0b8c32c82bf0e420c24b1f81e92bde19449de9617031501f6012815500fa032448c8a51011246c417183610431023627b816880cf00243d4819e804b1a5402c830901820cf41198067011a1a5404d8061032e0f7436c802502aa030c0669667053a0a941228253014204dc0f4942f0335) (q (ReplayFast.packedGroup 6 0x4e0b4801709ee007437e8217002605540bd814312f21ecc2118bf7292a07a200bc01d0052009c0ca86ff002e05dc00981bf010e0514ac68142802f0c4c00b401d804e001c0de81770b9a00740114029804e06540b486ff07ba02c40038141037a05dc2e682eb004613dc0a4817f0ee21ecc0a6816e804f17241ee81a3004e0bac0308169028205840e380fb05ee1ed489387d5026200a41388f0e8053009c1758061028203ec17b87b32302426c0a140278cfe007c0bb40138e4a004a011c22b0059008601e817a802f05c41159467010d000601181a705fe013400b800107ba0bac0cd800302d20554712801b155e008a00bc3dd00021bec01085a30006070c00294090e6e449c00b8140804700842d183dd000207b400286fb05d61b6438087db10de46040d193f100460b4c00d402380460504072800107ba0bac00280210df6168c0f693f103fa1a54a4b8142804700041ee82eb000a008437d85a303da4fc444581428043069c18a817a802f51cc02640158006070a000c001001f001c0bb4001800205dc0aa800500220f7437b80148003000437c817700060014348801f07ba005c36c82130e021f6c0ca81a3010605a2000c1130d22003c0bb801f0676425c12b81572bde194400b83090002080480590d918e5005e3488058801f05dcb4685cd002d00160d381d702c607642e68005001e05dc00bc0e32dd6425cb4782f1046e02a2007c1d90cfe016400783dd05d60be43d99181000a058c0eb81d9034e19fc1a183130b9a01b41158171010e04bc0a281531faa08dc95f8b3d299d003e002811307ba06540df800f283e05140434005800a058c0d382fe800b00143dd880900060f7433f801703b20d0c04d817b02c6075c008817705d61ecc896819b0b9a068c0b484f707ba1bfc28a83a908f25bb41f981fd0b4e07043db4017800a1eec40487750f66000c0b484f7033607640b181d703c60f7437f867f032a05fc28a81770372120c079809b03e10016001816903b2058c0eb83dd000a1c940738195004206440bb4005800a000c0b481d902c6075c1ee8195155e06fc010977d02ed00161ee8005232605da002c0050022031a00ac2130045002600380e50e5a037c0aa80f5003626840018015294e15ec11781df07c22014004819a802b001c0088003021d003e0018168800f001c00280c700060cf40e54009a25a107a003c3dd028206540a182e90012068c007817b037e0484003400f834e0c52004c1a705fe074a003c00302d2084cb1795010df21bdc1158171010e04bc0aa81450472599404c819a8007000c007800718b2000c007801b09fa0024971814107ba04440a1400faa0a49dc0138003002e005400385fb0bfa00a40078251013a487412d400f801e0204186824b1eb100a60018007111e0782013c015001206a400bc015000603fc93b83c5002e069c59e401782be005600380030c0e00a41738003002a009c1098017000e00cc27981e10062041c93b95b5078a00ec36c82f9224e000c004817103b21be412081148077000c65281ad030e05ac0c7908f036a06241a4834b02e100ce01482e70006009c1098017001256d40ec822f0df202f2018c30f03ba06c48034015802e001c96f96cf111e005c00195b509fa001c93b83c52ab2009c27981e1001205c405c86f903a60ea4109897703b200540f78871016e06741c881748053005c00392df2d9d009e00b800700060414a648027006227fc27981e1005100c600181f5000e0c3c44784f303c200ca013d4c900060414003800902aa0584013888f00760c3c27994c903c23b94018820c8077000c003888f004e002404b94d103c213cc0828017005100ce7dd812d02563d6403d9006805307d4040830d0295009e0048c8e802f000c00b9505004e0024082801f000a483402180c6804f005c0758027020e49dc1e280292d1a338c0194029802e009c083950501d6000c0aa803b0ba2456404780288077005c0139277078a041c27e803b011e34a201dc00302aa005c01381072a0a03ac27e951100531bdc93b83c5000613f48f8909f012206bc0d5823b089e00a40be869501ca5a22014c1ad0db22442013c0eb29ee46a490680cb16a2042c1ec96e704c61b3430296ed0e1a44aa00bc0eb09fa051c00b870d01ca088c01383d3141e5344b7394f7241a49748ab80cd2dc6129a013c003004e005c0758707000e000c014810502f2483492e93e9017e04a4482818c8053005c01d814701d61c348ac860501ca45740038003252202bc44781d904a207841098029016e3f940b390068077005c38680070006281a00bc14701d649dc1ec9159002e5b3a013c1350619005e27e927707a60f640a380eb078a00cc8ac8017241a041401d888f004d00ee34a80f8804f000c93b83d3028e0f641e280eb22b2005c906810502664a2401981f303ee02bc01380cf05c202b2013c003000e49dc1e9814707b20f140759159002e00cc0fb80270d1a4f2c1338ad32249009e93b83d304a2051c1ec80eb22b2005c906800702664a245369523004e147c01d402789fa08ec001800707a6063200bd15d0342048c04280091391001e00b83f9000e0f3418d400789fa005c54a80ff020e0fe400386331206361c053400789fa005ca1180ef0006001c03b801b04260fe49bf805b1f0a3a1c0aa40178006) (ReplayFast.packedGroup 6 0x601b400480051c6a001400780070002012c00a804d0c66080c00c8e2b002e343401682891536378c7a88051038e2cc44ac94271a920b3c00640058046000e0008003009600dc0048017084638aa001c00b0096013431980130022001c001801b003a001400f9712800b012c02680070c665c4c3508049000a19fc66d963b00aa0b0c029401fa776014467c401d8002004c2118e2680370004005804d0026001c00c801b003a00142118cb8803b1bdc71b401b800e013400c86f70036001471b401b801e2884107802f1d3d006635b820300b1004e0058007004e012c319804d0406017c0008015136a080c05d801b000a0062001c0030025006e0018e06802f000c70240118006004401084230002389a008c04b0c66001c005804d00d200d416c8adf02222eb455e80051665003e003803d001e0134008804b0006010c10180410c6600cc01a82d9007e02d401294b91c1a00ec073804e8023002401c400f8012003c02580330071003e021800f002e3322007c003003a0102004c011001200f4001801b001e0024020802329c60072007c01f001e01340258633004600240038029007d003e008803d0013006c0338001001200445968011000e013400d8d070006014402586330386086c00793bb1c6e1bdc2e2811b01d1003e021800e804f000c7004009800e0134013804b0c66008c0148023000600040b28009084633fa014c00302ca0024372821b12f210d43dc8347108a012434d86150c321af4055839e804f010c025863302ca001c026801b0022341c372821b12f210d43dc834706922114024869b228238dc5a78d44803b108c013401b800601340088007009618cc000801d003e086c5a680270082006c01e401f800600040088ceb1a0e006c67f401d800600040088c31183630ac00dc02308450046001801b0082177c034804d003a0144107802f19d61e5c008401d800e006c0268003040618e40dd401b800e01341018639003617042ef86d900d6260c3ea801d00020bec02c803119fe33743dd87bd0eea1c0410a917117d6071c072805115be4fe44ac81b5028a32f41b6834700c10076101815c8037001c0158127009a170431c820300c6040427c84fb0436080c31c86e505d217041da945b1ea6260c3d980570f221f04421823f044e56ec18181c90bd22a5c06e875f0326079c25e8b468023000c00f80651835001e003804c8017194c0254007800e00040258ca51952000c0148044800f000c0378007129600bc2ef820f003a0384025800b0c66017474f80010026329402d80470845001e00180010386012c003800b0c66215c0078cae800f000c02580070066177c038801b0762321c0088caf2682000c37b8001194a070c02586330daa00746268acd195a1e0ca4c8845068e450434d80488023000465285df003a04ec6268acd195a1b940da8011059e00340b68c60802331340258633003a23f41b88c610fae0314008407180a227b4037c0031925001e0018007006a0434028801a800f000c2ef804b0ca618cc00080050386001a036c033009501a6001801e80cf010ca8b40638bda516a016ccad1a1a38d44738e3c802f005c016813d002d018612b833280bf1adc02c405dae5e109a02dcd212e26170465640458846324a005c045002d0006005800080b3018c0004047a29e0002002c001000a011a02ac2250001014e0028281000101465008000809f00145fc402b80560002025ce77000101264288000808b1bb400040438e460002020c0051ac900fe0028afa807b00146bd403b800a360201cc0051afd00de32380008067192c0004031800a330a017c00505c900b60028306805319340004027800a35d2012c0051a2d008e67a80008043002458c401f80122c6a00ec00518dd006e0048ac48033000c60d4017a2020002008c001000a0cec39182570d22417c92c40098012070c2b680108013002470080050002013467a8d6519d6324c391800b1bf606d41248c1b01ca005c1a383490e3a1c6ca628d2f0af657fc703801903fa516c3dc87bb108a20bc2d6825527b62b0c702401980021a54ae28ad92986093c14e4017800a00046b2824918361a54174836d0f6e1f5c0fe87c32b8a089c7024009801237ec0008c9300221be4ad48633036e013400095a90c661ca44da8c1b001e381a008c001000a0062007c0e501bd00260028d65036a00140008d65192633ac02687231cee092417482030c66306c47387b71c0e0d1c1a48b4f1a5d001e42b8cae800b01a4000c003001e000400280170096001a002c1770df600240e181690dae001438087bd23260f72004c0010012003c0d381fe8013000400d83dd001e1cb40b4800902ee0044b2581d1045e355c44880348023084c0078169001205dc1ee800526e5003e1ee800f04d60044109800526e654040bb81b9000208240f581f1059e02545288024801f0f740088213000a4dcc0074017806e007a008c0170022001a00bc1770df60f74002800102d2068c0a18013002e006c4148038802f050c0d1800100c2050437d86d9023d004e0e185690225001600280170026075401080e50411005e009801b02d2050c026868102aa19fc0e3896d07ba13dc017401387ba00a4013819502d2005c27b801302ee0524bbe91d925de06fc2bd83472781)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35365 : (runProg 6 (evenMask 217) (s35365,get4 s35365 0) p35365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h72 h74 h84 h90 h91 h107 h108 h110 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R Z7445 u28 28),(R u1 Z3 1)⟩,⟨Z877,(R (R Z4748 u56 56) u120 120),Z877,Z877⟩,⟨Z1814,Z5256,Z1814,Z1814⟩,⟨Z2608,(R (R Z5776 u56 56) u120 120),Z2608,Z2608⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3982,(R Z7760 u28 28),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z4886 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1940,(R Z5365 u90 90),Z1940,Z1940⟩,⟨(R u62 Z2777 62),Z6182,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4263 u90 90),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1364 u28 28),Z4994,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5492 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6666,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z702 u110 110),Z4492,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1649,(R Z5121 u84 84),Z1649,Z1649⟩,⟨(R Z2423 u43 43),(R (R Z5647 u56 56) u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3475,Z6926,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R Z7512 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4784 u90 90) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u44 Z1833 44),Z5287,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2646,(R (R Z5835 u56 56) u120 120),Z2646,Z2646⟩⟩,⟨⟨Z290,(R Z4063 u91 91),Z290,Z290⟩,⟨Z1126,(R Z4914 u84 84),Z1126,Z1126⟩,⟨(R Z1971 u110 110),(R Z5397 u90 90),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u127 Z2862 127),(R Z6362 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1474,(R (R Z5033 u56 56) u120 120),Z1474,Z1474⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5532,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6782,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4544 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5149 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5683,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3527,(R Z6999 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R Z7590 u28 28),(R u1 Z45 1)⟩,⟨(R Z994 u28 28),(R Z4807 u91 91),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1865 u108 108),(R (R Z5315 u90 90) u91 91),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,(R (R Z5869 u56 56) u120 120),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4131 u84 84) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z4938 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R Z5432 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6431,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z589,(R Z4346 u91 91),Z589,Z589⟩,⟨(R u126 Z1542 126),(R Z5063 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u44 (R Z2266 u43 43) 44),Z5570,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3351,Z6811,Z3351,Z3351⟩⟩,⟨⟨Z785,(R (R Z4639 u56 56) u120 120),Z785,Z785⟩,⟨Z1743,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z5710,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7301,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R Z7692 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z4843,Z1070,Z1070⟩,⟨Z1909,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1909,Z1909⟩,⟨Z2741,Z6018,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z342 7),Z4200,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z4964 u91 91),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R Z2056 u56 56),(R Z5465 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6538 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z649,(R (R Z4411 u56 56) u120 120),Z649,Z649⟩,⟨(R u127 Z1594 127),(R (R Z5088 u84 84) u91 91),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5610,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3422,Z6856,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),Z4696,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R Z5211 u91 91),Z1762,Z1762⟩,⟨Z2567,Z5741,Z2567,Z2567⟩,⟨Z3633,(R Z7355 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R Z7450 u28 28),(R u1 Z7 1)⟩,⟨Z897,(R Z4762 u84 84),Z897,Z897⟩,⟨Z1821,Z5262,Z1821,Z1821⟩,⟨Z2613,(R (R Z5786 u56 56) u120 120),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3988 u90 90),Z7774,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z4892,Z1105,Z1105⟩,⟨Z1949,(R Z5371 u90 90),Z1949,Z1949⟩,⟨(R u62 Z2790 62),Z6226,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4271 u90 90),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5004,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5497 u91 91),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),Z6710,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4502 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,(R Z5128 u84 84),Z1656,Z1656⟩,⟨Z2429,Z5655,Z2429,Z2429⟩,⟨Z3498,Z6957,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7520,(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R Z4788 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1837,Z5294,Z1837,Z1837⟩,⟨Z2658,Z5841,Z2658,Z2658⟩⟩,⟨⟨(R Z294 u72 72),Z4076,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u7 Z1132 7),(R Z4921 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u110 110),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 Z2866 127),Z6374,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z551,(R Z4322 u91 91),Z551,Z551⟩,⟨Z1485,(R (R Z5039 u56 56) u120 120),Z1485,Z1485⟩,⟨(R (R u107 Z2241 107) u123 123),Z5540,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u126 Z3302 126),Z6794,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4564,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5153 u84 84),Z1712,Z1712⟩,⟨Z2463,Z5689,Z2463,Z2463⟩,⟨Z3534,Z7188,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R Z7595 u28 28),(R u65 Z65 65)⟩,⟨Z1032,Z4814,Z1032,Z1032⟩,⟨(R Z1869 u108 108),(R (R Z5321 u90 90) u91 91),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2695,Z5966,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z329 71),(R Z4151 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z4945 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z5446 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6466,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z609,(R (R (R Z4359 u56 56) u91 91) u120 120),Z609,Z609⟩,⟨Z1554,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1554,Z1554⟩,⟨Z2308,(R (R Z5578 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3357,(R Z6819 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z791,Z4652,Z791,Z791⟩,⟨Z1750,(R Z5188 u84 84),Z1750,Z1750⟩,⟨(R u57 Z2522 57),Z5715,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,(R Z7310 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z155,Z3864,(R Z7736 u28 28),Z155⟩,⟨Z1075,(R (R Z4856 u56 56) u120 120),Z1075,Z1075⟩,⟨Z1920,(R Z5342 u90 90),Z1920,Z1920⟩,⟨Z2751,Z6047,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z398 1),Z4227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z4972,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,(R Z5469 u91 91),Z2067,Z2067⟩,⟨(R u44 Z3079 44),(R Z6562 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4422,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1614,(R (R Z5096 u84 84) u91 91),Z1614,Z1614⟩,⟨(R u62 Z2354 62),Z5625,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3428,Z6867,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4710 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),(R Z5218 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2581,(R (R Z5750 u56 56) u120 120),Z2581,Z2581⟩,⟨Z3645,Z7364,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,Z7494,(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z4772,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z5266,Z1825,Z1825⟩,⟨Z2630,Z5821,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4020,Z7810,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R (R Z4901 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1954,(R Z5377 u90 90),Z1954,Z1954⟩,⟨(R u126 Z2807 126),Z6306,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R u74 Z490 74) u90 90),(R Z4276 u90 90),(R (R u74 Z490 74) u90 90),(R (R u74 Z490 74) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5009 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2141,(R (R (R Z5503 u56 56) u91 91) u120 120),Z2141,Z2141⟩,⟨(R u127 Z3245 127),Z6749,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4508,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2435 127),Z5664,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3509,Z6980,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7539,(R u65 Z33 65)⟩,⟨Z976,(R Z4793 u90 90),Z976,Z976⟩,⟨Z1848,(R (R Z5300 u56 56) u120 120),Z1848,Z1848⟩,⟨(R Z2665 u123 123),Z5848,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z298,Z4084,Z298,Z298⟩,⟨(R u7 Z1145 7),Z4926,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z6394,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u74 Z573 74),(R Z4330 u91 91),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1496 u125 125),(R (R Z5048 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2256 44),Z5549,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3321,Z6799,Z3321,Z3321⟩⟩,⟨⟨Z770,(R (R Z4578 u56 56) u120 120),Z770,Z770⟩,⟨Z1729,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1729,Z1729⟩,⟨Z2489,(R (R Z5695 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3550,Z7203,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3809,Z7613,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1053,Z4820,Z1053,Z1053⟩,⟨Z1893,(R Z5327 u90 90),Z1893,Z1893⟩,⟨(R (R Z2714 u84 84) u120 120),Z5986,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1183,(R Z4952 u91 91),Z1183,Z1183⟩,⟨(R u71 Z2022 71),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6498,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z628,(R Z4364 u91 91),Z628,Z628⟩,⟨Z1564,(R (R Z5075 u84 84) u90 90),Z1564,Z1564⟩,⟨Z2319,Z5591,Z2319,Z2319⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩,⟨⟨Z800,(R (R Z4662 u56 56) u120 120),Z800,Z800⟩,⟨Z1754,(R Z5197 u90 90),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z5730,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7326,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z163,Z3874,(R Z7743 u28 28),Z163⟩,⟨Z1080,Z4863,Z1080,Z1080⟩,⟨Z1924,(R Z5350 u90 90),Z1924,Z1924⟩,⟨Z2761,(R Z6063 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4243 u56 56) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1279 121),Z4981,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5482 u91 91),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6594,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4444,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5103 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2362 62),Z5632,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,Z6905,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),Z4716,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1793 107),Z5228,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2586,(R (R Z5765 u56 56) u120 120),Z2586,Z2586⟩,⟨Z3661,Z7400,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z7506,(R u65 Z20 65)⟩,⟨Z917,Z4779,Z917,Z917⟩,⟨(R u44 Z1829 44),Z5273,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2638,Z5828,Z2638,Z2638⟩⟩,⟨⟨Z267,(R Z4051 u84 84),Z267,Z267⟩,⟨Z1121,(R Z4908 u84 84),Z1121,Z1121⟩,⟨Z1962,(R Z5391 u90 90),Z1962,Z1962⟩,⟨(R Z2821 u120 120),Z6350,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z496,(R Z4292 u90 90),Z496,Z496⟩,⟨Z1464,Z5015,Z1464,Z1464⟩,⟨(R (R Z2183 u108 108) u110 110),Z5522,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6762,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4528,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5141 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2440 107),(R (R Z5669 u56 56) u120 120),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3517,(R Z6993 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,Z7581,(R u1 Z38 1)⟩,⟨Z983,(R Z4802 u91 91),Z983,Z983⟩,⟨Z1856,Z5308,Z1856,Z1856⟩,⟨Z2670,Z5858,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z315 7),Z4108,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z4931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),(R Z5425 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),(R Z6411 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z580,(R Z4340 u91 91),Z580,Z580⟩,⟨(R u126 Z1530 126),(R (R Z5058 u84 84) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2260 44),(R (R Z5563 u56 56) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3326,Z6805,Z3326,Z3326⟩⟩,⟨⟨Z779,Z4624,Z779,Z779⟩,⟨Z1735,(R Z5174 u84 84),Z1735,Z1735⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z5702 u56 56) u120 120),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3568,(R Z7228 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R Z7646 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R (R Z4835 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1900,(R Z5332 u90 90),Z1900,Z1900⟩,⟨Z2719,Z5998,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),(R Z4191 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z4958 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2041,(R Z5458 u91 91),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6514,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z635,Z4392,Z635,Z635⟩,⟨Z1582,(R (R Z5080 u84 84) u90 90),Z1582,Z1582⟩,⟨Z2336,Z5602,Z2336,Z2336⟩,⟨Z3384,(R Z6843 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z808 u72 72),Z4680,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1758,(R Z5202 u90 90),Z1758,Z1758⟩,⟨(R u121 Z2550 121),(R (R Z5735 u56 56) u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3618,Z7338,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3878,(R Z7752 u28 28),(R (R Z188 u72 72) u84 84)⟩,⟨Z1089,Z4881,Z1089,Z1089⟩,⟨Z1930,(R Z5357 u90 90),Z1930,Z1930⟩,⟨(R Z2769 u125 125),Z6081,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4254 u90 90) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z4986,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u57 Z2091 57),(R Z5486 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6630,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u74 Z684 74),Z4464,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1638,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1638,Z1638⟩,⟨(R u62 Z2368 62),Z5638,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),(R Z4733 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1799 107),(R (R Z5244 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2598,Z5770,Z2598,Z2598⟩,⟨Z3677,Z7416,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R Z7446 u28 28),(R u1 Z4 1)⟩,⟨Z879,Z4749,Z879,Z879⟩,⟨Z1818,Z5258,Z1818,Z1818⟩,⟨Z2610,Z5777,Z2610,Z2610⟩⟩,⟨⟨Z194,Z3984,(R Z7761 u28 28),Z194⟩,⟨(R Z1101 u30 30),Z4887,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1943,(R Z5366 u90 90),Z1943,Z1943⟩,⟨(R u62 Z2780 62),Z6190,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u74 Z477 74),(R Z4264 u90 90),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R Z1365 u28 28),Z4995,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5494 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),Z6670,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨Z1650,(R Z5122 u84 84),Z1650,Z1650⟩,⟨(R Z2425 u63 63),Z5648,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3477,(R Z6936 u28 28),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,Z7514,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4785 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,(R (R Z5289 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2649,Z5838,Z2649,Z2649⟩⟩,⟨⟨Z291,(R Z4064 u91 91),Z291,Z291⟩,⟨Z1127,(R Z4915 u84 84),Z1127,Z1127⟩,⟨(R Z1972 u110 110),(R Z5398 u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2863,(R Z6363 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1475,Z5034,Z1475,Z1475⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5534,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6783 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4548,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5150 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R (R Z5684 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3530,(R Z7000 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R Z7591 u28 28),(R u65 Z62 65)⟩,⟨(R Z996 u28 28),(R Z4808 u91 91),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1866 u108 108),(R (R Z5316 u90 90) u91 91),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2682,Z5947,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z326 71),(R Z4139 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z4941 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2948 57),Z6442,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4348 u91 91),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1546 126),(R Z5065 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z5573,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3352,Z6813,Z3352,Z3352⟩⟩,⟨⟨Z787,(R (R Z4640 u56 56) u120 120),Z787,Z787⟩,⟨Z1744,(R Z5181 u84 84),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z5711,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z7307,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7695 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z4845,Z1072,Z1072⟩,⟨Z1911,(R Z5338 u90 90),Z1911,Z1911⟩,⟨Z2744,Z6022,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z343 7),Z4208,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z4967,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2057,(R Z5466 u91 91),Z2057,Z2057⟩,⟨(R u57 Z3022 57),(R Z6542 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z651,(R (R Z4412 u56 56) u120 120),Z651,Z651⟩,⟨(R u127 Z1595 127),(R (R Z5091 u84 84) u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5613,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,Z6858,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4698 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5212 u91 91),Z1763,Z1763⟩,⟨Z2573,(R (R Z5744 u56 56) u120 120),Z2573,Z2573⟩,⟨Z3635,(R Z7356 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7451 u28 28),(R u1 Z12 1)⟩,⟨Z909,(R Z4764 u84 84),Z909,Z909⟩,⟨Z1822,Z5263,Z1822,Z1822⟩,⟨Z2619,Z5817,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4002,Z7798,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R Z4895 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1950,(R Z5374 u90 90),Z1950,Z1950⟩,⟨(R u62 Z2792 62),Z6245,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R u74 Z487 74) u90 90),(R Z4272 u90 90),(R (R u74 Z487 74) u90 90),(R (R u74 Z487 74) u90 90)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5005,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u121 Z2126 121),(R Z5499 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),Z6717,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4503 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,(R Z5131 u84 84),Z1658,Z1658⟩,⟨(R u127 Z2430 127),Z5656,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3501,(R Z6961 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R Z7522 u28 28),(R u65 Z30 65)⟩,⟨Z971,(R Z4789 u90 90),Z971,Z971⟩,⟨(R u44 Z1838 44),(R (R Z5295 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2660 u123 123),(R (R Z5844 u56 56) u120 120),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z295 u72 72),Z4079,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u7 Z1135 7),(R Z4922 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z5406 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2868 127),Z6378,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4324 u91 91),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1487,Z5040,Z1487,Z1487⟩,⟨(R u44 Z2253 44),Z5543,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3303 126),Z6795,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4568,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1717,Z1717⟩,⟨(R u44 Z2472 44),(R (R Z5690 u56 56) u120 120),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3545,Z7189,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3803,(R Z7596 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1044,Z4815,Z1044,Z1044⟩,⟨Z1871,(R (R Z5322 u90 90) u91 91),Z1871,Z1871⟩,⟨Z2700,Z5970,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z330 71),(R Z4163 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z4946 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z5447 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6486,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,(R (R (R Z4360 u56 56) u91 91) u120 120),Z620,Z620⟩,⟨Z1555,(R Z5071 u84 84),Z1555,Z1555⟩,⟨Z2310,(R (R Z5581 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3359,(R Z6829 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z794,Z4654,Z794,Z794⟩,⟨Z1751,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1751,Z1751⟩,⟨(R u121 Z2535 121),Z5725,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z7311,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z158,Z3866,(R Z7739 u28 28),Z158⟩,⟨Z1076,Z4857,Z1076,Z1076⟩,⟨Z1921,(R Z5345 u90 90),Z1921,Z1921⟩,⟨Z2755,Z6051,Z2755,Z2755⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4228,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1242 57),Z4973,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u72 72),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6563 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4431,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5097 u84 84) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2356 62),Z5626,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,Z6876,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4711 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1788,Z1788⟩,⟨Z2582,Z5761,Z2582,Z2582⟩,⟨Z3647,Z7375,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,Z7496,(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4774,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u44 Z1826 44),Z5269,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2632,Z5824,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4023,Z7815,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z4904 u84 84),Z1114,Z1114⟩,⟨Z1956,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1956,Z1956⟩,⟨(R u126 Z2815 126),Z6322,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u74 Z491 74) u90 90),(R Z4283 u90 90),(R (R u74 Z491 74) u90 90),(R (R u74 Z491 74) u90 90)⟩,⟨Z1447,Z5010,Z1447,Z1447⟩,⟨(R u44 Z2147 44),(R Z5504 u91 91),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3246 127),Z6750,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4515,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5136 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2437 127),Z5665,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3510,(R Z6982 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7559,(R u65 Z34 65)⟩,⟨Z977,(R Z4795 u90 90),Z977,Z977⟩,⟨Z1850,Z5301,Z1850,Z1850⟩,⟨Z2666,(R (R Z5850 u56 56) u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z302 7),Z4091,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z4927,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R Z5419 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6395,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z574 74),(R Z4331 u91 91),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1497 u125 125),(R (R Z5051 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2257 44),Z5559,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3322,Z6800,Z3322,Z3322⟩⟩,⟨⟨Z771,(R (R Z4579 u56 56) u120 120),Z771,Z771⟩,⟨Z1730,(R Z5170 u84 84),Z1730,Z1730⟩,⟨Z2500,Z5696,Z2500,Z2500⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3820,(R Z7633 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1054,Z4821,Z1054,Z1054⟩,⟨Z1894,(R Z5328 u90 90),Z1894,Z1894⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5990 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1187,(R Z4954 u91 91),Z1187,Z1187⟩,⟨(R u71 Z2023 71),(R Z5452 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6502,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z629,Z4371,Z629,Z629⟩,⟨Z1565,(R (R Z5076 u84 84) u90 90),Z1565,Z1565⟩,⟨Z2320,Z5593,Z2320,Z2320⟩,⟨Z3376,Z6837,Z3376,Z3376⟩⟩,⟨⟨Z803,(R (R Z4663 u56 56) u120 120),Z803,Z803⟩,⟨Z1755,(R Z5198 u90 90),Z1755,Z1755⟩,⟨(R u121 Z2544 121),Z5732,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,Z7332,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z164,Z3875,(R Z7745 u28 28),Z164⟩,⟨Z1082,(R (R Z4865 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1925,(R Z5352 u90 90),Z1925,Z1925⟩,⟨Z2764,Z6074,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4244 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z4983,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5483 u91 91),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6602,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4458 u56 56) u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1633,(R Z5104 u84 84),Z1633,Z1633⟩,⟨(R u62 Z2364 62),Z5634,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3454,Z6906,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4722 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z5233,Z1794,Z1794⟩,⟨Z2589,Z5766,Z2589,Z2589⟩,⟨Z3663,(R Z7401 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,Z7507,(R u65 Z21 65)⟩,⟨Z926,Z4780,Z926,Z926⟩,⟨Z1830,(R (R Z5274 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2640,(R (R Z5829 u56 56) u120 120),Z2640,Z2640⟩⟩,⟨⟨Z268,Z4056,Z268,Z268⟩,⟨Z1123,(R Z4910 u84 84),Z1123,Z1123⟩,⟨Z1963,(R Z5393 u90 90),Z1963,Z1963⟩,⟨Z2825,Z6354,Z2825,Z2825⟩⟩,⟨⟨Z499,(R Z4294 u90 90),Z499,Z499⟩,⟨(R Z1469 u30 30),(R (R Z5018 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2226 107),Z5525,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z6769 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4532,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5142 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2441 127),Z5670,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3519,(R Z6994 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,Z7586,(R u1 Z39 1)⟩,⟨Z986,(R Z4803 u91 91),Z986,Z986⟩,⟨Z1857,(R (R Z5310 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2674,(R (R Z5860 u56 56) u120 120),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4111 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z4933,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5427 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),Z6418,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u74 Z583 74),(R Z4342 u91 91),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u126 Z1535 126),(R Z5059 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2261 44),Z5564,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3333,Z6807,Z3333,Z3333⟩⟩,⟨⟨Z780,Z4628,Z780,Z780⟩,⟨Z1739,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1739,Z1739⟩,⟨(R Z2504 u110 110),Z5703,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3569,(R Z7252 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R Z7650 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1062,Z4836,Z1062,Z1062⟩,⟨Z1902,(R Z5333 u90 90),Z1902,Z1902⟩,⟨Z2729,Z6002,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z339 7),(R Z4192 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R Z4959 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2052,(R Z5460 u91 91),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6526,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,Z4396,Z644,Z644⟩,⟨(R u127 Z1583 127),(R (R Z5081 u84 84) u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2339,(R (R Z5605 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3385,(R Z6845 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z809 u72 72),(R (R Z4682 u56 56) u120 120),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1759,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1759,Z1759⟩,⟨(R u121 Z2551 121),Z5736,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,Z7340,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3879,(R Z7753 u28 28),(R Z189 u72 72)⟩,⟨Z1092,Z4883,Z1092,Z1092⟩,⟨Z1931,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1931,Z1931⟩,⟨(R Z2770 u125 125),Z6094,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4256 u90 90) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z4988 u56 56) u120 120),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u57 Z2093 57),(R Z5488 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6642,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u74 Z689 74),Z4484,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1640,(R Z5113 u84 84),Z1640,Z1640⟩,⟨Z2401,(R (R Z5640 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3470,Z6921,Z3470,Z3470⟩⟩,⟨⟨Z859,(R Z4736 u91 91),Z859,Z859⟩,⟨(R u107 Z1802 107),Z5248,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2602,(R (R Z5771 u56 56) u120 120),Z2602,Z2602⟩,⟨Z3689,(R Z7424 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R Z7447 u28 28),(R u1 Z5 1)⟩,⟨Z882,(R Z4755 u84 84),Z882,Z882⟩,⟨Z1819,Z5260,Z1819,Z1819⟩,⟨Z2611,(R (R Z5780 u56 56) u120 120),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3985 u90 90),(R Z7766 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),Z4890,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1945,(R Z5367 u90 90),Z1945,Z1945⟩,⟨(R u62 Z2781 62),Z6198,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4266 u90 90),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1439,(R (R Z4999 u56 56) u120 120),Z1439,Z1439⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5495 u91 91),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),Z6682,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4500,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1654,Z1654⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z5650 u56 56) u120 120),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3491,(R Z6949 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,Z7515,(R u65 Z27 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4786 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u44 Z1835 44),Z5292,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2651,Z5839,Z2651,Z2651⟩⟩,⟨⟨Z292,Z4071,Z292,Z292⟩,⟨Z1128,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1128,Z1128⟩,⟨(R Z1974 u110 110),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2864,Z6366,Z2864,Z2864⟩⟩,⟨⟨(R Z540 u91 91),(R Z4308 u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1476,Z5036,Z1476,Z1476⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z5535,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6791,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4558,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5151 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u44 Z2459 44),Z5685,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3531,Z7174,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3789,(R Z7592 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1023,(R Z4809 u91 91),Z1023,Z1023⟩,⟨Z1867,(R (R Z5317 u90 90) u91 91),Z1867,Z1867⟩,⟨Z2686,Z5954,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z327 71),(R Z4142 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z4942 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),(R Z5441 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z6450,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,(R Z4356 u91 91),Z599,Z599⟩,⟨(R Z1547 u90 90),(R Z5066 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2295,(R (R Z5574 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3353,Z6816,Z3353,Z3353⟩⟩,⟨⟨Z788,Z4644,Z788,Z788⟩,⟨Z1746,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z5713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7308,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R Z7696 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,(R (R Z4846 u56 56) u120 120),Z1073,Z1073⟩,⟨Z1914,(R Z5340 u90 90),Z1914,Z1914⟩,⟨Z2748,Z6026,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z344 7),Z4215,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z4968,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2058,(R Z5467 u91 91),Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R Z6549 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,Z4414,Z652,Z652⟩,⟨(R Z1600 u91 91),(R (R Z5092 u84 84) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2347 u125 125),(R (R Z5614 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,Z6861,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4699 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R Z5215 u91 91),Z1764,Z1764⟩,⟨Z2576,(R (R Z5747 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3642,(R Z7357 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,Z7490,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4765 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1823 44),Z5264,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2620,Z5819,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4010,Z7801,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R (R Z4898 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1951,(R Z5375 u90 90),Z1951,Z1951⟩,⟨(R u126 Z2803 126),Z6286,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4274 u90 90),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5006,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2128 121),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z6719,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4504 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5132 u84 84),Z1659,Z1659⟩,⟨(R u127 (R u107 Z2433 107) 127),(R (R Z5660 u56 56) u120 120),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3505,(R Z6972 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7525 u28 28),(R u65 Z31 65)⟩,⟨Z973,(R Z4791 u90 90),Z973,Z973⟩,⟨Z1845,Z5296,Z1845,Z1845⟩,⟨(R Z2661 u123 123),Z5845,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z296 u72 72),Z4080,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u7 Z1137 7),Z4923,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2869 127),Z6379,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4327 u91 91),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1490,(R (R Z5044 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u44 Z2254 44),Z5544,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3306 126),(R Z6796 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z758,Z4570,Z758,Z758⟩,⟨Z1724,(R Z5155 u84 84),Z1724,Z1724⟩,⟨(R Z2478 u64 64),Z5691,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3547,(R Z7192 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z7605,(R u65 Z67 65)⟩,⟨Z1046,Z4816,Z1046,Z1046⟩,⟨Z1873,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1873,Z1873⟩,⟨Z2706,Z5974,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z331 71),(R Z4164 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1177,Z1177⟩,⟨(R u71 Z2019 71),(R Z5449 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z6494 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,(R Z4361 u91 91),Z621,Z621⟩,⟨Z1556,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1556,Z1556⟩,⟨Z2316,(R (R Z5584 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩,⟨⟨Z796,Z4659,Z796,Z796⟩,⟨Z1752,(R (R Z5193 u90 90) u91 91),Z1752,Z1752⟩,⟨(R u121 Z2538 121),Z5726,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,Z7314,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z161,Z3868,(R Z7741 u28 28),Z161⟩,⟨Z1077,Z4861,Z1077,Z1077⟩,⟨Z1922,(R Z5346 u90 90),Z1922,Z1922⟩,⟨Z2757,Z6055,Z2757,Z2757⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4230,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1245 57),(R (R Z4976 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5471 u91 91),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3115,Z6574,Z3115,Z3115⟩⟩,⟨⟨(R Z676 u30 30),Z4432,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2358 62),(R (R Z5629 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3443,Z6901,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4712 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),(R Z5220 u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2584,Z5762,Z2584,Z2584⟩,⟨Z3649,Z7385,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7499,(R u1 Z18 1)⟩,⟨(R Z915 u90 90),Z4776,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u44 Z1827 44),Z5270,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2635,(R (R Z5825 u56 56) u120 120),Z2635,Z2635⟩⟩,⟨⟨Z247,Z4034,Z7817,Z247⟩,⟨Z1115,(R (R Z4905 u84 84) u90 90),Z1115,Z1115⟩,⟨Z1957,(R Z5380 u90 90),Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z6326,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u74 Z492 74) u90 90),(R Z4284 u90 90),(R (R u74 Z492 74) u90 90),(R (R u74 Z492 74) u90 90)⟩,⟨Z1459,Z5013,Z1459,Z1459⟩,⟨(R Z2161 u10 10),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u127 Z3247 127),Z6751,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4516,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5138 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z5666,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3512,Z6990,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R Z7568 u28 28),Z35⟩,⟨Z980,(R (R (R Z4796 u56 56) u90 90) u120 120),Z980,Z980⟩,⟨Z1851,(R (R Z5304 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2668,(R (R Z5854 u56 56) u120 120),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),Z4092,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z4929,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z5421 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6406,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z575 74),(R Z4332 u91 91),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1498 u125 125),Z5052,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2258 44),Z5560,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3323,Z6801,Z3323,Z3323⟩⟩,⟨⟨Z774,(R (R Z4580 u56 56) u120 120),Z774,Z774⟩,⟨Z1732,(R Z5172 u84 84),Z1732,Z1732⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5699 u56 56) u120 120),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7641,(R u65 Z71 65)⟩,⟨Z1056,(R (R Z4823 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1895,(R Z5329 u90 90),Z1895,Z1895⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5991 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,(R Z4955 u91 91),Z1193,Z1193⟩,⟨Z2030,(R Z5454 u91 91),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6506,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z631,Z4376,Z631,Z631⟩,⟨(R Z1577 u63 63),(R (R Z5077 u84 84) u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2332,(R (R Z5595 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3378,(R Z6841 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z805 u72 72),(R (R Z4664 u56 56) u120 120),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1756,(R Z5200 u90 90),Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z5733,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z7333 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z165,Z3876,(R Z7747 u28 28),Z165⟩,⟨Z1086,Z4866,Z1086,Z1086⟩,⟨Z1927,(R Z5353 u90 90),Z1927,Z1927⟩,⟨(R Z2766 u125 125),Z6078,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z4984,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2083,(R Z5484 u91 91),Z2083,Z2083⟩,⟨(R Z3123 u108 108),Z6622,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z680,(R (R Z4459 u56 56) u120 120),Z680,Z680⟩,⟨Z1635,(R Z5109 u84 84),Z1635,Z1635⟩,⟨(R u62 Z2365 62),(R (R Z5635 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3456,Z6918,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4723 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1796 107),Z5241,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2590,Z5768,Z2590,Z2590⟩,⟨Z3665,Z7412,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7509,(R u65 Z22 65)⟩,⟨Z938,(R (R Z4781 u56 56) u120 120),Z938,Z938⟩,⟨Z1831,Z5275,Z1831,Z1831⟩,⟨Z2642,(R (R Z5832 u56 56) u120 120),Z2642,Z2642⟩⟩,⟨⟨Z269,(R Z4059 u90 90),Z269,Z269⟩,⟨Z1124,(R Z4911 u84 84),Z1124,Z1124⟩,⟨Z1966,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1966,Z1966⟩,⟨(R Z2848 u56 56),Z6358,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z514,(R (R (R Z4301 u56 56) u90 90) u120 120),Z514,Z514⟩,⟨(R Z1470 u30 30),Z5029,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z5529 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6779,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4540,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2443 127),Z5680,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3521,(R Z6995 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R Z7588 u28 28),(R u1 Z41 1)⟩,⟨Z989,(R Z4805 u91 91),Z989,Z989⟩,⟨Z1860,(R (R Z5313 u90 90) u91 91),Z1860,Z1860⟩,⟨Z2675,(R (R Z5863 u56 56) u120 120),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4112 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z4934 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6422,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z584 74),(R Z4343 u91 91),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u126 Z1536 126),(R Z5060 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2262 44),Z5566,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z782,Z4636,Z782,Z782⟩,⟨Z1740,(R Z5176 u84 84),Z1740,Z1740⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z5705 u56 56) u120 120),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3570,Z7295,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,Z7665,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1064,Z4839,Z1064,Z1064⟩,⟨Z1903,(R Z5334 u90 90),Z1903,Z1903⟩,⟨Z2735,Z6006,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),(R Z4195 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R Z4960 u91 91),Z1210,Z1210⟩,⟨(R Z2053 u56 56),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6530,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z646,Z4400,Z646,Z646⟩,⟨(R u127 Z1588 127),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5606,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3386,(R Z6846 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z810 u72 72),(R (R Z4683 u56 56) u120 120),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1760,(R Z5206 u90 90),Z1760,Z1760⟩,⟨Z2556,Z5739,Z2556,Z2556⟩,⟨Z3620,Z7347,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3881,(R Z7754 u28 28),(R (R Z190 u72 72) u84 84)⟩,⟨Z1095,Z4884,Z1095,Z1095⟩,⟨Z1934,(R Z5361 u90 90),Z1934,Z1934⟩,⟨(R Z2771 u125 125),Z6098,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u74 Z467 74),(R Z4258 u90 90),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1358,Z4989,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5489 u91 91),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3181 62),Z6646,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z692,Z4486,Z692,Z692⟩,⟨Z1643,(R Z5117 u84 84),Z1643,Z1643⟩,⟨Z2403,Z5641,Z2403,Z2403⟩,⟨Z3471,(R Z6922 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z864,Z4744,Z864,Z864⟩,⟨(R u107 Z1805 107),Z5251,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2605,Z5772,Z2605,Z2605⟩,⟨Z3690,(R Z7434 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R Z7448 u28 28),(R u1 Z6 1)⟩,⟨Z887,(R Z4761 u84 84),Z887,Z887⟩,⟨(R u44 Z1820 44),Z5261,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2612,(R (R Z5783 u56 56) u120 120),Z2612,Z2612⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3987 u90 90),(R Z7768 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z4891 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1948,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1948,Z1948⟩,⟨(R u62 Z2789 62),Z6215,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u74 Z481 74),(R Z4268 u90 90),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5002,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),Z6702,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4501 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,(R Z5125 u84 84),Z1655,Z1655⟩,⟨(R u107 Z2428 107),Z5653,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3495,Z6954,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z7517,(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4787 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u44 Z1836 44),Z5293,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2652,(R (R Z5840 u56 56) u120 120),Z2652,Z2652⟩⟩,⟨⟨Z293,Z4072,Z293,Z293⟩,⟨Z1129,(R Z4919 u84 84),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z5401 u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z2865 127),Z6370,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z546,(R Z4316 u91 91),Z546,Z546⟩,⟨Z1484,Z5037,Z1484,Z1484⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z5539 u56 56) u120 120),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6793,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4560,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5152 u84 84),Z1706,Z1706⟩,⟨(R u44 Z2461 44),Z5687,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3533,(R Z7178 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R Z7594 u28 28),(R u65 Z64 65)⟩,⟨Z1030,(R (R (R Z4810 u56 56) u91 91) u120 120),Z1030,Z1030⟩,⟨(R Z1868 u108 108),(R (R Z5320 u90 90) u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2694,Z5962,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),(R Z4147 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z4944 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z5444 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6462,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z603,(R (R (R Z4358 u56 56) u91 91) u120 120),Z603,Z603⟩,⟨Z1553,(R Z5067 u84 84),Z1553,Z1553⟩,⟨Z2304,Z5575,Z2304,Z2304⟩,⟨Z3355,Z6818,Z3355,Z3355⟩⟩,⟨⟨Z790,Z4651,Z790,Z790⟩,⟨Z1749,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1749,Z1749⟩,⟨(R u57 Z2521 57),(R (R Z5714 u56 56) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,Z7309,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7705,Z141⟩,⟨Z1074,Z4847,Z1074,Z1074⟩,⟨Z1919,(R Z5341 u90 90),Z1919,Z1919⟩,⟨Z2749,Z6046,Z2749,Z2749⟩⟩,⟨⟨Z387,Z4224,Z387,Z387⟩,⟨Z1235,Z4971,Z1235,Z1235⟩,⟨Z2061,(R Z5468 u91 91),Z2061,Z2061⟩,⟨Z3071,(R Z6551 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z654,Z4416,Z654,Z654⟩,⟨Z1606,(R (R Z5095 u84 84) u91 91),Z1606,Z1606⟩,⟨(R u62 Z2351 62),Z5615,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,Z6864,Z3427,Z3427⟩⟩,⟨⟨Z833,(R (R Z4700 u56 56) u120 120),Z833,Z833⟩,⟨Z1765,(R Z5216 u91 91),Z1765,Z1765⟩,⟨Z2579,Z5748,Z2579,Z2579⟩,⟨Z3644,(R Z7360 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R Z7491 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4768 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1824,(R (R Z5265 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2623,(R (R Z5820 u56 56) u120 120),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4012,Z7806,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z4899,Z1108,Z1108⟩,⟨Z1953,(R Z5376 u90 90),Z1953,Z1953⟩,⟨(R u126 Z2806 126),Z6294,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R u74 Z489 74) u90 90),(R Z4275 u90 90),(R (R u74 Z489 74) u90 90),(R (R u74 Z489 74) u90 90)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5008,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2136,(R Z5501 u91 91),Z2136,Z2136⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6720,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4506,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5134 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2434 107),Z5661,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3506,Z6976,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7529 u28 28),(R u65 Z32 65)⟩,⟨Z974,(R Z4792 u90 90),Z974,Z974⟩,⟨Z1847,Z5299,Z1847,Z1847⟩,⟨(R Z2663 u123 123),(R (R Z5847 u56 56) u120 120),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z297 u72 72),Z4083,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u7 Z1141 7),Z4925,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u120 120),Z6390,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4328 u91 91),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1495 u125 125),Z5045,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2255 44),(R (R Z5548 u56 56) u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3319,Z6798,Z3319,Z3319⟩⟩,⟨⟨Z761,Z4576,Z761,Z761⟩,⟨Z1726,(R Z5165 u84 84),Z1726,Z1726⟩,⟨Z2488,Z5693,Z2488,Z2488⟩,⟨Z3548,Z7200,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z7607,(R u65 Z68 65)⟩,⟨Z1051,Z4819,Z1051,Z1051⟩,⟨Z1879,(R (R Z5325 u90 90) u91 91),Z1879,Z1879⟩,⟨(R Z2713 u120 120),Z5978,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4167 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z4950 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z5450 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z6495 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,(R Z4363 u91 91),Z625,Z625⟩,⟨Z1558,(R (R Z5074 u84 84) u90 90),Z1558,Z1558⟩,⟨Z2318,Z5588,Z2318,Z2318⟩,⟨Z3373,Z6832,Z3373,Z3373⟩⟩,⟨⟨Z797,Z4660,Z797,Z797⟩,⟨Z1753,(R Z5195 u90 90),Z1753,Z1753⟩,⟨(R u121 Z2541 121),(R (R Z5729 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z162,Z3873,(R Z7742 u28 28),Z162⟩,⟨Z1079,Z4862,Z1079,Z1079⟩,⟨Z1923,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1923,Z1923⟩,⟨Z2758,Z6058,Z2758,Z2758⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4242 u56 56) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1248 57),Z4977,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5481 u91 91),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6583,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z4440,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5100 u84 84) u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 Z2360 62),Z5630,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3445,Z6903,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z847 65),Z4714,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),Z5225,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2585,Z5764,Z2585,Z2585⟩,⟨Z3651,Z7398,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R Z7502 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4777,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1828,Z5271,Z1828,Z1828⟩,⟨Z2637,Z5826,Z2637,Z2637⟩⟩,⟨⟨Z261,Z4036,Z7825,Z261⟩,⟨Z1118,(R (R Z4906 u84 84) u91 91),Z1118,Z1118⟩,⟨Z1960,(R Z5390 u90 90),Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z6342,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z493,(R Z4288 u90 90),Z493,Z493⟩,⟨Z1461,Z5014,Z1461,Z1461⟩,⟨(R u74 Z2171 74),(R (R Z5518 u56 56) u120 120),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u127 Z3257 127),(R Z6754 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4527,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5140 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5667,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3515,(R Z6992 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z7578 u28 28),(R u1 Z36 1)⟩,⟨Z982,(R Z4801 u91 91),Z982,Z982⟩,⟨Z1854,(R (R Z5307 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2669,(R (R Z5857 u56 56) u120 120),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z309 7),Z4096,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z4930,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),(R Z5424 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),(R Z6410 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z578,(R Z4339 u91 91),Z578,Z578⟩,⟨(R Z1499 u125 125),(R (R Z5054 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2259 44),Z5562,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3325,Z6804,Z3325,Z3325⟩⟩,⟨⟨Z777,Z4582,Z777,Z777⟩,⟨Z1734,(R Z5173 u84 84),Z1734,Z1734⟩,⟨(R (R Z2502 u108 108) u110 110),Z5700,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3566,Z7227,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R Z7643 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,Z4824,Z1058,Z1058⟩,⟨Z1899,(R Z5330 u90 90),Z1899,Z1899⟩,⟨(R (R Z2718 u84 84) u120 120),Z5994,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4184 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z4956 u91 91),Z1203,Z1203⟩,⟨Z2032,(R Z5457 u91 91),Z2032,Z2032⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6510,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,Z4380,Z632,Z632⟩,⟨Z1581,(R (R Z5078 u84 84) u90 90),Z1581,Z1581⟩,⟨Z2334,Z5596,Z2334,Z2334⟩,⟨Z3382,(R Z6842 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z806 u72 72),Z4674,(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1757,(R Z5201 u90 90),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z5734,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7337,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z166,Z3877,(R Z7749 u28 28),Z166⟩,⟨Z1088,(R (R Z4880 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1928,(R Z5356 u90 90),Z1928,Z1928⟩,⟨(R Z2767 u125 125),Z6079,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4985,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6626,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4460 u56 56) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1637,(R Z5111 u84 84),Z1637,Z1637⟩,⟨(R u62 Z2367 62),Z5636,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3458,Z6919,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4724 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,Z5243,Z1797,Z1797⟩,⟨Z2596,Z5769,Z2596,Z2596⟩,⟨Z3675,(R Z7413 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,Z7510,(R u65 Z23 65)⟩,⟨Z940,Z4782,Z940,Z940⟩,⟨(R u44 Z1832 44),Z5285,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2645,Z5833,Z2645,Z2645⟩⟩,⟨⟨Z270,(R Z4060 u90 90),Z270,Z270⟩,⟨Z1125,(R Z4913 u84 84),Z1125,Z1125⟩,⟨Z1969,(R Z5395 u90 90),Z1969,Z1969⟩,⟨(R Z2851 u63 63),Z6359,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),Z5030,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2233 107),Z5530,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6780,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4543 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5146 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5681,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3524,(R Z6996 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R Z7589 u28 28),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R Z4806 u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1863,(R (R Z5314 u90 90) u91 91),Z1863,Z1863⟩,⟨Z2680,(R (R Z5866 u56 56) u120 120),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),Z4116,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z4937 u90 90) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z5429 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6430,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z586 74),(R Z4344 u91 91),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u126 Z1541 126),(R Z5061 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 (R Z2264 u43 43) 44),(R (R Z5569 u56 56) u120 120),(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3341,Z6810,Z3341,Z3341⟩⟩,⟨⟨Z783,(R (R Z4638 u56 56) u120 120),Z783,Z783⟩,⟨Z1741,(R Z5178 u84 84),Z1741,Z1741⟩,⟨Z2507,Z5709,Z2507,Z2507⟩,⟨Z3572,(R Z7297 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7691 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,Z4842,Z1067,Z1067⟩,⟨Z1905,(R Z5336 u90 90),Z1905,Z1905⟩,⟨Z2740,Z6010,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z341 7),(R Z4196 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z4963 u56 56) u91 91) u120 120),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2055 u56 56),(R Z5462 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,Z4408,Z647,Z647⟩,⟨(R u127 Z1589 127),(R (R Z5086 u84 84) u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5609,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3388,(R Z6847 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z811,(R (R Z4684 u56 56) u120 120),Z811,Z811⟩,⟨Z1761,(R Z5210 u91 91),Z1761,Z1761⟩,⟨Z2560,(R (R Z5740 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3632,(R Z7353 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3918,(R Z7757 u28 28),(R Z191 u84 84)⟩,⟨(R Z1097 u30 30),Z4885,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,(R Z5363 u90 90),Z1937,Z1937⟩,⟨Z2772,Z6174,Z2772,Z2772⟩⟩,⟨⟨(R u74 Z470 74),(R Z4260 u90 90),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1363 u28 28),Z4991,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2115 121),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),Z6650,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u74 Z695 74),Z4488,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1644,(R Z5120 u84 84),Z1644,Z1644⟩,⟨Z2405,(R (R Z5644 u56 56) u120 120),Z2405,Z2405⟩,⟨Z3472,Z6923,Z3472,Z3472⟩⟩,⟨⟨Z875,Z4746,Z875,Z875⟩,⟨(R u107 Z1808 107),(R (R Z5255 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2607,Z5775,Z2607,Z2607⟩,⟨Z3691,(R Z7444 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35365 ok35365)
