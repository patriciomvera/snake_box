import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s29097 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 6124994649384040972300) (lf 90117)) (node (lf 1035923583015338118) (lf 1008922874092453972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1053936877919043628) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 123159530176596) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 85771235541020) (lf 8781559987581718446100) (lf 1155085)) (node (lf 3288719403) (lf 954848888546983964) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 1053962166686400564) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 134705744510984) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 981879286095626284) (lf 909828290805055524) (lf 10182981046450943836164)) (node (lf 11585104751532957909018) (lf 11543085096) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 126450683117622) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 134703731900490) (lf 3547567) (lf 3547567))) (node (node (lf 1302683) (lf 954865381221548043) (lf 999903583229689918) (lf 1302683)) (node (lf 1613893) (lf 94563100688428) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 13422395464) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244337) (lf 891795194289242120) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3539301) (lf 7453232280287582666764) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 9328951382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 136347495350324) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1053965465221333078) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 7453277321781414592534) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 10469408796) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509764628) (lf 1008908577555300406) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445854496202495295672) (lf 1044917585177280534) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1777815) (lf 109960491499572) (lf 972874287675736102) (lf 1777815)) (node (lf 12953559213) (lf 442408) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 981886979388571706) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 134704671522884) (lf 3244303) (lf 3244303))) (node (node (lf 15101075613) (lf 981890277923356683) (lf 127557845844072) (lf 15101075613)) (node (lf 116561454579844) (lf 837764093791649836) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563847118798886) (lf 1035937872303915080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211583) (lf 855775192826560520) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483200005) (lf 3473779) (lf 7453340366678639755276) (lf 2483200005)) (node (lf 1417261) (lf 123154631262304) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 109956934729780) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 126458467762266) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 9328558120) (lf 7453223280784909303834) (lf 1187857)) (node (lf 105564995944592) (lf 85768618475548) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709622493385) (lf 5771984950) (lf 123709622493385) (lf 123709622493385)) (node (lf 1941693) (lf 1044925281758674980) (lf 1941693) (lf 1941693))) (node (node (lf 120407194837147) (lf 425995) (lf 8560226090190170095654) (lf 120407194837147)) (node (lf 12819325087) (lf 5771984936) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 8265042170506912530496) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 127557845344360) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 1035937874786959432) (lf 8560226107782356140102) (lf 12013838499)) (node (lf 927851487757353094) (lf 900814490185564204) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266164902) (lf 128649974693964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 909823886718533640) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3441021) (lf 828753600833699860) (lf 1368199)) (node (lf 130304007577771) (lf 15435874315) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 136347495530548) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023603) (lf 16643981412) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 126453166161960) (lf 7453340374375221149722) (lf 5570207763)) (node (lf 1387172460461588500) (lf 1053928081826021404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 123151745466422) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105569) (lf 1103492970789290026) (lf 2105569) (lf 2105569))) (node (node (lf 10537361557) (lf 119852807667723) (lf 8191264189316566958122) (lf 10537361557)) (node (lf 4765294659) (lf 1053962166686400552) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 12885606464) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 747678904554258440) (lf 3408169) (lf 3408169))) (node (node (lf 94569074278532) (lf 6711509003) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532530700077023300) (lf 954857685714108460) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136355080093896) (lf 15435874380) (lf 136355080093896) (lf 136355080093896)) (node (lf 3293521) (lf 936856480001851400) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 7453160222693544607756) (lf 286731)) (node (lf 26940786663433) (lf 1035944471588290644) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 9150638997438796218412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458493610) (lf 14227898452) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81000834017446539126980612) (lf 900805696441352220) (lf 6272586621870053474326) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1053928081825529884) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1053965465221333044) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 1103473177566429196) (lf 2023655) (lf 2023655))) (node (node (lf 14295474325) (lf 94567328940076) (lf 7453367401470543560740) (lf 14295474325)) (node (lf 105015911276715) (lf 116553870114856) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869853) (lf 15435874358) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 14497022075) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 102261292744715) (lf 118760410644548) (lf 10671579287)) (node (lf 46734412161093) (lf 1008900880973856812) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 116561655005256) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424565) (lf 747682203089190920) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3309929) (lf 7231889365801174908940) (lf 1597579)) (node (lf 102816082665643) (lf 1138774) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947140) (lf 102261292744756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648378493358686254) (lf 128649974808662) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433745) (lf 85768618082315) (lf 909828289865531414) (lf 1433745)) (node (lf 8781505959783715651750) (lf 981870486713974812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 105558888153142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007725) (lf 1103473179177041956) (lf 1007725) (lf 1007725))) (node (node (lf 14564139157) (lf 116557292929076) (lf 909828290939273254) (lf 14564139157)) (node (lf 35738356244535) (lf 954865381221548072) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001999) (lf 12482871354) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 134704671539270) (lf 3195157) (lf 3195157))) (node (node (lf 15101075601) (lf 12886007872) (lf 7453376422963449479230) (lf 15101075601)) (node (lf 56629748359235) (lf 7822284272944942678060) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643271) (lf 126457259802696) (lf 128108608643271) (lf 128108608643271)) (node (lf 3350935) (lf 936839987327189000) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 7453376395475658784780) (lf 11074117765)) (node (lf 59926403964965) (lf 15033171979) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966989007) (lf 1035937872303685684) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 136354072559706) (lf 1007699) (lf 1007699))) (node (node (lf 3288473609) (lf 5100601355) (lf 6494019610548032061466) (lf 3288473609)) (node (lf 3557187603) (lf 954848889621086236) (lf 3557187603) (lf 3557187603)) (node (lf 14564368585) (lf 126450682921014) (lf 14564368585) (lf 14564368585)) (node (lf 17248936127) (lf 101166210834470) (lf 17248936127) (lf 17248936127))) (node (node (lf 120409073901723) (lf 136347495333899) (lf 972874287944171562) (lf 120409073901723)) (node (lf 21475369022) (lf 622632) (lf 21475369022) (lf 21475369022)) (node (lf 193520556802128) (lf 981890277923455040) (lf 193520556802128) (lf 193520556802128)) (node (lf 3440925) (lf 1071984262918291560) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 116557292929100) (lf 1071975472529522768) (lf 15235080355)) (node (lf 1035941177349128326) (lf 9150485875051465343020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 119853479051340) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408201) (lf 1071953475719790600) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 7674638249566820237332) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 15704580202) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329751240) (lf 116554944118836) (lf 123159329751240) (lf 123159329751240)) (node (lf 1108019663920054450) (lf 134701181263908) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013707411) (lf 1138728) (lf 8560199061995336056858) (lf 12013707411)) (node (lf 11437260579116744491030) (lf 9150638988642703196188) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357895706) (lf 704566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248821441) (lf 134702523875376) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312397) (lf 126452897726518) (lf 118759605272624) (lf 10537312397)) (node (lf 6644359235) (lf 1053965465221333032) (lf 6644359235) (lf 6644359235)) (node (lf 7181459523) (lf 123158187999296) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 882786895388639240) (lf 3195179) (lf 3195179))) (node (node (lf 94569074278532) (lf 128649974611979) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013063) (lf 1008900880974135340) (lf 119311039013063) (lf 119311039013063)) (node (lf 16644907208) (lf 981901273039814740) (lf 16644907208) (lf 16644907208)) (node (lf 3424597) (lf 118760543928328) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 6493947545257412608012) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 14227767307) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982089117834) (lf 5100716084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742821) (lf 9150639019429028773972) (lf 7315742821) (lf 7315742821))) (node (node (lf 702640716170477700) (lf 85767007469579) (lf 7305649325995941199894) (lf 702640716170477700)) (node (lf 7449468967) (lf 774704904525938716) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 819252) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 909804098797781004) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 9060139060) (lf 972891879727824932) (lf 1237015)) (node (lf 855787295844221098) (lf 426024) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241820749) (lf 16643981366) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 909831586185822270) (lf 3178765) (lf 3178765))) (node (node (lf 1302685) (lf 12483387450) (lf 118760544862278) (lf 1302685)) (node (lf 55531042021381) (lf 94563100704812) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304034852) (lf 981894676641169480) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359031) (lf 118757590777864) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7674638245168773726220) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 119853479051275) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 105558217064500) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 16643981398) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695883) (lf 1053928084040663068) (lf 7453340372176197894166) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 1116978477548355612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 1116998268757737526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105589) (lf 1103489671851704356) (lf 2105589) (lf 2105589))) (node (node (lf 32437673631771) (lf 119852807651335) (lf 1044936279760633894) (lf 32437673631771)) (node (lf 34638576148511) (lf 105558888153128) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913148743045081579550) (lf 12482953274) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211543) (lf 1103512763877933126) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 109960223178824) (lf 972886384317087812) (lf 2885984291)) (node (lf 56630151012419) (lf 864785693166534700) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805324288199) (lf 981901273039798348) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473729) (lf 792726996127137800) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 8191264172823892541452) (lf 13221798021)) (node (lf 59926672416781) (lf 126453166162020) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714443) (lf 116553870311476) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 126458870415456) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 9060401192) (lf 7305676349792728727578) (lf 11879456909)) (node (lf 12550824099) (lf 981870487385358364) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 116554004594742) (lf 16711950553) (lf 16711950553)) (node (lf 16577716415) (lf 1103496269055787046) (lf 16577716415) (lf 16577716415))) (node (node (lf 8043618171440365453450) (lf 109960223064118) (lf 1044936280029069354) (lf 8043618171440365453450)) (node (lf 12953575609) (lf 1008922871206674472) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 12885524544) (lf 15101321433) (lf 15101321433)) (node (lf 3359011) (lf 891789696731021320) (lf 3359011) (lf 3359011))) (node (node (lf 1351717) (lf 9328836684) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1008900880974053420) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 123152013983820) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244363) (lf 114361557975048) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106507) (lf 85770966990876) (lf 7305793440084505690132) (lf 106507)) (node (lf 130303739076749) (lf 16644104312) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 119852807929908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958517) (lf 134701180551176) (lf 958517) (lf 958517))) (node (node (lf 12013756563) (lf 900814492802809900) (lf 972868789983297572) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 864785690750451752) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066955) (lf 1053962166686400566) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 1103496269726875696) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 136348502523958) (lf 972885283463266352) (lf 1302559)) (node (lf 13624713411) (lf 819240) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 128655746220096) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 118757188075528) (lf 3326251) (lf 3326251))) (node (node (lf 56628540203047) (lf 1138764) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035269) (lf 1116987273641639980) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261609034) (lf 1117009263874195540) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359063) (lf 1071967769371164680) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 7010501415318493364236) (lf 1335429)) (node (lf 10920940888539839889416) (lf 119856096297046) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8634058124478159274122) (lf 123151745204276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 1035947767908483158) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 85770967367708) (lf 7453232285785140805654) (lf 253969)) (node (lf 12819243183) (lf 954848888547082268) (lf 12819243183) (lf 12819243183)) (node (lf 51132995510293) (lf 1117021358502264884) (lf 51132995510293) (lf 51132995510293)) (node (lf 136904835801273) (lf 1103509461987557396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777031044682629126) (lf 105562176487476) (lf 972870989140803622) (lf 10256777031044682629126)) (node (lf 855786745484361882) (lf 5771804712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853205) (lf 900822185156345914) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 1103509464806129726) (lf 3293453) (lf 3293453))) (node (node (lf 1286289) (lf 954868679756480523) (lf 936859785516154954) (lf 1286289)) (node (lf 116561655931074) (lf 94564711317548) (lf 116561655931074) (lf 116561655931074)) (node (lf 57731273252903) (lf 8486511190180933402696) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 118758261948424) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 936849886958714892) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 14630469643) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 12885426228) (lf 7449747535) (lf 7449747535)) (node (lf 1007733) (lf 9150593986731289870426) (lf 1007733) (lf 1007733))) (node (node (lf 1433759) (lf 1116978478555529244) (lf 7674755344256643710998) (lf 1433759)) (node (lf 864788446912544912) (lf 105563585773596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 109957874253878) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 909817292937314340) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 6711312395) (lf 972886382303821862) (lf 85231410240267290920763402)) (node (lf 12953575611) (lf 954873077803057192) (lf 12953575611) (lf 12953575611)) (node (lf 15101321375) (lf 1053944574500438074) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 1044949471014486096) (lf 3326231) (lf 3326231))) (node (node (lf 6644097059) (lf 1008916277022687304) (lf 8560226106682844512324) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 7822320301741961707564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1053958868151468108) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457347) (lf 999892582073188360) (lf 3457347) (lf 3457347)))) (node (node (node (lf 188423) (lf 3219847) (lf 7453160227091591118868) (lf 188423)) (node (lf 11068532857727317475340) (lf 819211) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 6711509044) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 136354475212896) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 123151745089547) (lf 7453277323980437848090) (lf 14027202705)) (node (lf 1387137825643986964) (lf 9150566931048665137180) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52233044189259) (lf 1053958868151468086) (lf 52233044189259) (lf 52233044189259)) (node (lf 140753998954686) (lf 1044926381270302758) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1279072873654468628) (lf 9060401206) (lf 7453376411968333201450) (lf 1279072873654468628)) (node (lf 12953526449) (lf 1117009263874179112) (lf 12953526449) (lf 12953526449)) (node (lf 15101272273) (lf 954868680830386240) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 999876089398525960) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 123154362794060) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874309) (lf 1116987273641558060) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 128649974808652) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490125) (lf 891817184522125320) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155211) (lf 85765396856843) (lf 8191246162823429537812) (lf 1155211)) (node (lf 8707709976289488486540) (lf 85765396955164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 704564) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 134703328296968) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 954857684640038923) (lf 828759099465662500) (lf 29139004465171)) (node (lf 1531963) (lf 981879282806915112) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 1035951066443415606) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3318163) (lf 1103512762401538096) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 900822189115768890) (lf 972891880533131312) (lf 4228112407)) (node (lf 14161600707) (lf 1117021358502264872) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 1008916274136842312) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506477) (lf 765694402843820040) (lf 3506477) (lf 3506477))) (node (node (lf 95668720124038) (lf 116557561380948) (lf 95668720124038) (lf 95668720124038)) (node (lf 1044949476249747652) (lf 9150566939844758159404) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407546245291) (lf 8634058127770183745620) (lf 131407546245291) (lf 131407546245291)) (node (lf 3391835) (lf 127557845188616) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 6272568601973985820684) (lf 155653)) (node (lf 26940786663461) (lf 116557293060180) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 11543543852) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 9150593983432754987092) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217805837) (lf 837755296490422283) (lf 972891878654083092) (lf 42334217805837)) (node (lf 3288719399) (lf 981870486713860124) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 14630469684) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 134706147213320) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 1008900880973791239) (lf 936849888569327652) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 1116987273641295912) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 128649974808630) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 111063023444042) (lf 3383707) (lf 3383707))) (node (node (lf 1302679) (lf 102263641784378) (lf 1044939579503476798) (lf 1302679)) (node (lf 46734412128323) (lf 954857684640104492) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930430971941) (lf 1117002666804346952) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309873) (lf 909809593067159560) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3359079) (lf 972868788372684812) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 126452897726550) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51132727140421) (lf 102259682132020) (lf 51132727140421) (lf 51132727140421)) (node (lf 61030076833839) (lf 15033172054) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 1008892084880637963) (lf 855785094336987158) (lf 1187979)) (node (lf 12819226791) (lf 85767007682588) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785989) (lf 102261292744758) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007723) (lf 765696606900404250) (lf 1007723) (lf 1007723))) (node (node (lf 14564139159) (lf 9060319284) (lf 855785095410728998) (lf 14564139159)) (node (lf 12953559197) (lf 136347495350312) (lf 12953559197) (lf 12953559197)) (node (lf 1008927827197329564) (lf 1008908577555447866) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260687) (lf 1103509465208782916) (lf 3260687) (lf 3260687))) (node (node (lf 1581201) (lf 1008911876090232843) (lf 1044957171689521246) (lf 1581201)) (node (lf 116561655931012) (lf 8633913990591875072044) (lf 116561655931012) (lf 116561655931012)) (node (lf 108203214755541699262988326) (lf 1053952271081832520) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244351) (lf 882796790993436680) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 7453367388276404027404) (lf 4630683653)) (node (lf 26941055131685) (lf 1053965465221333003) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 981894675969933364) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 9150621008329054142554) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 3624206347) (lf 6272640667264605274138) (lf 1140957193)) (node (lf 1466419) (lf 1035913683047907356) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 119852807847990) (lf 136904298930389) (lf 136904298930389)) (node (lf 1810621) (lf 1103512761596231716) (lf 1810621) (lf 1810621))) (node (node (lf 102814874558611) (lf 1138740) (lf 999917875672891430) (lf 102814874558611)) (node (lf 864796144299262110) (lf 123151745384488) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457348688) (lf 109964048269376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326235) (lf 134706148081774) (lf 3326235) (lf 3326235))) (node (node (lf 15235063971) (lf 13422878792) (lf 1044953874094161990) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 8486403088396713525292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 704588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 936845484885409800) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3473789) (lf 7453232284685629177876) (lf 1630343)) (node (lf 95119232770189) (lf 15436177510) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 116554004594740) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 128658296356966) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 327687) (lf 7453376403172240179226) (lf 1812127763)) (node (lf 30239992635415) (lf 10469802012) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 6711590966) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105537) (lf 909820591472197674) (lf 2105537) (lf 2105537))) (node (node (lf 10537361549) (lf 123151745204235) (lf 8781559999676346351658) (lf 10537361549)) (node (lf 5033730115) (lf 14630469672) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1116998268757917760) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 765693303332175880) (lf 3457321) (lf 3457321))) (node (node (lf 11544076450) (lf 9328951372) (lf 11544076450) (lf 11544076450)) (node (lf 114912455614661) (lf 8486457131592242069548) (lf 114912455614661) (lf 114912455614661)) (node (lf 16644907238) (lf 15704342604) (lf 16644907238) (lf 16644907238)) (node (lf 3342673) (lf 118760409694216) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 972859992279531532) (lf 286739)) (node (lf 57727649128487) (lf 1053958868151468043) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416439491) (lf 136350985551916) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062978719843958954) (lf 1117009263874310228) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293082253) (lf 900805692213133323) (lf 828747003898052630) (lf 95118293082253)) (node (lf 4228243499) (lf 10469310492) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 15033172020) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 765688910721662988) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 1053936880133685292) (lf 972885282657959972) (lf 14295408773)) (node (lf 105015911276699) (lf 119852807651368) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 1117019159478976566) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 134705745166440) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 1035930177937129530) (lf 999906881764573252) (lf 12819095707)) (node (lf 55530505183301) (lf 1053936877918650412) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 9150539933640156676168) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 765696601867108360) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3359083) (lf 7453250294686092181516) (lf 1335443)) (node (lf 129204361732267) (lf 136348502523990) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344237589254090412032012) (lf 1053944574500094004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943847) (lf 819286) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695889) (lf 85771235917852) (lf 936849887629803542) (lf 1695889)) (node (lf 1450033) (lf 1008892084880850972) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1008911876090232886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007709) (lf 1103478676735262756) (lf 1007709) (lf 1007709))) (node (node (lf 1777849) (lf 116553870114827) (lf 936849888703545382) (lf 1777849)) (node (lf 35738356211759) (lf 102261292744744) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690001951) (lf 8265096210403906191418) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 118760544362566) (lf 3227925) (lf 3227925))) (node (node (lf 1008911880251736208) (lf 12885426187) (lf 7674755366246876266558) (lf 1008911880251736208)) (node (lf 56630151028807) (lf 864785692227010604) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726957799) (lf 128656283091016) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375425) (lf 118758396182536) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 972886380558991372) (lf 13221601413)) (node (lf 59926403964941) (lf 15033524320) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040730831) (lf 1053952271081603124) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 1035951066443448416) (lf 1007667) (lf 1007667))) (node (node (lf 5435957257) (lf 9328754728) (lf 828755800259641370) (lf 5435957257)) (node (lf 3959873587) (lf 8486457122796149047324) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 128649974612022) (lf 16711885013) (lf 16711885013)) (node (lf 17248805055) (lf 1103489671985922086) (lf 17248805055) (lf 17248805055))) (node (node (lf 120409073868947) (lf 102263641554998) (lf 909828291207708714) (lf 120409073868947)) (node (lf 21475369008) (lf 136347495530536) (lf 21475369008) (lf 21475369008)) (node (lf 123710025212113) (lf 1008911876090331200) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490077) (lf 675616911396012040) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 116553870311435) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 954857684640301100) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 1053962166686400588) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457353) (lf 107764488110088) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205152082650513412) (lf 9060139019) (lf 909828289731313684) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 15704342539) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 1053958868151468084) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 16443179131) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 136348502523944) (lf 6272640672762163413028) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 136349911810076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 136347495612470) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 1103486374122078256) (lf 3162371) (lf 3162371))) (node (node (lf 12684861581) (lf 1105974) (lf 999900284157935664) (lf 12684861581)) (node (lf 6644392003) (lf 15033172008) (lf 6644392003) (lf 6644392003)) (node (lf 7181459491) (lf 1035933474257403968) (lf 7181459491) (lf 7181459491)) (node (lf 3244331) (lf 891794094777597960) (lf 3244331) (lf 3244331))) (node (node (lf 11544076420) (lf 128652189450316) (lf 11544076420) (lf 11544076420)) (node (lf 128107132035271) (lf 94564711579692) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 1008922871206690900) (lf 1925227) (lf 1925227)) (node (lf 3473749) (lf 1044943972181000200) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 828747003226963980) (lf 1106053)) (node (lf 57727112224777) (lf 14228217940) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 116553870131252) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742797) (lf 136353669906516) (lf 7315742797) (lf 7315742797))) (node (node (lf 774698310208405636) (lf 85771235721244) (lf 7453223278585886048278) (lf 774698310208405636)) (node (lf 7449600047) (lf 8633850931400998748188) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 136347495727156) (lf 1744981) (lf 1744981)) (node (lf 206716307144808) (lf 1103509461450686476) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 47832446984211) (lf 3624304651) (lf 8560226089090658467876) (lf 47832446984211)) (node (lf 855787295844221082) (lf 136347495333928) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820701) (lf 864793388137316410) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 1103492972131467326) (lf 3195149) (lf 3195149))) (node (node (lf 15100797085) (lf 1116994971229945914) (lf 999907981276201030) (lf 15100797085)) (node (lf 97926681079912863791333380) (lf 954857684640120876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8634058121173113978952) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 101166075904008) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3285391) (lf 972874285930905612) (lf 872488965)) (node (lf 129205167055019) (lf 1035947770123173978) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 954868679756480564) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 1008926170010091610) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302663) (lf 10470088732) (lf 7674728322658879438870) (lf 1302663)) (node (lf 11215841098488869093392) (lf 864776895462899740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641470535) (lf 109956263641142) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105581) (lf 1103490771363348516) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 119852807651339) (lf 1071957877524906022) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 105559827677224) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 8265123232001670463546) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 1103509465611436106) (lf 3227927) (lf 3227927))) (node (node (lf 6644080675) (lf 109960491614280) (lf 8560181070686570725444) (lf 6644080675)) (node (lf 56630687883331) (lf 8633941012189639344172) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 1008922871206674508) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506497) (lf 891806189405683720) (lf 3506497) (lf 3506497)))) (node (node (node (lf 882795696851353733) (lf 3506553) (lf 8781559983183671934988) (lf 882795696851353733)) (node (lf 59926403915789) (lf 128649974808587) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 5771984948) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 9150621011627589025888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 5771689995) (lf 7453250302382673575962) (lf 14026940557)) (node (lf 12550824083) (lf 8486484144393913319452) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 981901273039798326) (lf 16711885001) (lf 16711885001)) (node (lf 16040845503) (lf 134704671277094) (lf 16040845503) (lf 16040845503))) (node (node (lf 8043618172539877081226) (lf 5100716043) (lf 7453340383171314171946) (lf 8043618172539877081226)) (node (lf 12953575601) (lf 116554944118824) (lf 12953575601) (lf 12953575601)) (node (lf 141302345490641) (lf 954868679890862144) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 909804095508938760) (lf 3227941) (lf 3227941))) (node (node (lf 55528894275619) (lf 119855827861580) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874311) (lf 94564711497772) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 1053965465221333068) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342667) (lf 14497021960) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 85764591550475) (lf 7674728321559367811092) (lf 221195)) (node (lf 6936768500368374268044) (lf 16643981323) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123159329702032) (lf 123151745466420) (lf 123159329702032) (lf 123159329702032)) (node (lf 2040053) (lf 134701314785288) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 94563100622859) (lf 7010528450110397169700) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 94563100622888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066907) (lf 14630469686) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 134704671359024) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 136348770959414) (lf 7453376415266868084784) (lf 2080595991)) (node (lf 14161584323) (lf 136347495727144) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 9150639008433912496192) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 999880487445102600) (lf 3375405) (lf 3375405))) (node (node (lf 88858040197222780681601030) (lf 136348770959436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906181) (lf 8265123224305089069100) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261609002) (lf 8265123246295321624660) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424599) (lf 118761215098888) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 972867688861040652) (lf 1597573)) (node (lf 1400875) (lf 123154362794070) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 6711328820) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 1053962166686400598) (lf 7315497005) (lf 7315497005))) (node (node (lf 385041) (lf 85767678558219) (lf 8560036930209727168534) (lf 385041)) (node (lf 16040468655) (lf 1008892084880834588) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879364) (lf 16643981364) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445854497302812360920) (lf 134702523662358) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86871553228934) (lf 105557411659787) (lf 828759099599880230) (lf 86871553228934)) (node (lf 12953559227) (lf 6711328808) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 8265042167208377647162) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 1044939575409836094) (lf 3326221) (lf 3326221))) (node (node (lf 1581213) (lf 105562176667712) (lf 118761215950928) (lf 1581213)) (node (lf 954873085387358340) (lf 1053936877918666796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 56631493189671) (lf 8634085142770878251080) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440955) (lf 765703198936973320) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 118759604977676) (lf 1409392645)) (node (lf 8633913991695816810634) (lf 14630871130) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 1116998268757737524) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 1035947767908565082) (lf 958563) (lf 958563))) (node (node (lf 1695903) (lf 94567328481320) (lf 972891878788300822) (lf 1695903)) (node (lf 105564995961004) (lf 8486403079600620503068) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672326) (lf 1053952271081603126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007261) (lf 1103496268921569316) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 9328951348) (lf 972888581327110182) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 109957874253864) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 12483067962) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 1103512764549021776) (lf 3162395) (lf 3162395))) (node (node (lf 87650737709102135901454371) (lf 109957874253831) (lf 1044953873959944260) (lf 87650737709102135901454371)) (node (lf 98531217821735768226848774) (lf 900814489246040108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 14227767372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 1071950177184858120) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3375485) (lf 7453178241490100633620) (lf 319495)) (node (lf 11068532859376786243596) (lf 1138788) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 126450682921012) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 15435874404) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 9060515880) (lf 909828290133966874) (lf 1543675923)) (node (lf 1387172460461703204) (lf 1008892085149630492) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133398278219) (lf 14227767350) (lf 51133398278219) (lf 51133398278219)) (node (lf 140753462083774) (lf 1103478677137915946) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1279072873654468620) (lf 5771804683) (lf 972886382572257322) (lf 1279072873654468620)) (node (lf 17248559281) (lf 704552) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 8634031095177303195712) (lf 17248821457) (lf 17248821457)) (node (lf 3260711) (lf 1071933684510195720) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 123151745384459) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 954857684774584364) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 819276) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178833) (lf 909831583300042760) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1269899) (lf 85771235524636) (lf 7674755343157132083220) (lf 1269899)) (node (lf 8707709974640019669132) (lf 85765531172892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933443) (lf 136347495612468) (lf 5704933443) (lf 5704933443)) (node (lf 8121147479) (lf 134703462531080) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 954857688331354156) (lf 7010555471708161441828) (lf 46732801187861)) (node (lf 34638576050203) (lf 1008900880973791272) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 1053965465221333046) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326211) (lf 134703329247300) (lf 3326211) (lf 3326211))) (node (node (lf 6375596055) (lf 900822184887795723) (lf 891817192172601406) (lf 6375596055)) (node (lf 15235342531) (lf 16643981352) (lf 15235342531) (lf 15235342531)) (node (lf 59930162520133) (lf 109957874286664) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522861) (lf 792716001010696200) (lf 3522861) (lf 3522861))) (node (node (lf 1035923583015338118) (lf 981901276059746388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296258756) (lf 1008900881242652716) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900334283) (lf 119860995244116) (lf 130307900334283) (lf 130307900334283)) (node (lf 3440987) (lf 130856380121096) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 828744804203675660) (lf 286725)) (node (lf 22542605918217) (lf 116554944118795) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1116987273641754668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690250) (lf 1035944469373681748) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 80999653353768227677749252) (lf 864776899422322716) (lf 8191291198819703324692) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1008892084880736284) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 1117012562409111604) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 1103472078054785036) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670547) (lf 1008900880973791243) (lf 1044936279626416164) (lf 117108525670547)) (node (lf 105016045559987) (lf 3624304680) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241869909) (lf 819254) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 134704134553680) (lf 3178761) (lf 3178761))) (node (node (lf 1564831) (lf 981886982408585274) (lf 891820490707484740) (lf 1564831)) (node (lf 55530505150531) (lf 94563771777068) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 954873078876897352) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 936831191234035720) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3408231) (lf 828755799320117260) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 126453166162006) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 954865381221548084) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 1117015860944044118) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 1008892087766876188) (lf 882806692101259286) (lf 1187975)) (node (lf 16040452263) (lf 954848888547098652) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 105558217064502) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 134702523695130) (lf 1007707) (lf 1007707))) (node (node (lf 1515669) (lf 5100699659) (lf 882806693175001126) (lf 1515669)) (node (lf 12684992669) (lf 864793387331960872) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1035930175722324026) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1103512763743715396) (lf 3293455) (lf 3293455))) (node (node (lf 1843345) (lf 1008911878976176192) (lf 1071984267011932264) (lf 1843345)) (node (lf 1630279) (lf 7379562415175108132908) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 13422592072) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277119) (lf 891803990382395400) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3539315) (lf 7674728317161321299980) (lf 4630814725)) (node (lf 26941055131661) (lf 1053965467436007520) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1008916274136809524) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 128657491050586) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 9328574504) (lf 828753601236353050) (lf 3288473613)) (node (lf 3691421747) (lf 1053928081825824796) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 123151745384502) (lf 15101272277) (lf 15101272277)) (node (lf 1153055660864929980) (lf 1103478676869480486) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 120407060603027) (lf 136347495333895) (lf 1044953871946678310) (lf 120407060603027)) (node (lf 1581121) (lf 6711509032) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 954868679756578880) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375389) (lf 1103509466953613406) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 13422911560) (lf 999917878491463760) (lf 11476983971)) (node (lf 1035937878814244998) (lf 8633977040986658373676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 136347495612492) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 118759067353096) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 7674593213570546450452) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 1117019160485757030) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396576851988690042896) (lf 981901273039798324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 136354877866086) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1105960) (lf 7674755346455666966554) (lf 10134659219)) (node (lf 34638307581975) (lf 126454307012636) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 126450683002934) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018081) (lf 1103509463463952426) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 123154631229494) (lf 909828291610361904) (lf 103914386186381)) (node (lf 5570601027) (lf 1117012562409111592) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 8634058116775067467840) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 792714901499052040) (lf 3522857) (lf 3522857))) (node (node (lf 94569074278532) (lf 128649974611975) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125765) (lf 8634031084182186917932) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638249672) (lf 1117021358502264908) (lf 15638249672) (lf 15638249672)) (node (lf 3277139) (lf 1044942872669356040) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 6051225687487578062860) (lf 548883)) (node (lf 57727112241161) (lf 1053958870366240852) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 102258474139700) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 126458065109076) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293049477) (lf 900805696709787676) (lf 7453178242589612261398) (lf 95118293049477)) (node (lf 7449468971) (lf 1116978477548240924) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1117015860944044084) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 1103478675124649996) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525670533) (lf 11543085067) (lf 7453376408669798318116) (lf 117108525670533)) (node (lf 105015911211163) (lf 123151745187880) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 15704342582) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 127555697860712) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 12483354682) (lf 909835988728627270) (lf 14966579355)) (node (lf 55531042054213) (lf 11543150636) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 1053952271081717832) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506485) (lf 891797393312530440) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3391851) (lf 972870987395973132) (lf 1597587)) (node (lf 102815948431523) (lf 1008926169741606923) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 12482723892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407411994799) (lf 1117019159478976598) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302667) (lf 1035913685262712860) (lf 118759605059606) (lf 1302667)) (node (lf 26941189365801) (lf 85768618295324) (lf 26941189365801) (lf 26941189365801)) (node (lf 9002984002601856041108) (lf 105559827677238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 893021) (lf 134702523777060) (lf 893021) (lf 893021))) (node (node (lf 118759605059732) (lf 9060401204) (lf 118759605190694) (lf 118759605059732)) (node (lf 35738356211743) (lf 12482723880) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909938767) (lf 8634031091878768312378) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 1103509465343000646) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 954873081225707592) (lf 972891881472655422) (lf 1335331)) (node (lf 56630687899719) (lf 8043645201829859950636) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 9150639012831959007304) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408193) (lf 999890383049900040) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 7674755338759085572108) (lf 11074183301)) (node (lf 26941055082509) (lf 1117015862219309152) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 13422362676) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 1053965465221365856) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 116557292929064) (lf 7010528444612839030810) (lf 5436219409)) (node (lf 3691405347) (lf 8634031075386093895708) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930377) (lf 622646) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577847519) (lf 882796794684669990) (lf 16577847519) (lf 16577847519))) (node (node (lf 6862900449933387776138) (lf 102258474139659) (lf 936849888971980842) (lf 6862900449933387776138)) (node (lf 12953575613) (lf 116554004594728) (lf 12953575613) (lf 12953575613)) (node (lf 15101321437) (lf 105559827775552) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 747674506507681800) (lf 3522845) (lf 3522845))) (node (node (lf 15235113123) (lf 116557561364556) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 94563771973676) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 14630469708) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162443) (lf 108863999754248) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152083120300038) (lf 109960223064075) (lf 936849887495585812) (lf 9740205152083120300038)) (node (lf 130304007577741) (lf 15704612970) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912791167120) (lf 14227767348) (lf 114912791167120) (lf 114912791167120)) (node (lf 958565) (lf 134699569741832) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 94561490010123) (lf 828753601907441700) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 94561490010152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350219) (lf 1008926169741606966) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 1103489672657010736) (lf 3187075) (lf 3187075))) (node (node (lf 14832345229) (lf 442379) (lf 1044936280431722544) (lf 14832345229)) (node (lf 97322144410151951708749891) (lf 1117015860944044072) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 106993846205060452603936802) (lf 12885721152) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260715) (lf 909808493555515400) (lf 3260715) (lf 3260715))) (node (node (lf 56628540153895) (lf 1105996) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906183) (lf 1053936877918928940) (lf 128107668906183) (lf 128107668906183)) (node (lf 59930565173291) (lf 1053958868151484500) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490133) (lf 936859778536783880) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 7453178237092054122508) (lf 1138821)) (node (lf 57727649128457) (lf 1117009264881107028) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053962173398212746) (lf 5771804724) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742765) (lf 1008926169741606998) (lf 7315742765) (lf 7315742765))) (node (node (lf 774704907278172292) (lf 954848888546885643) (lf 828753600967917590) (lf 774704907278172292)) (node (lf 11879702699) (lf 864776894657495068) (lf 11879702699) (lf 11879702699)) (node (lf 51132995625029) (lf 15435874356) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456441) (lf 1044912087619141644) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447049751) (lf 9328574516) (lf 828755801064947750) (lf 47832447049751)) (node (lf 855787295844155546) (lf 105557411676200) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241755165) (lf 7822284280641524072506) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 909831586588475454) (lf 3244301) (lf 3244301))) (node (node (lf 1581215) (lf 900825487650652224) (lf 1044943977549987910) (lf 1581215)) (node (lf 117111478853827) (lf 94563771793452) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 119860189937736) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522871) (lf 891802890870751240) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 882806691430170636) (lf 1409359877)) (node (lf 129205167022243) (lf 1053962166686400523) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 105558888153140) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 8634085152666482901082) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 10469212171) (lf 7453376400973216923670) (lf 1433735)) (node (lf 106114751783085) (lf 8043645193033766928412) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470487) (lf 109956934729782) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105565) (lf 909817292534661156) (lf 2105565) (lf 2105565))) (node (node (lf 32437673615379) (lf 123154631229492) (lf 7453340380972290916390) (lf 32437673615379)) (node (lf 11732417495893935505438) (lf 12885426216) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321435) (lf 981886980059775034) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 1044946172479602762) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 981894678989979720) (lf 972888583340376132) (lf 2886000675)) (node (lf 56630687948871) (lf 105564659515436) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526599) (lf 116554944118860) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522881) (lf 909820588183601160) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3539321) (lf 972891878117212172) (lf 1105927)) (node (lf 11068262641749675245580) (lf 128652189450340) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 119852807847988) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 128657893703776) (lf 2023669) (lf 2023669))) (node (node (lf 1450129) (lf 119855827861544) (lf 7674611231267590848538) (lf 1450129)) (node (lf 102266595197074) (lf 8634058096983858167836) (lf 102266595197074) (lf 102266595197074)) (node (lf 1117015867454554312) (lf 1008922871206674486) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140753999085790) (lf 118758396878886) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1286173) (lf 116557292929078) (lf 7453367404769078444074) (lf 1286173)) (node (lf 17248559295) (lf 1053958868151468072) (lf 17248559295) (lf 17248559295)) (node (lf 15101321425) (lf 8043735284817523802176) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 936825693675814920) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 119852807847947) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 1053936877918847020) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738601) (lf 15033172044) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391821) (lf 122058139484168) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 85771235426332) (lf 7674737328758622568468) (lf 352267)) (node (lf 8707709976289488486564) (lf 16644137080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 6711590964) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 134701985955848) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 94567328743468) (lf 7453250307880231714852) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 954857684640038952) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 1117012562409111606) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 118759067967536) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 864793392096739386) (lf 972886382974910512) (lf 4228112411)) (node (lf 15235326147) (lf 15435874344) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 136352327729216) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 1071938082556772360) (lf 3391789) (lf 3391789))) (node (node (lf 88859811084653856798556166) (lf 116557292945492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668971721) (lf 8634058105779951190060) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288167125515646877738) (lf 981901273710936148) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490135) (lf 1044949469739221000) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 6272640659568023879692) (lf 1138823)) (node (lf 58827831877675) (lf 123154631229526) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 128649974431796) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 14630469718) (lf 15906726061) (lf 15906726061))) (node (node (lf 385035) (lf 85771235803164) (lf 7305676347593705472022) (lf 385035)) (node (lf 11745452199) (lf 85768618278940) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879316) (lf 102259682132022) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445854497302812360888) (lf 118757323137046) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237141) (lf 109960223064116) (lf 7453277330577507614758) (lf 1237141)) (node (lf 12685107373) (lf 126450682740776) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 109963645616186) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 1843357) (lf 105562445103168) (lf 999913478834339920) (lf 1843357)) (node (lf 109964384813188) (lf 11543167020) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808136231) (lf 123158724870216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 792724797103849480) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 999900281742016524) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 1117012563415990362) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 109956263641140) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 1053962166686482522) (lf 958547) (lf 958547))) (node (node (lf 1695919) (lf 9060122664) (lf 6272631660065350516762) (lf 1695919)) (node (lf 97318457409680) (lf 109961632350236) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856248672278) (lf 13422362678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007229) (lf 134704671260708) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897410068490) (lf 126452897726516) (lf 8191264187117543702566) (lf 85232590957989897410068490)) (node (lf 12953575583) (lf 13422362664) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 136351925076026) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 122060287205470) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 109957874253835) (lf 1071975471724216388) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 8043681230626878980140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8781695141208057757862) (lf 1117009263874179148) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 101166881308680) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3391869) (lf 7453223277486374420500) (lf 581639)) (node (lf 97318390292645) (lf 136348502524004) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388905489) (lf 128649974612020) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023651) (lf 15704342628) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 6711214091) (lf 936849887898239002) (lf 1812111379)) (node (lf 1387172460461703188) (lf 8634085118581622439964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398278171) (lf 1117009263874179126) (lf 51133398278171) (lf 51133398278171)) (node (lf 135255903944894) (lf 134702523826218) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10478164980977407000588) (lf 9328836662) (lf 7674755355251759988778) (lf 10478164980977407000588)) (node (lf 9445602264933595545776) (lf 136347495612456) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191888) (lf 116561118134336) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 675621309442588680) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275589) (lf 123154631229516) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 8043735273822407524396) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757367775272) (lf 136347495727180) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211601) (lf 118760006991880) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1400971) (lf 85770967105564) (lf 972888580119150612) (lf 1400971)) (node (lf 8707709976289488437388) (lf 864776894657396764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 1008926169741606964) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 134704133701640) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122309) (lf 94567328825388) (lf 7674638258362913259556) (lf 46732801122309)) (node (lf 32439015923739) (lf 1035922479140667432) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 15033172022) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 134703463465030) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 102259682131979) (lf 909831590682116158) (lf 6375858207)) (node (lf 14161633475) (lf 94561624293420) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520101) (lf 1035937872303718472) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178801) (lf 101165136265224) (lf 3178801) (lf 3178801))) (node (node (lf 126455045701766) (lf 981901273039798283) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044953874766045382) (lf 8634085127377715462188) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 130307900137643) (lf 9150566961834990714964) (lf 130307900137643) (lf 130307900137643)) (node (lf 3473755) (lf 828743704692031500) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 7305586270103599759372) (lf 548869)) (node (lf 57727112241189) (lf 116557561495636) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 128654404042796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690218) (lf 1053958868151599188) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000833945388945089052676) (lf 864776894657298443) (lf 8560226080294565445652) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 85768618180636) (lf 7449485359) (lf 7449485359)) (node (lf 102157552558725185994768402) (lf 123152013983796) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 738667312957390860) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 1008900883859898412) (lf 7453340379872779288612) (lf 10537312389)) (node (lf 103916399583387) (lf 105557411659816) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 136347495727158) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 16443441336) (lf 3211529) (lf 3211529))) (node (node (lf 1826975) (lf 981886979388424203) (lf 936856486981271620) (lf 1826975)) (node (lf 55531042021443) (lf 981879282806980652) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162274341) (lf 8634031099575349706824) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391797) (lf 118757322309640) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3457383) (lf 7010528436916257636364) (lf 1335435)) (node (lf 96218878664867) (lf 1106006) (lf 96218878664867) (lf 96218878664867)) (node (lf 51132727140365) (lf 981886979388424244) (lf 51132727140365) (lf 51132727140365)) (node (lf 1648378493627121710) (lf 126450683117654) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1302673) (lf 85770967482396) (lf 891813891356016662) (lf 1302673)) (node (lf 16040583343) (lf 85767678771228) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 954868679756480566) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007675) (lf 909811795379175450) (lf 1007675) (lf 1007675))) (node (node (lf 1777813) (lf 9328754740) (lf 891813892429758502) (lf 1777813)) (node (lf 1564735) (lf 102259682132008) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1053944574500241466) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 1103496271203270726) (lf 3178773) (lf 3178773))) (node (node (lf 1843393) (lf 105562176782400) (lf 7453367415764194721854) (lf 1843393)) (node (lf 43435608825923) (lf 864785691555921964) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407277777123) (lf 1117002666804543560) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309887) (lf 909818389160312840) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 972885281047347212) (lf 10000375941)) (node (lf 24741897609229) (lf 15033491552) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 109957874253876) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 9150639022727563657306) (lf 1007715) (lf 1007715))) (node (node (lf 5435957261) (lf 109960223064104) (lf 7453232287984164061210) (lf 5435957261)) (node (lf 3959857203) (lf 10469605404) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026697) (lf 6711509046) (lf 136903762026697) (lf 136903762026697)) (node (lf 17248936159) (lf 134702523793446) (lf 17248936159) (lf 17248936159))) (node (node (lf 120409073885339) (lf 136348502523956) (lf 7453277332776530870314) (lf 120409073885339)) (node (lf 175926223028272) (lf 128649974612008) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 105558888251456) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 1103512766159634536) (lf 3391773) (lf 3391773))) (node (node (lf 12013854883) (lf 1117002667811340360) (lf 1044953874765250640) (lf 12013854883)) (node (lf 1035941177416278150) (lf 109962706092076) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755045) (lf 1008926169741606988) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 999895880608120840) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 7453250299084138692628) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 1117019160754192486) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 1008922871206674484) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 136355146301546) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 327691) (lf 972888580521803802) (lf 10403094675)) (node (lf 65424633159703) (lf 128653330300956) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 128649974693942) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 1044928580293558314) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230797) (lf 9328951350) (lf 936849889374634032) (lf 121506572230797)) (node (lf 5033746499) (lf 123152013983784) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 8486511185782886891584) (lf 6913024067) (lf 6913024067)) (node (lf 3162411) (lf 101165002031112) (lf 3162411) (lf 3162411))) (node (node (lf 11074289796) (lf 128651921014860) (lf 11074289796) (lf 11074289796)) (node (lf 128106595147973) (lf 116559775957036) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 16643981388) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391829) (lf 936857579513495560) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 6272586616372495335436) (lf 548899)) (node (lf 26940786647049) (lf 14228185172) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 109955995058228) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941613) (lf 128657088397396) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 85770967285788) (lf 6272631657866327261206) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 774704901304713244) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 128649974808628) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 134702523580428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 11543863340) (lf 972886382169604132) (lf 954848892909928580)) (node (lf 102816351084699) (lf 6711312424) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1117021358502264886) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 134706147819630) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 12482723851) (lf 936857586492899398) (lf 14966841503)) (node (lf 55531042086981) (lf 1116987273641361452) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 13422477384) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 909811792090447880) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3441003) (lf 7453277316283856453644) (lf 1597603)) (node (lf 129204227498147) (lf 119855827943514) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939109294114897932) (lf 900825483422728244) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943823) (lf 1117021358502264918) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433739) (lf 1053928081825431563) (lf 1044936278686892054) (lf 1433739)) (node (lf 35737416605737) (lf 1053928081825644572) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 12885426230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711434936395595868) (lf 101166076616740) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1269787) (lf 5771788299) (lf 999900283486847014) (lf 1269787)) (node (lf 34638576148527) (lf 954868679756480552) (lf 34638576148527) (lf 34638576148527)) (node (lf 105784551419033653416149022) (lf 116560715481146) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 1044943973456347206) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 954873081494143048) (lf 7674737355146901635140) (lf 2617548835)) (node (lf 47834057990211) (lf 8265006130714777223212) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 136352864600136) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440961) (lf 1071947978161569800) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 972888579582279692) (lf 13221666949)) (node (lf 59926672416805) (lf 126452897726564) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 1117002666804314164) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 15033204832) (lf 811059) (lf 811059))) (node (node (lf 1187981) (lf 116553870016523) (lf 7231889373497756303386) (lf 1187981)) (node (lf 3691405331) (lf 116558702215196) (lf 3691405331) (lf 3691405331)) (node (lf 15101272265) (lf 136347495530550) (lf 15101272265) (lf 15101272265)) (node (lf 16577847487) (lf 1103490771497566246) (lf 16577847487) (lf 16577847487))) (node (node (lf 8043492070650799079562) (lf 105562176487478) (lf 999900283755282474) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 981901273039798312) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 1035933474257207360) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490079) (lf 792710503452475400) (lf 3490079) (lf 3490079))) (node (node (lf 8338730055520019054755) (lf 9060401228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 981879282807177260) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 1117012562409111628) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195211) (lf 111063023042568) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 1105931) (lf 7453340371076686266388) (lf 1138699)) (node (lf 103915460010125) (lf 1117021359509012586) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159329751184) (lf 1117009263874179124) (lf 123159329751184) (lf 123159329751184)) (node (lf 958549) (lf 82471626653704) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 94561624227851) (lf 7453232293481722200100) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 94561624227880) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350171) (lf 119853479051318) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 1103490772168654896) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 1138742) (lf 7453340386469849055280) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 128649974808616) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 126456722931776) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 936830091722391560) (lf 3309867) (lf 3309867))) (node (node (lf 56628540137507) (lf 622603) (lf 56628540137507) (lf 56628540137507)) (node (lf 119311039013061) (lf 11543429164) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076604459) (lf 14227783764) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 118760812396552) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 972862191302819852) (lf 1204357)) (node (lf 10920940892388331929636) (lf 119852807929867) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1053962173196812426) (lf 119852807667764) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315693645) (lf 119853479051350) (lf 7315693645) (lf 7315693645))) (node (node (lf 139275) (lf 954848892238331932) (lf 7305658333195195957270) (lf 139275)) (node (lf 11879702695) (lf 85767007666204) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 15704342580) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185273) (lf 134702523645972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256632915856606773254) (lf 102263641554996) (lf 7453250308979743342630) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 116553870131240) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305051) (lf 8043645209526441345082) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 118760007491646) (lf 3260685) (lf 3260685))) (node (node (lf 1843359) (lf 954868683179196480) (lf 1071965575314260038) (lf 1843359)) (node (lf 117111478853765) (lf 1008900880973873196) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 1008916274405441608) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 936838887815544840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 909828289194442764) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 1053962168901124186) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 105559827677236) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 123159932829786) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 10470121500) (lf 7674737329858134196246) (lf 1695879)) (node (lf 106114751766673) (lf 8265006121918684200988) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 1008916274136809526) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105533) (lf 1103492970386636836) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 9060515892) (lf 972885282792177702) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 109956263641128) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321423) (lf 123157785346106) (lf 15101321423) (lf 15101321423)) (node (lf 3293463) (lf 1103509466014089296) (lf 3293463) (lf 3293463))) (node (node (lf 3422871587) (lf 981894675969933323) (lf 972891881875308612) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 900814488574951468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 1035944469373550668) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 118758664650760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3187075) (lf 7231799298206673846292) (lf 73735)) (node (lf 11068532859376786292748) (lf 1106020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 123151745384500) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 9150639026026098540640) (lf 2007267) (lf 2007267))) (node (node (lf 1712273) (lf 123154362794024) (lf 8781415875692177211418) (lf 1712273)) (node (lf 29140480991253) (lf 119857237147676) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 116554944118838) (lf 1794139) (lf 1794139)) (node (lf 140753999085758) (lf 1103509463195516966) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 15944730714125) (lf 116553870131211) (lf 972885283060613162) (lf 15944730714125)) (node (lf 12953559217) (lf 14227767336) (lf 12953559217) (lf 12953559217)) (node (lf 15101305041) (lf 8265096213702441074752) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 118756651139080) (lf 3211559) (lf 3211559))) (node (node (lf 55528357437477) (lf 119856096297036) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 11543347244) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 1117015860944044108) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457357) (lf 127555697704968) (lf 3457357) (lf 3457357)))) (node (node (node (lf 614411) (lf 774704907143184412) (lf 972886381095862292) (lf 614411)) (node (lf 8707655931444491223180) (lf 774704900767809564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 128649974693940) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 16443179016) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 954857684640038919) (lf 972870989006585892) (lf 1220629)) (node (lf 16644571321) (lf 94563771711528) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867210) (lf 123152013983798) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293443) (lf 1103509463866605616) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 864793387331960843) (lf 972888581998198832) (lf 6375596059)) (node (lf 13624729795) (lf 15704342568) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 981894675969966152) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 747680004065902600) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 116554004594699) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 119858310889516) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407546245323) (lf 8486484175180238897236) (lf 131407546245323) (lf 131407546245323)) (node (lf 3359067) (lf 122060286967816) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 828753600296828940) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 9060515926) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710789) (lf 442420) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906717868) (lf 1117012562409111638) (lf 15906717868) (lf 15906717868))) (node (node (lf 647215) (lf 981870486713761803) (lf 7453250300183650320406) (lf 647215)) (node (lf 12819226795) (lf 1035913683047710748) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 954865381221548086) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445854497302812229816) (lf 1103509462121775126) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1515671) (lf 109955995041803) (lf 7674638259462424887334) (lf 1515671)) (node (lf 12685107357) (lf 128649974431784) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 102260353368122) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 1103496271069052996) (lf 3211535) (lf 3211535))) (node (node (lf 15100780689) (lf 981890280943468608) (lf 1044949475108126800) (lf 15100780689)) (node (lf 954873085387358340) (lf 1116987273641377836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798918) (lf 9150593976835685220424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 101166210138120) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 1044936278015803404) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 123152013983755) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 954873077803057204) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 14630551642) (lf 1007735) (lf 1007735))) (node (node (lf 7600842271574581133446) (lf 3489988619) (lf 6493992588950267789338) (lf 7600842271574581133446)) (node (lf 105564995960976) (lf 9150485866255372320796) (lf 105564995960976) (lf 105564995960976)) (node (lf 12618104419007622332438) (lf 116553870311478) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1941725) (lf 1103509463061299236) (lf 1941725) (lf 1941725))) (node (node (lf 102815008792731) (lf 1105972) (lf 972891879862042662) (lf 102815008792731)) (node (lf 12819325103) (lf 116553870311464) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926708908190) (lf 900825483691229248) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 134705745428584) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 1035937874518523976) (lf 972891882009526342) (lf 11476967587)) (node (lf 127007486189767) (lf 8265042159511796252716) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 123151745466444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 891809487940616200) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7674584206371291693076) (lf 1237127)) (node (lf 97318390292621) (lf 15436144742) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 622644) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 1117021358502264932) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 9328951336) (lf 999900282681540634) (lf 3422724115)) (node (lf 11363716796102272647188) (lf 123155772080156) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909905995) (lf 119852807929910) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 909820591069544490) (lf 2105593) (lf 2105593))) (node (node (lf 1279072873654419468) (lf 119855827861558) (lf 972888581595545642) (lf 1279072873654419468)) (node (lf 1597507) (lf 1008926169741606952) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1008911876090413120) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 693635708220506120) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 9060515916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 8265096202707324796972) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 1053968763756265548) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244369) (lf 891820483057057800) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1663115) (lf 85765531074571) (lf 8191264177221939052564) (lf 1663115)) (node (lf 1433647) (lf 85767007567900) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 119853479051316) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 16443441160) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 981879282806915083) (lf 972874287541518372) (lf 10182836931262867980292)) (node (lf 11585104751532957909034) (lf 1053936877918584872) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 1117015860944044086) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 111063023394890) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613777399830) (lf 954865384644313146) (lf 118760007991358) (lf 10551960982613777399830)) (node (lf 15235375299) (lf 864785690750517292) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 1053952271081635912) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211569) (lf 882787994900283400) (lf 3211569) (lf 3211569))) (node (node (lf 126455515504774) (lf 981901276328181844) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044953874766045380) (lf 123156845821996) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 131407411962059) (lf 8634085149367948017748) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490139) (lf 972858892767887372) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p29097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb948508f83213e402410480c905f606d4122877f0449498606b846c8f4f20143d34333851e016c0ba8333264e4982994c6b50d860d72993c759108e1e8a992d16504123f3a991d12926430b94854531f82f249a23e9c7a90fa54ade42b873a8ebb004495b875ca63b00b41d0531b83b2477a98cc1bd054a07e298bc183017d4a869508224a3c701f48f1531588a6170a391c72301414b7e02d92dea627036422380bea623112405f5279a4f20222987c29b057d1cb6419872ca61b0f54232530b8f7a1c12984c28924c11f3e42c87cea60f01f414a80bea60b01441ce527b814249ec08c441980fe1062981c061052e02fa980c3db08c54bfe05580bd05794bf60248094a5f70b9493452f98d06479a97bc03301111c960508725100a20d431452f581560afa979d29d0ed54bc6219805706ce0f541dc472181421c8494e8068a5df156423852ed814e02e415e52eba53a1f7a38ec71d014120f642f883d0ca54ba64238733259d4b9e02b8205006e0192199c2fb06651e0694e8780a5cb497c036528380ae00e41ee8066a4d3015c94188050eba07cc005800524d14a0e02b870d0e6e4a0a3d2c8330f494b8e1ac92e184ce0b0296fc0e302e601d417d82e502724b3c93e873ea4db0044050926d0ddd4b76402876e8f77211c3dd52db837e09e23e3c7a90f8d49e693c80a084c7012413192d9837e078296bc71f014149be17d80a124de04e296ad2b906954b4e02b80c3010a019c968d29d0e294b3e0718116843f0bec10f52cd8a0611fc29384e6a4b3018492c52c581724b12965c075043d4b26157834a8f33217c3cc52c790661db2962c0a7057d4b0e06a82bea5831f8c3d4871aa57f018c22383c186de0f0295ec76f100a1c6295dc07901a2099c94a52b9909a1eba95bc8050ded1a3e34792b58d5e212c42f885ca5671e2c3b1c8390ec51bfe37f87eca4b30a5c92c52b188e615123fcc85f0ff14abe93e876a909b213c42652ad8e4a02823f3c85f0fcd4a4e33882c705b91e5e0da929324c11c0e1a387030f2d4aae16382daa553171c8ef525d819e4972953c47923cd4a9622580bea48719c41639242a5470884950c0a124da1da23b3c8570ecd4a7e4238758a53b211c384529780b6082494b524385b6490c180529b90d21e5a20ac07f08294a6633882db24a61a3a3bfc7690efe0aca94bc03500c91c4e42c87128efb1df415951e78ca61abc8f3883a826f1c743b380a1026e089294ac049011d4a1603a805b036a4a14949c22125231d5c947c8590ed14a3602d9284a4f31c7442b87108df3031412682b28ddb1d543ae86ed0df21c143e29278a5171c840505279a4f201a2944c0a107721c843e0c8470f814a1e3aa9285836a07d2941c0650006045a940c7130eff21643bf527f80fe111405f46f58dea028293ec8470e6549ee39988470e411bd637a87228f071be43c15279800e0ee292ec07902d24972397c8570e5d49de0ec8b8ca4bf028492f8704a4eb0a8c0fcc06103f11cd641987408deb1bd439a8116812301e40485265a4ca1d52939c173022d49c642b87548e7b216439e47bd90ae1ef2937c73d24db216438f526b8e6a20cc3ad5269822e0194933c72f24cb215c382472990b21ca20f5c07d03d5498e37c875c905b217c41641eb853e08ea0f1c1e3003207aa930c1b503e50ac6158877d81421df492fc8570e394976023808ea4b701841519259837a07e292bc06306de0f1242dc01b005e07823cac85b0d5d054e03d81528e031c043ca5243a4861e5a0e4c1c7039219a292ac673098e177c34d42d981ee074416c46ff8dfe214a91ad2350f2d494e425878790be1e1a37ec84d0dfa1ebc1a3525185560d1a927c7db08c9493640786ff0f660d223d5d20900611c0e38187aa83cb01240f2524b86920bb4924c7ab0f2321a43c852478a8649163f3885f10151e263c483490dfa1eba921c8690f09490616e920b8d5e482c3c446918cd61a4291fc2c503da0baa41fc83f0ca51fa642787e88fef1fdc4348744a47b1a1436b523b809a079291cc7ff10221e7291bc8690fed48d643488488fe321a43f8523386260c541688238a463213c3c4522f839a0a8411c522d853e08da239c84d109e2032234c469015611ca915c6df0d3948a633784770935411e823824d22e1489e0e081bf062d489619c8312a3e70ddc8f952239bb6379c2e38de0a4433fcc1e98fe8a43f0acc3aa88570ef9487618e8316a437029c055853ea4330c84362521780c60f0290ac7c3242720cc39a52118b5216c4334520f816202dc018520d8d5e206c905c84f10c148260e081c30cd1481e031844d07814816031869b0d0e0f22901c4492403061c29f46a18dce1a828ffc0a5016606aa8fec6730d0a1a7a8fdc555089211c28fcc2bf017206aa8fbc0d506b20afa8fac6850d1217828f9c07f089a10422a9c55b0aae1b122a5c5530a961b128f8c44700c60f8c1b783c2a3df1abc1a3885d10be1eb28f6c5070d4a100c30991eb89ca47a635787f723cf21a442d51e58bf2478e150823aa3c3071411b51df8cd61a3c2c591dd9096206642f8818a3b71abc3bb883910c547663528507080613aa8ebc50309cd4756079814ea3a719ac33e8690a3a3122c2468030a39f1a9c165832905fd08060e2829d0401473628186a50a4e11fc27251cb83da085a346c66b0d19) (ReplayFast.packedGroup 6 0xd221b9c37506e619a28f2c1770e394786032926722e5475e02482710125419e067809090d31b7c8fe486785d61e443c2486581920a0412181b10eff1dfc11047538ea61daa42bc15710ad218e41d880f0a85218606b846a90bf497c399485d8fb220ea42cc12520cd215e06e83c88eb747543ad921322e5213e0389278908f033498646ed80ba1bb21e4c28b0791087e03a821e908b032c980484380e24b4a420c673240920fe06a91f89073018c989483780e24bda41ac289250920ce353924280d3015c034406580ae0192035c05700d5019e02b806680db015c03645f58d4617d22f9c6a30be517c635185f089d31a9427444e58d4a13922c6c66d0b19163e336858e827301cc09c41f380b607ca044c0710111088603a8220827701cc09d413d80e604f21dcc05d077102160388084880f01dc20343b780ba0eda1dec05d07790eee02e83ba83ef016c0fb41f580b607d208cc0590231045e02c8116880b01dc202408780e2021a16fc67105bd0b7633882dc85c319c417044a18cde128224fc66f093d1276337849c85b719c416d422580ea0892204c07708110bfe35382fe89d71a9427544e78d4a139a40dc6a523ad0c0e353830286031a9c18046938cd61a4a24dc66f0935164633685908b1319b42c4458b8cda162a40ac84f107d1fce42787f29023213c40d47d590be20523e6c85f0fa91dd642f87748e8f217c3a346f1908e1bc23a9c8470ea51cae423872a8e3b215c38e46eb90ae1baa3dbc8570f991ed63db87b48f3f1edc3cf478f8f6e1e3a3bdc7b70ef51d963db87648e9b1edc3a6417f902205fa407c811101d1ffe40887fe8feb20443fa47ed90221fb23ecc8110fb11d2e408874a86db20e41b64831907220c2413c839104d1f5e41c87d68f9720e43e5481d9072207237dc8690df506ee43481ba905721a4415482390d2208a3d4c7a9106d201e3d488068fc71ea43f14805900a20d2414c8051051121e41984868adb21642b646ef90b21bba357c8670d5d20ee43286ae902b217435747e590c61aba3dcc8610d5d194e42286528ea3210c329474f9082194a37dc83b0ca515b640a856c890f1f94243436d8f720db20ddc751037505fe3a7817e80231bec00846f78dee0042379c6f300211bc637880108ddf1bbc00846eb8dd600428eac05b261145ce071805924e545be33892aaa28f1a94966513d8d0e495289ac07d245d447603e922ca1df19cc91546a18ce61a8286cc0d723f5104603f8410812b01e404a409380f2024a209c07f0825105e03f841683fb01840fe41fb80c207ea0ffc06103fd08fe03e823e846f01f411b423980fa08e211dc07d0475428603e91e0847b01f411e469b8ce61a6a255c6750955426603e91e48787018c1e1411b80be046a047c079011d12c633a84b0895b19d425644a98cea12a2257c675095d1a76339869c8d3f19cc34f506380f647520a7c07b029d053603d814c82a301ec0a843c580c60f121e3c063078d1e861bb92068403018410047198dc21b12050c0a10e321dde08f917c8e131dac42387090e651dbe7b681571ea51c660508719023e459238cc0a10e321d623b4c57500611d6608f914a8eab1e2c3a0c8390eed1c6603a828501421c640da811f023a1d04423876b044a0bec86d47418e123f3c39dd06b0e67032494b47198142047c89443c980ea05d417d932f0271088e0ba805b05ca4b3a09bc5552405028638c80a1226a45bc87091531fb642c48be8223019206d4039820905060f2409b816920dd1c7e03c8241012504de07180c9036a01cc104828300b600d494b870510ae1bac3aa8137002207d4218835f076246a403183c087934cc403c824104864bf488343c180b60f041e487050b26215c94343c180ca01b401c83cb0782469a111c0e302e603240da80730506088c110876b108e1c2494b852d824a41ba111c0cf019201cc03c824104864974883906f00924a5c047870502aa215c39d813a81431c643ac911d222e3e9c863909900ea0bec0ba80e30e8204f409c815509ae032402b8075050a033c111876910b21c7c29680a1227a10c49008551227514b60648057050a14b2111c07500f2089411181b104824a54877452d8ed61da442388590e661c7c29681188e830bec03a82850e8220cc3b68225044606b40d8824103ca43ba3acc28f0eb24c8c172908d21423e0c84f807305f606d4112876b108e1c2406481250edd1e5e039815502d204e406e90588edf4a5c82c4759851e1d647c790d9211a0324104931e8eb30a3c03981750f4205d4147932b228d1c66999875926461e5c88e91171f4e431c810828500ea0bec0648033048a088c3b788050e3202140ab812520c51e5e172932721191d669998797266601cc0ba8759223a445c7d3909920420a1417d8057048a088c974876a8eb305d4039805b051e4cd47e09147214240bc17d81b501c6030c01982250ed61da442388590de21d6438f801103ee02841af83b10b2610c48b9933780c60f2299ac28f02ea01cc99a87a185f606d4112876910b21e8419b5335851e05d4995d09f1f6a0824995452d8a5a0282999d13522de43848a98fdb20820a0c03981b50412032412293318efe08823cbd0c71f1e436480a90d300b60a3c1048071048a1e5a997d2c704494cb618e8314a657032493452c7a58e1d02993c073051e)) (q (ReplayFast.packedGroup 6 0x16c00583ab044a1a9c17d82fd1e22410401980650e0a1c1c938871d0e261ca48ea928d0d020db408e906e86db4adc1b643ab851201d402d876b251e4a7494f92d700ca01b49468431007200cc1e583ab0b26410c38f90488017028489d855b05ce002c144875300be0a240da807500b6497483780dd006a019438292710e3a1bac946843106be0ec41e091a880170a240da807500b60bec005822502aa1dac94792bb253a4a7c96b92e700ca01b4946843100720f2c1d5859322121c7c886436d81ba055c375813b010e04042b383b1090a0e0c1b6433390ae41aa173c289036a0b9c85882fb001608940aa876b253a4b9c032909300664812173c2891fda49a4172917d01c60ebc8838f151e220ccc970904105ce14b21d7c28924d20b940da807500b600dc97387050e5e49c438e86eb02324a34218835f075e164c99b91a886670d143b790b106660d649905205a57640223b7c28924d20b941ac917c8ea709041339205220d156e050855b01aa1d4c7e7455b814203547c7913b0ede156a7a9c5030f711dbe0da876f1fb6215c96f8f5285730a6c15c52a185360af23b7c081051206d47ed876f05f608943b5927d044604747c1455b8ab644ec0da8fdb07924b7c06e8f539f0604747b6455b8ab644ec14481b500ea016c7ed8f5305f605d403c82250ed64a3c93e92d7044610c47c18ff180be4c5a7f6c17502e642c22adc1552276028414481b500b64bf47f680a1053602e40d5855b0aaa1b6a7f6c0a1053601d47f68fdb25423fc297ec3591f9d4a8617d817508724a8297bc35305324b0a979c28d25154ba62aa81aaa5a70a64966c353057d09ae068883f0582156c2ab826b04da1b12943c18f0685002e005870500ca000c00283c880170bec14592b70ece45940058224a2cb0bec0ba81388ea70d3c14c82be83bf06c4110875303bd21661b083b68143028442c916481cb039408d52558b260f0a42cc0a110b2452a8f0c373073d4556229933686db0db43a74ee388a60f1a76fc72b0e29217e394810090b3028492a90da9013114c90b40a1814245523abc033018647ea173c15701ba00cc06181b500e60a2402d80650e0a1c1c93887670dd61ca48ea928d044208943408567048e0bf43ab4137a46e20242a140a1a27604dc05090d3202a06d412280c51f1e08243bf40a1a27604dc050925520563ed410480c505060b9c08f909e85cf00cc03287070e521c143978edf1dc601cc02d817301c6478408c871d05ce0b8c966915d10be06e40d7885902ae03fc08082db08ee4a1209bc13722a947c601781e6a2ef0b6c3c387ad068d458e2d69336a2c304648acd2130de545560959176a22f033c23647098d3217a209bc0a10e12445c7da813710b1217e218927100b607d42c983b522b24cdc8f8835f22aa00e4375413790be457406990d301ba0324039828300b601e40c28351023e427c0b987330e0a4adc38e92d322c6110c8b08555026e4a1c0d552d388620a9c05f80630da6456421f9160a59b10e421b91630da6458242fc0c921a601cc141805b00f2033c966811f213e05cc42f52cda59a10d4031915884df09c413786c49d6b4a6c3ca4709819e1c22432c36f242d20ce017839c8e1344ec384820924aa3e3a384d13b036a0a0405083270e123e3c4328125023e04ac860905b211a3ad402480350e66036c12087050e0e023c3b3872902aa089441980fea59f487c0fa52cd886e4b340c79160a59b10c421c80bf054e458a963c155021d4aae0c7853e8c4f20143135279a4f20d0a94bc101252b1cb43795255a2764954384525f86de4cda92ad32504124952901c125206d413e0da8767044a0be41a147098e12497c064913b036a0a048278125206e09140199202a09f1c2492f913b252a04ac75a8245209d3ad60da828104421dac94e8eb4a52b06d4140903720d6091439992f304414a1e26b8155027541fe09c92c70449419e17c81388e13497c89d870901413c0e90481e89dff4a74034471f86de0f0a384c70900921c7c39dc16920cd1c7e38f8eff24c61c3439d4eff8e3e1c240248865019e06d414081f3251a1a040da805b050201d477f8f0320d6037439980350e0a1c1c37587670e52159c110822504820bf404781550eaf03fc94a81008e3f1c2402480cf036a0a041a88125023e04ac83f8757251e1c7c110507f90ca033c0c280c9036a016c140807503e64a343408eb50e0a1c1c3b387290442089412082f90d4e0bf4047834302aa0a9c83f80dd006a03fc37581010ce245bc2b39286a0ff4adc82c908102e6038c38e813b0872110c26b907b026e41fa75ac73320f91c26432910110ca033c06481b500b60a0403a8125023e3ad4384905d2126055412080dd0e6600d40b9808f0e0a1bac38e801b009649c42189109251a0d842c9933722193ad60da805b050201d4384824320ba3ad475c80dd0e6600d4382870724e21d9c375872903e64a34112856701fe040434082fd252b45bc943c47b250b1bec3c24709819206d4140920504421c2482e5279854e1b52939c3610771497e7e7925582563fba921c447266d48be05e834284ef187413a427384ee1b04139522d8092024a915c0cf01251dfe140877ea40f034c0485205836200dc901c22125e601928fec61d04f147ee04292bd044144ee894812b227547e635783758f6a) (ReplayFast.packedGroup 6 0x61c05f52d788aa0f1a969c44708d94b368ab829522e14af60df8236a577061414c8353068536a62e98da8a55f17342e38da4a51f4774346527b8ac6163a937c05123c149ae95a91d285e3104430642e985d219141785269806610740435265848a021495e92caa4bb05cc0718138a4ab0a641a1522da5d61192902c80f1075480e03e829f017d47ee0788152a3ab016493d51ab80a2079a8d4c1b1048e4b2a8d3c6e10da9463614081b1048608820c4c18922fb03b408d42c183160c3414f834284db09b4068809285770b0405482baa2cb48c43d7515f9936457658885d51921454e2b0858aa27711dc24e51179046205a886c51d09514426073814ca20f1d1c4055101891212a21d1c0d308dd0e661cc801b07454396162878f05b543863f6883aa183140c2a250b98a32122425550b58c223c42858c7e710321624326849aa15314441c7842ca13f12242575093828e05ba846c7cd101542063f288310be941fe4158772a0f71e6c9189292a0df08c490e506b8a3641760a384f8a0b71fb44298690a0b31fa424e505390961a423cbc50f0f2d413e24484f6a09b0c74362476d8a0a1db20cfd2b90691064e0cf8193017d410e08484aaa08303ec0ae503790621f92818d29b0e893fb611886069fb71abc31f86909f9f1e54163929b06053ed611883109f071f5c3fe4f15858e0c0a789c1bf04713c4603b80750edd3b8695a869090af1b44189479780e601c40ad4777a28e1fec42686908edf158c2fa476d88f213aa3b4c079019e02fa3adc36f07ca485a3a7c5a1104e1d3a3acc04b01211d4e02681e68e77035c97447378196030c06490308ddf0ee498580688b6f061c06b93108b6b00e4064821507ba01a22b3c56f0c09156e01c83d107724c2c0334553a2ea0f448b8452da0a6167482444858536112c31b43c980f614dc29a80bf003e053a1e0c17905ca045a1d7c39d07420fcc28c84aa8707039c0c0816102990dee14481b523f500fe063803f084a02221adc70500d109ae2bb8768844b135c29f42238b6a16dc33441318a421b12050c37b06f219a204dc075051649ba001c0a12276000c060809b02623ed406580c322ba40ac8698ee1044643d495d80490a5a0d6a111c225040a06bc8a982230eb2427a111c2e5044649ac0f941318006026404d80c1227602841e080cb018604c4872901504d6416c0238169012109ae1c1803504d60a641a98185209e1c1403583cb21ce0ea62ac84688707081408890c084d743841c182e501b6475493581168263000c1e080c30196026c89d80a104d641349018131208208961a98299074d04c60da82fb044a1dac93e8223026109ae135834f808e1cea135c0030142121413542e785320d3c1d3426b878244ec0da80030132026c050826b040a0b9c8be906b22020bec06e92bb02aa41fa173c3a901ba0b9c088910685cf06d417d82250ed649f411183c902aa4aec17343a982224172135c0030782032c04b809b227602842ad826b20d6037401a83a922f90d6e0b6855306af0d6c1ab86c4875306d402d82fb044a1dac94e929f0de201ac946835f07960ea42c98567231909ae08f809b0196156c04b83af01ba00d43778f1306b2030439b826b011a0b0239bcf13018214b4135855382d6154c15f871f817a11ba377c1b500b60bec112876b253a49f494f86f100d6088c946835f07960ea42c990b50acf111c1e143afa0de0ebc82c455b836a46ac17d82250ed649f411190b9023e46621e0cf8f0006028424283c08a5b09b4049448581824b4a1e0d13b0006026c7e7811f036a3f6c7c182fb04464abc11243af85ca1d6a001c003075e452a1d8c18506850ebe095915e8223034408843ab835e4b9c93281f28007028497b8002874f036415f433381aa4b32173c11f2125019605383428007000c870806502f20e0a032c55b0006028489d806521c2436c80a8033051206d406a8359024a0ccc03387050ece0b9c1104333a1b64054019905b06660f2c14481b500ea016c17280db022e1cc439b92130dde498c391835f074e07dc218925521c50e0e846811f21b5019687080d10706019410290c125c6436a032c3ab0e0a4b9c03290c1006a4aec0b4905a87570a240da92710ece475419882248707436c0688383040a4b8c8604383a1c20a2497d8333823e4232001c0a101aa000a17ec03307b610940338135a5a2021a001c00302ea1ddc7f6400b8fc6119a001c55b2276002c1028289036a0284001813522fa41041ac852d02ae1d5c173c241058104d689d8289036a0bec112876b24fa088c050855b001608140018131023a049485441318262047c19990368263402442b90588007000c883811184ce48b2001c289036a01d402d82fb044a1dac3b6928f253a49f439a92d70446044402f843100f2060c05f829b026205548b2800301ba019c1e581690862420421c911720f504c695d811f2201044617d90930f2e4aea005c55b22760a240da807500b602841738111001605d417e90410066019438287070ece1c4c3948225044204c409a8247023a021c375910720de0d7c08084930706469c1b6c05107410bf60ba8f151e220a240da807500b61d4c92e906f01ba00d403287050e0e49c43b386eb0e52475494682250ace1a0417e8131020211ec329870105d9002e050913b0ab60b9c14481b500ea))) (q (q (ReplayFast.packedGroup 6 0x227409990ca84970784449896f1d6a137c280852109b24cac1258a3b121e0b2c03f807d043a452c10e84e10605092e057807f00f201f4013807b1216283451b80030cde138412544d989be1afc0f086e704ae224c4b7807f00fa01ec2f586090c16000c342869d0b4e23f44b384d889bf0c8c37382570d0a1494339896f0d8a183c44088a10daa18ac26cc2cb0d4e28645128a2109be136434085610cda479a450c6e70ce6225e30f86c4910319cc362889300fe01f403d80030bd6187a43bc07f00f6146c27d42ff85121c7212bc19b0d0a1b9c0f0869f0996078405880ad04ae14fc03d8877112e280417f89fe90ef078412b887709fe1b9c05880ad0a7e11dc45088b111022292458c5271475228603c903d014601f48a7824522d64a8436a4893815e223601381f890ef02c4056853f00f6241c43b890105ff04cc29390de84af078403f807b26961a1417f84fd08ea243c373869f0162028c03c8029002a13fc235839b04ae225c50089cd135e020c22d90450716281a12bc9670d4e22342858256911b229426988819372144c33786a712ce27741c4931685ff0784342934b12de1a0c16586a700f200a400a807d0d7e140427f839b05fe26e448388a5140227741c480830cde11dc4ae9029043a291227fc6e709a61a7a17fc50103c21b9c342869f269625bc35382ff11f623d43378477121220ec3f6849b0712134c47842ff8a021afc0f086e70d0a1a7c9a5868305961a9c03f807900fa259c17f84ff0cc6182c12b8897141a020c10e902484af19bc870825685ff259c280934b0d4e2734337883b0fda0bfc89d44ff80f601fc27f852512ce14040f086e70d3e4d2c3538881111a19b4503488d9076203c2a1845b09a626ba440c9670a0219cc01280270cde11dc8f3855f09c70b5433442ff912603ec493425788ee44ec24d84d304ae03ec44983891119095e49383891241094e9028544834325bc75a81e1121e094c0d08257116e406433580af00f201f4013807b0a1204cc125c2cb0d4e432c809908b04961abc3cf830105ca07e48624257921e094c0d088b70cd61a9c12b8a010a26290430c86af0f1e4ca449a4257921e094c0d08257116e27c40f0807900f6020c8098133266228ea12bc1e1121e094c0d0807f00fa40d428b84e3043a095c4508a4b1125095e165866b043a185428086a705fe1abc18183270ef6095c80844e3921e094c0f081a1206a145c28086bf059619f433586a709c601fc03e8881112e228445884790c16157c8f344e385961a9c03c807b09c627ac87990c889c719f433580af00fe01e403e802700f6182c2af856f03f6000c4eb861b0106479c80984e31475275e4f189cd23ce11e44eb503583c222944ee8083140201e4014801514820e841c790349497100c8a5495d80fe01f43058a410abe0e3c3a8c75111571fb424d487b8a223b820d0c1a11495094e0cd890f12ba094c9a5866b0d4e228428188810d5e1e3c455887b2653076c8b748818c3222aa129c19b03c2220433e866b0d4e01e403e88970a1621ec348884b0f0e1f548b7825304924092440c19b110143ee04189d0a19b14fc36d4257a652020c1558256a193020c809495d8a1e243c33586a712ba19f4348884b0faa259e30c8a5a92bb143c33589670faa212c348867b12b9422628b933083c30784844890ea11f409c16e49098c2e2422844c3591f15409e3c788550d2140360ec89429f1701e403e933904e5259626084a89277162c48ac81d0f15237e16282dc83c307844c848cb81ee05ba462c43d0e492306260853e90eb23a42ea8a5a83c33ad417a8a7504820d641a881e110ea24ec9a1900c90eb02bc01381f900fa01ec84490c3219243347c582e510e907860cd81a703c121d610488c483c30d441ac80af004e07e41208079002a078443a891511960bec46088de922b1a9c33588c512ca259c48a850f03aa4076905916e9197090400a802703c201e403e908f1196020c80e900305ca409a80cd34b14754046449813313ad24ee03c807b048e090c80848758482005401381e1015e07e403c807d110221d443d81d5201a423c17d88dfa032091487d48c1918207540ed88de918323040eb893a9197232c0ea8926a6a3158c2c5533180fe01ec29a84faa1e74cc445849e38c32278a875c4030be1423e879908f05ca43aa9a7c40309c94d3623c849ca69701fc03d851926894d2624e934785ba42fe3c787eea01b01e403e807b201a42f412290bea68b122427e5343802a009c0f04eb5815a009408d4ea38b4e19a2181c6a700fa01ec1818ea31d694d061908079002a01f4013933f83ce09ea99ec7e5103a162299dc0af01460afa99cc015004e079a99ad0370be54cce380868ca66304cc51b532f8d4e1f52995ca6d0c2a243a17fc6a705fd4c9e52d861114d94c9633e9324a5071e3c941532585da1a44380c70110a9259e30c8966a6470b1c92053218066019c9688836a63f02bc05182bca0b341643dc5317a1c2126a941c8550d19499e9419267022d4c4e14b92fca623012c0494b3996a62cfc1c58b38a61b19c43c387d504a60b8217fc615043a1e5494d82fea613072c0e68668a60319a40e68316a55b01d414092aca5fb06f40fd52fb814e11ba375c05b035e1baa97bc21522614ba60c5830d02994b9e06a92e3830a02fa970c0d525bf) (ReplayFast.packedGroup 6 0xf347f08fcaa06b02d405282bca04b235c8099024a0531874209502582523f4280ed01311ae018c0948fcca03314149a650138b82235c80983d107b60e04031901d0a9e406280ec0630252292a809c5c111ae0f2c03190130a9e04a426289e313fe461a80cc1292325404e1e584c513c604a48c55011840a440a2e0c5c1148d403632282dc9ecf212c3c388de942746fc1ef91c291af0f2c03180230026235c7b39075073a284a7fdc023002640327b3c06311ae41e42aa896f879625ba46bcf670b820f2c7fd896f07aa235c4d7905e91af0184832820511ad3fee1e58f6707a20f5401180131ff615548399083201b13141cf4ffba10a06e605b80a508d906de0dc81b70df53d9e7b3812b1ee13f861e589e29dbf1bfc34645c1879602dc05285411432170476f84711edd3b7e2a08ede8ec707b447542198f161d8c10c4f69879e3f8276fca190b820f2c05b80a51dbe11c47e84edf8252170405b80a5079628642388ff294db158c308858a8b83170476f812914d93b7e76f85c514323da43498853101e151a7cbc5610b113da62e08a190796099c05b80a500c20084238913f0ea6444410288ea9dbf17045368a19079602dc05280631dbe04a423891be9dbf0f5c2e08a6d14320f2c05b80a5025211c48e345c194320f2c05b80a51dbe17041eb8471210d3bfe3c382e08b8328641e580b7014a018c77f45bd8b8219742de4eff88e241d276fc3cb1d6b099c2f44a6d94320f2c05b80a514da11c48364a6d824e28641e580b7014a11c48cd4a4ba31e29161e891868f0301847d580551ff61e0414887249483212c51dc78705b528de0ed86190b2122ce28788b294533b7c0804a2593fe3f32510c50b0a89287692284a08ddf003c00286ee93bb1a14877426784ce27742698a471386286622d89ec911326b407d88889427018c50983d507b641c2509c0631ed60f347b449d793ae23324ffc3d507b646124f1c02300260e7a4eec86905ea239405a80a500c2004c01081e713c63eac7cc820313b9278e05a80a500c2004c01081e713fe43c410789e293ff02d4052820504120afc87f49f185ea21a22adc3610ab5274694282da84cf099c4e880b5014a004c01082bf03ce27fc47289f1140f080c1028fc49403245416d49ff814a02dc030846f227d27c67cc9111041227c23c0c0631ff616747f442b38f020aca4fcc06300be42ec8df82e50b3a46b436991c893e302d40098021074e079c87f49e3857e44824eec2bf1f89275e50481ed12a9274617a89d085c723444ac892d0412081417282e322ed274613388689373288c4ac81ed11a1213e375884f0e3926ce16e8991a462203246dc0b5014a0afa463c53f0db113be28d86c489db082410290f884cf134c26584ed04ce2642276c4cb09a602dc05a80a500c21a6417a84ed09de11c415f8fa92282085488f484f86560baa277c4ed016e02d405280130042079c23882bf09de444c87e82151f2d13be10382051fe913b646b88d1118e2334285854310161f9c914838d11b5099e05b80b30a7e1b7c33980a50046004c4d9847104ce0e7c7e88063231e461c1e888c684cf3f44031918f00be42ac05a80a500aa008c0098209040a459c88182bf057a09741338241064209a48a690390d8a0a2401980c309da13bc1cd919921ba461c21d842102e6213a4d9c0b7014a0184238912a935f004c01081e6932346744b7c0b7014a11c24b3c6bd267d1bb637681f492bb05cc0ba924a926b198c33381ce924f0a440fa49218a4212a204fc3b9013e07d2487c46312173bfc3ef43c388aa0f0a484c371082113ce2798152920f07240fc433782fa0a4c19b47a9850249923b8c37f0cd107de14481f681df03bc08d46258ee21ea43124901833e1a4a2ffc4510bfe0dfc20948318cf619f467447fd90621ff247ec66d0f0a1e3c37d88550af21a3247dc84b1032162247ac7f702b523c618d86c4916f1a2436a48b18cf21a32449c61711251ba63749218914b0fec92183fe9143158c2c4489d8c8619149a448938716174c2c44881830a480a3a7c64d092e163a350c61b01061a763f287d7085d174600b931c89ff18640eb82af04b5137e26290b885e7137c4c8800303c20bcc27f44b78ce24072181cf9f224a0f4489342f38dce1a9c03f807d12de23a453182cb03da1a0452d866d05e6158430e86850c120c0c34f86210bca131c3a78a2908ee284a179ca5b14c623a499382f3102e40348a942f394c629b42b280b1015e18dc52d866d0d0223a40f686e70f22208c37d85a3247a0c9c17984b7145113fe2f184fe8b4f445489485ef226513fe26f80af004e07e40f0896f11d2298c0f6913089bf137c2e281e111d2298c2e785d114ea271426986a089bf1a242e281e1060621d453a44d98d0e0c0e373869c84af03dc16f41a18dce132c34f40039322078400186e90342092e34284d10d3d06860d08a74843b1a042b291e68007068453a81e104ae000c10e86a711fa28744fc89670a1619bc129421d816202b403c807d00f64d2c47e853f207a437c8a782fb048a46041a9916a8007095c0f080b1014601e401480150a4a000c9a5868510ee23f450e889d13f213fc1cd846b13a226cc041838908b64112001c25703c2092c10e8a19112601fc03d807d0006138403c901311fa43ec44e421d943223f403e807b043a)) (q (ReplayFast.packedGroup 6 0x24340ed82590ee64a6c82b898f246e1b0403987790a4a13a451c84f5217a489c0f2477980e2183c03a890d04b21de43b9929b20ae263c3a5877b0ce2437c83f8a390d4a1aba86fc07300e2056c45a50dd882a104c2448371095d417648281db147d08f620a8413005e0df482e823ca197006400d8239017a104a85dc6bf0d661b5436d865f061a13e2376c59d0dd942ce32684eaa10b051c27d507f8d821afc82fc14709f2199c18b505780e601d478a5045815202ac11c802f08253c465358f11128140de22b82a1017d3c463388f10a04b114c3ad4f118d46183c52c90371e21407633886a70fc93fee33083109fbb076c12c4f91909a1a327c2c14711b53dfe12c907f1e213dd619c86d69d6b172c0eb861922a5368614b81fe966f00ac00b81e6952306f40fe4a8f81921bb2377c4510542180c31b46ed8dde1bb20fbc1b503ed292e37086d8943701340874a19871e49ea509c9f91cba185c6f149f98c2618446ed49e38a3a12aa4ecc3d52149235e46b9220935f3fe446bc8d7142525be1c7838d166d249e6d392af1b4113ce07984f283e706bc14781f291b7122427c487186360c5a1e1c5ad078521ae0c5917c90bf16bc0ff47818f02217c54781d91521217e0ea81d715391e0653b8a8703b629e2399c23104e9023e025808e8e13185c2c446f58cf2158447d868c8857143421545c1858a479a235c46f07ed06e62ce8926800311ac0008f7500be17041e583d5037242ea2e0c05f1f0d11ae37a80011eea0f2c05b80a50046004c235839d0b811bd680e83cb1eea00047fd85c180be3dfc1e883d5216514be0b1809088c3141423c849a88bb48142a4400180260f2c000802307390f2627a814e87574b2c96e92ac80030eac000905f079640743848a4a875740747ba800120be0f2c38483d707aa0f441e590cb23710b8e49683ad1279045e466887101f622f2000c5c101b63dd4030800107aa045c80e913f034e236c8bc80c90e66082414187050e5e49c44d79111075606bc0fa90c913f2471208bc5c100023dd41e8803501b6417c1e580b3014a01840118013022e0f2425c90c90e6228ac39482f50356266c0aa810105c6124c1cf913687933dd41e5826712de17a48124117879602dc05284711eea00041ea83d1236e170407b83cb016e02cc08b84b9238a14fc85c89e2822f17040008f7507ae0f5401a80db14361a4c429880f0a8e1524864850b0a1e217c3984001a0be3dd42e083cb0a5e3fcc1e684351fc6276450c845d000205e41e48fdc8003036c02a81170dea1cc403880010e5241147ab445d816a033423043c994320f2c7ba852f1fe60f347f1845d1f0a10d405a80b3014a21ac370819d1d6a15741e48fc50da63e440b9878094330f2c7ba852f1fe60f347f1845d1f0a10d40308fab016a02cc05282e51fba1b842ae86d314320f247c880731d6a05cc3c08fc49d6b415c82f4781819a1e0250cc19d08bb417c7ba852f13b2170406d8ff3086a437405b80b50166029402a81ab02aa437c8428fdd08ba0d0c17c8a190e46475439a84b91fee497490081471f2128662978ff31d6a045450c8a1a9d6b417c7ba852f204a3fcc2e080db086a437422e80b3014a06ac86f89d90796015437a817b1d6927660308fab016a0a0c230d1f71f891176230845d13b1421603090851f55437e03880731eae058c7c850dd80c23eac02a835906a23f147ee8283019a0b940bc90de8a5f3dd42e083cb016e02942978470900f0d2c2a4880f0f6514be06d80b3014a007c00985410aaa3fdc0bd843f0972432439c819d100e226429784d7029e3e440ab80911ead4216172896aa0bf417c1e590851fa23dd41e690cb1f95417e86e905ea10b0f2c05b80a525de4212877c05f025943260bd84b90231417e7ba83d507a246248c385591eea0f441ea896f230d3dd61e580b7014a018c7ba905f219243744ff92ef231d437e43586f4a193170402f905f01ee04b282fd0dd20bd41160528023002602441cd81552089417e7ba8063203a04ac82f50a5a14a0f6c1ee91c0a14b46bc1ef91b2a0bf46c41ed91bea0af0d6446d416b82d61b1278ec3dd1e39411624981009eeb018c7ba8fe89f0b008c009851d07353dd6031812b1f99292e0318a4b1fbe3f9c1ec8fea94973da47f283cd1fe9170652590dd0796018c2e08fcd1f960f340dc8fd08b83292c82f80630b8204a47b545c1a1ba292c2e090451ee93dfe02f8f7f079a3e127b4c3d31ed13dd61e5805f1efe0f340dc8f849497415c1ed8f750796292c8648063037241d2525d05707b643741e580b7014a018c2368a4aa0e30934044505780c643747ba918520be04a48384f7587a2170486e905f208a017c852812920ad3d867b0859d1ee943761e590cb8046004c1ce50c98252417a37fc6ff0d2542ae33d8690a0ef1a3492982dca0bf417c80e80631ee241dc1ea9082a0bf0f2c09281b920bd421680e905f80c63f4c8c883d52335409646b9024a08b12e4513502580c648847fc48d787aa0f5c8e345c191ae1704812905f208941e614491a8a0cb24542c8505fa03a0f54092919aa08b235c2e08063024a464281ec289251940962e088d7024a3f4a80ec3cb0371404e94f81f49fb30d0c7ec4fe18d0a1a6a7ead28311bd17062e088d720263f842a781291fa93f8646b85c1202640748128129098a) (ReplayFast.packedGroup 6 0x148408484c909614f6623a865127b14f7e0ea82daa7bb115490b53db8172063c91953d9a47a12ba94cc1d125314f0e26593c2919719c43dc87e524621d0416f82590102232a9ebc1d526ad4f5633e92b8a6e31a949b853d38f5a0d2a6f2c4cb1bc94f4612682e0a79f143c2868ac4a79b1fcc3fd535f8dbe4d7a9a3ce5d0ba636aa377c31b0dde1b8c9a353cb86e2105a9e4c67b257145ae8b5863f0c96423a51dd1df1096193c51d53c78c8a28029e2c617107543960ed90e4a787042425853c181ee4efe26590b8a77b19c43a4874d24621abc32582dc82b3143c0ac53bb88fe13929d2c1db27494ee628685031b914ede0ed81d915f54ed69da85070a06375a9dace390a1a373a9d9c109095d4ec60ed81d916054ebe18b8313053e08e28b5c66b22d54eb63358ee0a757116c2a1468f8cd61a3a9d4c66506214e9e9588690a74b1ee49c9d23110220b7c9c9858ea7470e0494753a183ae4ab29cfc519091212a485c8371273b013c1ce539b81ee237a9ccc08302b545ae95c87b90c8a45aa9cbc1d516cd4e560eb8b0ca177184485d5393870203dc2575391899212aa6e8cdd10a1a143c5604ab7a722352c28a8ab6a72314342878ab2950b14545424dd19ba2145456d4a9ba722315c28a8a9aa72314342878a96a71f14642448051009a12ba9c6c67121c938163388e0526ce2f8a9c5d23126ad4dd65f08af50c224dd28f3c50323cd1bf637e868ca51f184494788a0a71311fc6f848ab9142207e455881ea70f11e49c2c4771c3d4e0e0ed81d915e14e0628285111b914dfe90688a0a6fb14142888c54a6d71e3c9b5537b8a0a142c71a5379871a126a9bbc66f23d14dd62b181d90b154dce30a883aa6e311e498b536f858a20f4829536d871e42c29b5c64505b5371e28285110a16371a9b4c5c526cf076c95650bb8c2a2ec283fc6550cae16e211ec6bf20fe08f422890baa68f0ce47fd44a1a68e12822cfc3ad0b9a167a9b2c149068213e432f86d88b3f167c3484823904621222cfc851104e167a954c5610cf24aa29b1c2c50d021bea928c32724a1466e8cd88dea62f19bc98b536183b64a7e94f91d29483076c1628a410d211266348884b10321e1c822849905c14d5618f814726a94d7e34286d4a6bb28042c7535b8c4217c29acc1db26af0b1416d505f8a360c7c82f477186fa1dc299fc611267d4d5627c86590d894d4e0ed808304b1439687286aea69b114405f5343a686186430b8bd4a687300430d8dd8a67f18543098bd2a66303ec8ce532b80920242994c2ab04e922c62e388b0a64f11142ae519d913a4672991c6130c22377298ec6611efd4c6e2228412a5cf1e343c787ed0d5e192424f52d58c2e1bd287ad0f5093d4ae63388ee0935f184c4d750e1a1c21282957c377089a104a7fdcffb0db1479e162847f23cd4ab635185630c224a86906858aa53f0b1452044738a8a11cc346528d8cd619b4649527b8652067a932c6df2225271e00089c6932b00044ca524b8cd619c44a352458cf63b82921c16f247b03dc16e522588ee2052910c2c505bd486696a86908edf18443b75205832202fa8e4c3810b8a22828e2c6410d19470e37088b6a3671b8c36a51a988ee3872859c6a70ce24c8a840c7ed103d18f622882a1235118ee840863b0c7a17d43fe84eaa1031e548409237216546be8f4876ca35b1a242e151a9847e00bc20c519d8d2243ee42587870fce43ea8cdd0bf0939466652086928ddf0ce4377519390961a4a806c7d50f72212c918900d0d1946463c282da935f159484048d791ae26ba8c5d0b110952de60ec8b78a313175498d518586964ae434651818036079a377c6e30ddd0876162821ca2fb170c2dd85df242d3d9e7b391d2833f067c8e9517795d603ec709516ba4620b728a7c66b0cde31ba8a6c181017d452e91888dea1031a8c84051418002247289ac295057d447e425868c935b00044d650f38cda43ca377c6db0db21a2437751138d0a1b6287ecae70c222b8a879c6a30c2243ca87dc49d21eb194416e4fcf8d4e3f3a879c5632101437e95a869294d329a43088a5698571a9c3518c2aa0e332443088c96921f032c48746a18a2a1a821d7c051075d026e0ba809a8deb171c37a49678d72259a3d4c0c50f51211e21c88469433184450c49d988b22762399c61d0e6500f601e90709ed30f5c7b44da98b8e36a285ec0d925a5428614c92e685fb031c17e421f8516087a421c0331085259628e8964a10b146c8424f858a323e120e3c1c703f9217e14b885e879306341e4505d853647da822c61124f5068617a81a09fc3142c89d473b830e1cea41bc0c3106d3dfe18d922489e706342794f118dbe3f8275cc60122693a4636f923c9d170a748504a438a0614344ea477b8a2a276a3bcd05d00e201d44828a3f1efe290a3b9c5fd04ca4114865809283cb2504338860f00ee01c403a8f110c3a243452c81db04b21dec74581e51d221aba0f2ce8b1e2229644a0807100ee183c03a861d121a076c12c87732536415c4c7923700e6079486990f50ef20124292809509d2051c51c41e59d163c4452c894100e201dc30780750c3a24340ed82590ee64a6c82b898f0ef619c411a81e51d721aba745cf1114b22504038860f00ea187448681db04b21dec33885fd217a3a2c35750bd9e2217f452c894100e201dc30780750c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x19c43ec845b267e11723ecc671267e26f209bc6a30d3a31a42908137177231fa09bcc5908b6100c09b8c748d3b4cfc6238d7b178232e4338850d17a508f6455821d0d1608f42868503178a08f4280850d1156087499f856317761a740a387d9267e32fc5e582c503b6510c5eec2db0b8a24ea34ec5030a1a36cc9f98bcf058a076c34e82da97771404281850d043a3154a1b8bb9828e1f6624484fd09964e7a34ec78b103a2f7211ec8ab043a4cfc33986df0d160c7c5dc823d0d3a2eec3ec86470c962f141c58cbb112f1b7c339831f112d32ee5fa8c5d83b64d725e2cdb91b9614840a3848909fa37949cf47d98cda20ec3dc87d92462204462e845b071610a42008cbb17ea314c5f24bbb8dbe19cc5dd469d8cda135c3528bc50f2a1ee491b92311022317422d838b0d3a020465d8be50a4204245f6816f025e451a65dc1db146e4d5c2e289bb19b131765ea935919952f1662e845b280e504a11ec66d063e361c5e285210d4a1b146c9823d028e122461ac53b09fa042486e4bb991564cfc5dc8c3508b61a8c336845c98a714840a39344989742342144bb9843a22ac351866d267e1ee44088c4b17ba510c9b48bb898971a8c33687b910222f7461f4c358d4619b43dc923110222f746288cbf185f4d645e54bdd89964f0c8e48f109377132c78848ab843a4cfc33986df063e142c45589bb1bb2368c1c49371112e38f24ddc8ab0a1619bc99f86730dbe0c7c0aa82f90d4626ec5ee88970cde142c6e4845b08b92f7699f8c47178232e45e9c7b924624d5c5d2c1d5167526ee351850b0cde11e44dd942318b226f66638bd328ae1ee24ddc6a3188e35ec4de89bb1972100c16291ed0f2a4904292882b0ad24d7c320935a91574cfc33986df063e35644558ba5112e142c337941717e92eee18f889719012e962858ba50a162eec22d86a30cde11725ddc38d0d4619bc3dc9317246211dca0c8c52974b1a8c33787b9246220446b58a19071e4c5c23b8c4103b62eea455c673267e356436f831f1156359444bc51b112d22ae285866f0d462e941c68c2f186a2f74a2188ab175530d6a218c351157171423b88aa985f312c6a64ba5985e2e949b38c4b8b8a510a5e2ccbb178a43946254d598a163564352850b0cde1ee49188d6b071e4dc26b5cbb719664d6461e4d59871a4dc25eec1db2419087618f93db0ce61b7c18f84d31e2217142ef861f0d8a1404290851b043a39146ac8c6517ba51446fa4d598cde4cfc3518d5928b238fc35194529ab331fc5c393a11615087636f86730c3e1b142808f110b8a087470786a5267e356463686711c0a51643dc943b10224dd210ec6a5267e19bc10e9439192d087623c866f0d4a1b7c78885c5267e5154a2c821d0faa47b43d6852522260c9c1a4421d8cde516c656821d1ad5516e33793671769516699f8bd726ce1ee46639457968a48c49eb54558d4a317c64894538cde0e3c9bf52f9858a11fc97c4d599ab230cc5d494518cda4d9a6a6cd4d174e4d9c618544f81424cda956c66d255948369068a18847b146c0a3823d09f54dce3519372a89b19ec3bb50cd817a0a84866544b88ae14fa866c6e32199512634486d6a88f48dc27352478712116c9238460a88b1fec3f48460a88727740958f10a8831494a1fc32724c950f6025816ea8332f3466093d71681505e6e594191b261eb4405845b0a8614949328327282e2d82a1dc4030ce21a8c3ca882b10761ffc357878f0aca26bc2f8862126be3a44292832709ca47bc328824305b550e6357878f180e2ddc9eb8d0ca7b74fc40a393da98d731ac60986a324d550de286850b18a14fc619c93f0a86b113c2094ca7a67e50b46534edf8cf63b7c914541f871248a26adcd71283e32ba653d0cb1ab6507c65350cb8ce2051c28d831f22d63f6c07b87b5245600649d783490cce0c9c27e90cb062950ce707941f19b550c62888dd4a85f1a8c3ea542d8a1a36eaa15d40b248a31c2a14d26b183d509e9358c1c9b8f0b3494a80fe8ad70b1492045698ce21a943dc923126ae0104162883b0ffe17042b586a523da20548ec81770ad204e606e81389b67371c6d95425a3a6304aa11c479080650861c4845b093610a43f5c7d70fd5507e35193d4827304e439a86f2a83b11e440d522ba45605ba1cdc019005e0e6aa0cc7e70faa1a9432486a32832126aa0dc6a50d4638d26d9cdb31b6314342818db09b6736cc2838df28c8b3f6c3c782db0c96191477054199b960e246c94df98d4a1a8c6fc4e398a16141471c5417855e0d1aa0ace3908f2380aa09d4012816218a9f3c44f27cd50462908109281f0664988816ea7b71a1419c93e91d22115c29f80ad27b5105620a940d889e11449af540b8d4a1a8c6404c158cfa19ec60a54098cfa1a3aa03cc810a4e31daa02cb110b9e3252a01c66b21bd5006286850318a94ffe03d807d0629270e00089c2a7fb0b441698030a7f701ec03c816ea7f3143492053f78d2232a633e867b19514fc618a831300fa19849f852418ce2490298ed31d27d14fd635286a31c8d3f6e42a8fdaa7e714342818cc284730a5411c53db831a4f6a9f8c6e3067248cc18a93ef85421b5a9f6c67b0cfa33829f5c6b30dad4fa637183390db14f9e1b88412a78714849e141378a4e04dc8e653438d464f2299fd33f26854f9622d8d94a7c74d0c3098dcca7c3) (ReplayFast.packedGroup 6 0x17d45f6933f279117d633686190be9305e5ef869d043a18442818b950c222fda5cac6a527924f545ca4bf78cda17d23bbc67b1efe04bc3bb4bdf8d3a08743368bdf1716186428186a5284d2f7e34e88cb04392e16097944c9483140c5c28b7d0a4e4ac48e94a01901e1512465c6110a061a9461d469d8d3a037c10e8beb27c622ae45586ab11962fda4ded3a3095d232e50c852103b604244de8563119611d432884af070227465009044937b28645208cf0919719b44e88cf2915728643a88c7525711a7606f8beb1905126633681db0f72204491882e105b603dc3278d6b095d08764de8137129208740978498843b140c35284d7128a19b434e88ab03b62fc423f821c8d3b251432685630d3a38ba455c5030d4a135c4a2866d0f724e2c4554499826e26f44a485030d4a037c29089450cda0c7c18b821b1196158c24c81db173e4be45f848cb928a30244658d0e8933252428186a5026e251433687b9246212649ab8b9e893319b43dc9231093126f65ef814713792f7e06f813717be39225f5c14717bf0c7c189867509123e143688cca976718448ee4b318baa2cc250cc67b0cfa337a4dec1371c91252609b8c9a928b18643088c0881bf037c727894501be3824285894918021a8c33589bd17d525264a280df1c12142c4a449bda67e49124a4ce5d0cd61a8c30a926b18364f24671494581be24c609b8e6091fb142c33686450faa4dc42c29192902b033423247518c3219b4a1585f583b6191224ccc9b26b234421d5c2810755044e33682c50df61d4447e884905b6161434640df82260c7c24c93f1028e037ca0d866d0bea4fb440a8e2118e6338470a86110ac60b1428292a6902b126406f831f27e2051c08985f5283619b423b8815126233ec67686110a0a4912498d41b0cda206c2b18bfd26f618649ea48158226126418f93f1028e037c2fa93ed19122e243088b0d241a17548ee45f5a83619b409b8e571c4a3234a0a8e3919fe4cfc2b18e0482270c7c24c93f1028e037ca0d866d026e37fc7018bdf1bd637cc66a856327da11fc8f48c6681bf126418f93f1028e2864285811301be17d440a8bed19ce386c30c86a527a9205633686a30c22158c40a847919d2206e33e936e902b4f5466f45f58a160c7c9f88147025e19ec3bb85f50c3218445fa45f58cda4d0c5fa8cf103b60b1416d878f1fb5037e18f93f1028e04bc19c86e30cda502c60a80df170a31dc63886190ac611e482987f9105a20f440d82c30a4a0c4436d821b0c4217ca06fd40b0eee320460b86110ac611dc28583390cda0c7c498893323a6212c3f3882d107a3f8424d82c3059a037c1c7838707220c44008821b0fa617cc2fa843d887a1012089ca190a16126418f93f1028e04bc336813702aa4fd4089933f102a2fc48728cea902b142c23b869da7ea19b410e8563137a391a10ec7b91076364c3ff914719e9044e9fa850b0cda31ec6428949128a326461084770a4e451c2b18683043a1a743fd83870722044c3f488151b8e3f8250cc499063e4fc40a3812f0cda329c50c8bb31bf2329c630866d17b633446d98de898c319b433d8db11dc12ece6328c63228e1fec426942494330c7c9f881471bf204dc6b28df0893328647008bb318c232c43518611093231aa658cbfd26c233ea24cc6ab27da19b42b1849903b62fa45cb847726dd31ae33687b9248a48c45f4935919c1318650c8e011766322430886a30cda3064935851118ad2ece09b8e5894334cfc5d98c6b0a1619b450c8c61196219140ed8c75248a2fba658cc6b17662864630850b0cda04dca05915f21bd318628590cb0a16325c3518c3b8cda50a250cc1371cce04dc6358c3b0a1619b435185630f7248c44088a1903b62fc46c38b9e943304dc6358a1926ae333a61dc50b18f6326423b86a3262e0e3c6304bb39876186485d8bb2987731ac61d8c390a16356a61dcc6b0a1619b409b8d631ae630ec23b86a30c22158c3dc8d931961329e30c861117c931ae09b8e13267e329c65c866d286631aa653c1371c264a146539436a50b4cfc09b8e130cda329c6354d65825e051c6b28dfca3bb1a348ee93509157343c5cf8ceb115633d2912d0bf093d47261c7838d1b013e0e8e48bfe8d3b1a742734bdd97ba3c4244bcf83085115a63518507058a490423f86830ad104de09b8e4f026e225c72a520d83b64e528f4c1db13a30b144e84897826e225c5ff85630d4647263368cfd1c6e322c71181db058a11fc341928526ad423636f91130fb214fa702cd930f713796229935e9b67140c87248cb83b60b144654d7b8a4235ea6c9c2c50d0620526c3c2c50d0648926bdc1a10cbe35626b5c3810b1d359628189bc9ab3042426584aa9a9b158c2f94cd983b231fa665d301275d32ee351937e9973142c6d84c7fa6ae24549a84c758d4a1a8c5fa4c5983b62f4e5009350978b1a943518e4497771a943518e3c97730a8474849bda3d2451a4d9c1ed0b4122ae8a387ff26e51f6636f8e9108ae444a34ed3cd0979150e227853e847b1ff42f84137863e4f6c09b421da88a507209bc21d267e22ac11e8137191e37646008d031b46381c286845b058a148434e86a51c7a051c2448f8509fa149429d90dd0a8603dc4d9469d8ce21ee4918935708bb07545b74137847a22ac10e81370a0214349dc8bb91b6904de351869d026e)) (q (ReplayFast.packedGroup 6 0xcd410281af20261e8a0f8ca470a564394171866b068a19dc02f837b0d2221243c887f1097e0eb44b582c505de4c942cd81ed03e2206c3538e6f211e0cd401a87a3253a01aa45ec0b7016a17dc31b437b948e149c344852500c6018402f84770966425c1bd82e913ad0dee031805f00c2425c4af81ed11a90ba637186550cbe02dc0598023003e146427b84f921be1bbc0a681550826018c02f8f8100c2425c05b80a5002600842f585fd0c3a11bc84e809303d242dc8039091019600cc123837a85c724b417190e50a4a1b8c33b869110a221244138791122e444c4888689127a19dc17782e90c9e0c9c36d8621117a168248bc6770d1224f448885250972440434888490f222144413891d064e0ce448b892385960baa48ec6e30db618842d288bd8b9e22f2171d0e5125a19dc031806122260b8c89c91412156132442489290fe211dc25d42e38cee4394523868905c624743488923229224a2491d0e50d1224f488980b70166018426491430a7e248c80d8381126d452628592b0a2272444344893d220307b445e50f787a246e2872c68514e1438605b80a500c611bc1fe50df8166007c47886c50646053249bd2d5126d432e28593a6a177018c0309127097244ba829c6a7058e1bea823c7870d4e0b1c37d87d50a024f621adc0370dd60d6a822c2cb06520baa816c84b0fce48a27dac31d1f693fb63ae823127511d7630e8fec83e706bc3ae81f2973718445cd4be98a362fa26acc5211ab135363088d4c8c7b180c31e48a18c222282399c31d0e6500f6062803c9ca71b7c72941458a36051280dc51922013f3e338928c8b8319c42e048c580ee23127dec3db0072019a128cfbd0d52094498693d29f7b1f543dc87ad24624f441a54f838cde4382770c2b7056a02fa72fc5070f7115c62b892169ca71a1436a82a72225391e34486350dad38e607d92929c4b1444a0f424b8dc2092a70fc0d72549117636b82a108ba0c54078814e9c2b13144f14e0586ba380e14d92e0867b0cf419d80be9bfb143c2a24df3a646399a6f8c07b00fe13f26f5c50526e103d69fe80f49bd314342b44dc7891212340a94db38a4204249fd40f5a3a203d40184d23a6fa31942838c509a43090c1a3485d90ba34cc2838d2290bb140c2868d2080a7041c029442988b6142ca1084290c9221726b2c07f1ac936c66d891492066091c87f4db19b62090c126902c9b63406c12290f6986b142c2a44145828a30d26c3c2950536181a6b9c18b02a52e2e70f8b8b1c5d35961b880309ac7036c08c4d5b853e08fa687c5ef044133ee1be841099e314849d94ced864e1e263c482da99cf3f4c8b4820922593386338914e99bf0a8c0fd4ccb8a3612440a28ccb19a350d427e4ccb8a36318c27c8413028a483a24cc499270a37f265cc14109f103d663e81050286048407a4c73806a019a276cc731f2613b48764cb183aa085a653c1d522dd32361e983df1f9931ce6468c7299331434647c45b0a91323610782031f3d32267eb8c81a2da08248984c7d8a4247440188105095531ee0b7819102a531de3388fce98e7446c2768fbc86e70b541b940eb81d203ac3344c7189a61a6a635c1992409307660e911b041a3ef2633c12702dd318e28d84f698c30dc461dc45108212db65b681ed1ca530d624884f8983b082c10a8f9e90f719ac43d4c1998be116c62647198a3e1c6260bc13f0629302614d86d69803174c65e4bf38baa2c025f8c4790a0a232a5f6d06505b52fae2b1889297d3051c27e4bdf8aba14dc0c94b9b8ac617c22e4c5c91cc92e562e985d516792e2e2018dc4970f11e48d44a418a0a33ca4a4c67b0d1d1d461c78750928b302c0ed8c9a9263411c88548cba88e1e52455c6870dca13343fec5df0d351de63bc85050a0e36f23bccdfd0a22373a3a8c38d1b051a763c687ed2451126623c938888bb0cfc9f78310843b148425540df843a037c72741378ffa476206fc137043a037c72f8c011a06323c22e929e81bf4cfc06f84990d4608749dc8e2b0ad319ac92240df81be14842448bde893324c410ec137093208746448cb11cad087610e8bed0d3a184424c82f90ef21d445cb8bf30ad22fa23a8d36119f9087610e849917da1a741618c190cfa31f42b186a30cda1a44425883d08fe31ca34ec1371cb2126606f8751043a22ac24c869d1196140c678936117e9232e10e875101be22ac24c869d05864cfc3368fdb0f1e0b6c0ed8c7517351a7629082c30cce051c83584fd089e1a7407b908f0cf619f4673449991561d4409b8c09043a251406f85210cce2fb49fa8e470a061262455c751043a2e2c30c81371932307406f86670cda2faca058c810a0649aa3a8c0df0a422fb44a485630c221a8c10e82c30cce1d444558503172a19b49d2475197da252446594010ea1232e5208b868ea32fb44a488cb0ea12e7e2f887fd09d1252609b89490ac61844351821d0cda305c5cf8bf10d0630d48f38bf8986b04dc06f85210586199c7c2814709fa14ec34e8bd901ee4fe260bc1371292037c29085630c221a8c10e82c30cce19b40ed93930f724ed45f6c21d0cce037c5f5c52117bf3e140a38c348d3b148486e421d843a1a7472a4903a78e162a2b4c90302aa15a45e8469d8ac61a8c06f8beb043a3e0a089c67d0225087660b8bdf0d3a2fb410e4b9ba7aa2e6a5f6c5030d4a) (ReplayFast.packedGroup 6 0x223405f406d842a01b2134c26903c525d6014839c92d300cc042495fa4121d4a4aec0e3027525469848236929f19ec2ec868d24a64f7a4a5c4d7029d24f6984911c926f1a2c2f443e387c64afa48ec03300cd246633e867b1969245e016801707390c06165830086e701d4039900e856300bc0168372853b01d41408243056107160e2829d03f1240e2268377266d23c602c805b05dd236e2e385a291ab0bbc3f8805922b1234628b853509f1233615281fe8a6714cc99384f6917b22f43208902917b28ec34648ad81f6144c8ce42b381920acc03448858a4e430240dc671103521f6219846490db01440f448578a1e094a427c0f713c50dfe33184f909fa0dfca1a47f185d60bbc0bc81188f7f113c20847a5a3a212a23d1c40f09ed1dde165850f02b60ca43a2929b06011d8e0288d648e5b48e427347278a4a50fc1a44721983a3202385c59d0b2e4652375c283151d17e6119822901bd17b60c0814c82d705b40b541fd80ae1c820e4c1c903f90d5603e807904e622ea11dc43b06ce0eda0e6c23b046e0734302434d86aa0d3436245a58a32236a2b6c4d310d1151e94984b5a17e3f82259c0c900d10d6e102835a849307644e841df851217b4124857d03bd0ece2b7875c875b051c0bfc6670625045e285919c816b045c32f8a47016602940bf80b504ce492c4a383ad138e25c42598a150a1606ac51084b510161f543c387e726ae0ecc91443b58cc2197c1da44b58cc2197c35286a7147a264c1dac14720d60c7c42b43b38b0e29721d6c17f016a099c51540b582fe02d43428a2a816b1a140bf81170d12299432f82f712e2291c2938a3d0a4a02d4059806300c2017c1d690a7224e0b941d9834320d647fa1d6c06100be12e43b1909482ff045c1d6891902fe149452386770cbe0ed44cd894f132a1a4442587e7058a4a7c84780f7096a07c44cb44b58a1603ec914888520d625d435385690b0e269a1daca47133e149c4cd43ad82fe291c33b865f127e1a4442587870fce1a241da86a50a4e140c95c895914464d5c1d689f508c2161c50f43b5876a24fc33b869110aa1ed442587870d16045c4af935703a20bdc030834b055613b446a43b582fe045c8ff86770d2221543da83490a4a197c835896b065226321d9c06300be428c25c917a82ff1a2452386770d22214c40784b51bfa289c42487f10f22212c3c380010ada45044a889bf10da0b149ab908f076a05fc2a38a210765151e42a87b510a6203c2a384bd819a0d2a0bfc115065a25740bf43b581b6120c25e43b380820004031806100aa0404393872d0e16019c1d984bb1f4a120437543b3876a0ecc427456d948e19dc3488853101e288433b865f022e1a44429880f096615b22cdc4ed119915b652385450a1a272225aca47022e19dc32f89952196265c259c4c923fe0b8e2909042836f180c2094117836e291c33b90e505c61a44429880f022e02cc05b853f096622cc2a244b38caa0c8c371851b0d8a1b3433b86890d22212c3c386610cbe12cc27e8be9025e263430787990f0e19ac32e86a725263c543ea80f70436142c286860d0d1619dc32f89c913ce277c91189bc8967146c19180b7014a008c00984f51efe263494980f702de40a404941b78cee439452382e30d121a4442587990dc6045c32a865f036e12d4259851b18c613e486f812f117a1b6c1938335131912ce25a86770d22214c407865f0166007c0a684b309f112fe0999146896b12d4281850d13a512d633b93a6896714042a24369816e02d430e8636836f1b8c344811721ca19dc32a8661148e02cc00f931d06360ce47fd86db036e053c86583690a4227ec3bb89f486d302dc05a88f10bf218da0dbc117148e439433b84b30a024e9a08bc2e3148e43940db83690cee1a24348884b0fce1e1c25a85270a4a19ac08b8969146612fc4c5856d0d4e45bc504881b0a1648a42bf8a4e897f1a244b4865f096641ac28c88ad14120dee07d88de822f19dc3488851104e212c25a84b90a4e149433581170a16143425f852506f615b44e441178cee1a444288827109612d425c85270dc614943358117097e0dec2b6895512fe0b14353883d0ac2280a2b6c65f0166007c28c84f9033605321bdc67706f61a9c163883d0ac228ba25fc0010cbe02cc00f931d097e053c4da89fb0a5714840849390897f1b8c19c86db0c421a2433b84b30a3223344eb85cf0b4912ce32f82e98dde13da08bc7e71fc203ec08b86550cbe257c43e851b20d60c8c362894b0c1e0ba208bc49300c60184259811703da04ac89c41178926045a259d0bb03da045e0cd811686d31b8c3448a470cee197c5118959058a1a44425885110921e1c3f388270f220eb44fa850b00022564511817b0a4a23444dc85cf05d60c9c36d86210b4a168421f864d06d212741db92151ac50eb600089b10992273c1d6939b09590eb61c092d5143d0dee4c1852713090cd6163830085d31a9c2b441f1899242e20dbc2e321ca19dc34481b712b2288c16288d11372173c99982ee836f1b8c344852505c6291c872866b0cee14ac293852903e225a451982c521564c944258849064e1e1c3c886db05de06dc23b84b305d228220dbc34506f60a3c3f88001016e02d425f81b70df60da41dc87bf0f861f143d29263066a07d48b781d90ada17ac31b437b851e017c3538e6f05b6))) (q (q (ReplayFast.packedGroup 6 0x1b8c1ae89fb0dad05460a68151031a13da4b7c96f16722d128b4c0a1242d30fe1519286967730f41c78c3e96732ce44b78389167525be4b78b38a2b31a2436c514fa4f21b628a4d1f307ee111420851478836107c431514381764bea889c04d009205ba880c0a3015a06aa6c8c7b90c8e16226bbc0e7029d323e023920698c3039c0c0814e977b4f946e6492798c2182a2e6cd77177a3644621861b0a1a2fda2e4c9270b92174c2e68e5a8b9317247304c4b8a1a116c6258c8ea1cb076485782e0a1bf0c3427950c18c3a08c418e827aa17719c48f74249871e092285bc38f0e1142c632391dea15f24542c650a580fe0184152934ca0f301fc22792dea027373430b8e3e9393236c1ed8fe8912f141c3098403112e27223aac2550eaa0b6a7ffd20b27ad3ff623b838f0a22126a7f8c5d30b213f9630e82310c1504c618f867502612fc6352866f17e13f6621b817d0e3936a615392e2924f249c6d48dae9f6715443af4cb980720f6c65c4faf80ae4b927d6c1bd2355242e01c890a9f53071492c827a9f4f0f5465c490b87b6242a7d2c5931b413e8e21a83cd24e53e5606b844b1f290f0e1b783c29f43187413e4f8d9f1a3ff23afc44f2025180636786010cd101ae10484b2800f1d7c93887c70e0a0ee4003806a9a1f0a346874f9ba61208fa7cac3f525dd3e4e06581fc949f13c41788a4e9f1b04ac7ff4f8982f236da7bbc0d51fe13a8e2198363080d36de03a828b251532e606580689913033423345ab8b563a8a1e1c3e70785236e46d8fe307aa46da46dc3cd07a23fca411c8b11046158446d4a63863a298a638c51b19712cce23f823c9217032c485887c82d305a45994c1d81864c82599c047021d2c1e025867506e20e8243ec41b10f9299e22a933688cb4b042324a658ce60bdc78548078a1e201a006c00d076d081e1039105226208147eb420794ca08341038f9294cb43b41098f9e94c748740c5831094a3307464449cd81e205324e0cb0727062cca470c61b04b1223630b935290f70f541e68fe490eb144c28a8db6803b21d400e48038cf621ea3e9c2530a1a142c4e647438a224ae2390c07f00fa01ec18a83190d86199c27e453181f62992242d1d3246a473a11ec4030c2608f4272401d94ea02c4014801d242e11c62e2840989a63c4217dc50f23f1038e2e283d721490076071801d14e9087e05880ad2696130c29f401d8b8a3c44095801d015a02c405180af111a087c2e280af01460afc39088e8843f171410f81e109b20bca10fc33914b5000e05780ad00060d0a071c471043e02bc01381fb01c60bec7d7859514c50bee2e2859905f5038e071859914c50bee5288a671e22134c4e085d711c1038e01280ad015e009c0fd80e302363dda071c0af004e07ec03f8fa706ce10ec03c8f4d00f63e2403e8f9b00ba02c4056806f01c605cc2988fad0da63e8414582fb1f56154429f84d7027a1d0c39a87d30e46102406280c70bd63e742428fa88a6301ec7c4817300fe3e9c1b3843b0052005425c84e10a62200c3e083b707960f3c1ce8fa294b701f403d89c4944701f403d932c938b0c6c18a4471843e29d42e28f110dbe1a2405880a3005200542e28c7109a20e742388f69138921c6344856f1445087e52d8a750b8a087c4ee42df857e09ca10fc6870b2602bc03e802700f617140fc85bf0cca087c43881e0843f02bc01381f91f4a005416f807d1f66081c10f92912079087e03e8fb3036a01ec7c680791ea202bc056824720f2087c17c8fd894b73e5452d85cb11d13e5647080af002a009c0fd8fa5040e0b7e0f38f948433086416f50a7805e00b416a50a38d46184c28a87d499b3184466c509d8ba619ec94750978d5a28262ea8a08a123143c2858ac8a11f08c418e8733012309ec068809085930b2407c82dca0533a048148f36a087114427b502987aa3cb2809c4f52401401e06580c91de1321e98185ba971319f494193568017002c3874b0d961a321c0eb8b88873f01448f8839e97f74edc9cb8bfa8c9f193c16d4fbd8ce617a25c1c1d717053e0695a88b09477186451d41f5850607d278ad30b00d539be2b0933c9c1b035413e4e0581963ef265dc6111975380e70485c71c1937c62ea8e2a8cb31aec32c80b11be214fa5cfc6130806141c5cf4cb18c3a15bc30349b38d0226ca649d131215e0b948c14c81a56632c25ccc18703024c725bec3390fb24994748831b0dc63812589c56f0c56181a547c329239e0d1c10d932894cb144c9204a5d8cea0c940984a4f86fa13c420c4a3d86720d7251dc1db117928ce858911e945f08b490e4a238c5616e2419c0191065287e353868e920f0a8c4834a0983b222f24fdc4571c05279e315935e93bf1a2431585ba924707b449149d780ae016402e8f8093a719d428c86c493a31afc36182788f4b14843d249cf809e12a24e4c47f269d0f2630e8231062a0c4433280f10792182a4e3c24d018a487a4dfc521095d1bb622086ec937b030c03449b98c6e115c36c49b5854208fa4d3c68103da4112381d1cf06521c0a4cfc38b0e11266e06b855c932f19bc28987d4932b1b94261869a930726144c18b7a93272dcc58981db1605262e0ea81d7192526164c2898b16e126364c68c1b03aa2e624c6c1d903ae2df24c5c5c716e926162e785d51cb5260e73085cb1cc925fe2eb8e60911b) (ReplayFast.packedGroup 6 0x237c4b852b1864e45644c252a7833a043a8bfd17f00c20b9489652a58ada270a951c06109d94a4e03180610ade18ac8d651d9841e3eaa8e0c235062d43de027943ca0c71874118906f062a196c33286c50d921d727fac48920c52546334830f12a13fae18d833927fe47624acc67b0cfa25624ecc53b0b490f4e1e98ff521ee4702150c6050c160a844a843e1853e0f821e9c9d907a63faa948d0f90d3243fa8e5c5cb2395248e29084b081d719d407584a50f551c0619489230e022b7a5fdc41d106d2c365fd8b0ca51b4d1c733514d80f645324bfc97f0bb32e546d285d916e125fe6d7897f16f540560388077202933ee278844f19f518a621c82870c514a2618e8310a50b0abc60552818866107423192c1011149e603a807100ee40aa939c4c10a3a12c2935c05d08824a228f2d1e50a7d48ce248848f006147f66888d75065234f28f2c6e10dad119e21c8466a34b1b8452591bf0ab9460e7f284510eb9012602481e6950b14345424c778c2e31da8bec61d0aee08bc303514b863a08c48fe4897912e2b1c2878dd4836f11440db503780fa40da8a3c07323c927360c5830b139915d62ba85770205427619c909b86360c42827c05900b6426a385d1a50e1644c280cc575081e18322fdc6630bf613f2806c4410ab53e6e36b89fb0db137ae03a82812515373e8be82dc9977186430b8bd6990b45a42e142eb85d60d22633d0bf2031309e35286a7184d312e3368cba980319f483b4bf9850a00f494086f897a719ac8064bbd8a4a37f22b3c62b0acd2e2e2e98617228d25d600a897495bf19e42e7868c8dff174c37f887a95b315944d94a1980f209ca396cd290c2e34ea087c013003e043a180c72d0601043e087812c93c71a9c19491f8904719e441148978a1a145456f480d86520c023fac8bd253e30023f9c1d917a51f2e8a587488f9335b43088d70851f0a3c145911488db14cc23646b78bfe13da350cae3192238249988e6087c3198432d86671f350f161e2866700c60b441f0810313c50bc631582f087c30b441e2866700c6040c9fe84ad21720f8225dc41d18390f8625d83e08b9b054427e44bb878a1994333810b209e12ac3d093dd0d7e18121f0c2d30cce0f14171804f072e014402584ab242e1afc36180bd015602ec08d814f025a06ac1ac835104fa48ca1e2c0630992485c9ee8453078a006433091b30d421b721e2c5cd00c6132490b80b102061e842298c61078a4f7426584c50cce0e9445b86b30d6a159c257838107c2367472c8e4f1c46427472a43e18d6e225c1f0867b08fe149c25d87f50fe6214c406868d2306174c6ed43e19b86116c71585d307c21f243e5881910a237aa44bca13112e2e2c6258dc4912f379c733852708b6225a35bcdaf0a06284c352866b0f7221342b491d31969173603184c9242e02c40818453078a4f743d086610dba22dc359856709921e8490b845318c202ec05e83c527ba198433383a5236622dc35986b50d6e12bc1c085cc8d4302ec05e80b127fa0d0a081c103021600c22e6c4cb099213141ce805100960d0c184830b190a09ec6338e37177a173456c8bf91b9e4fd435045cd977a28642e6869110a21f2c1f085d31c7d48ce9ff9232a3cf15bc8f351ff8c2e47fa8dfc0d7237d21ee285937887a70f4c43d43c9863a0f22036c0c900d914ce28b8532902b10e440a4c5980563162866c0b9219941062899040a4c7143c0ad521f84124bda751c41b1d45485628e9214a09f132490f42b981b20ae24efc56f13bd2476061891c8cb302b432c49bd806626f21d1c44507452d163708b4498c31464827416182c231821b9c07106e5117619f845c885319bc214463b8d4a18ea5e9c61117a51916338864491fb1a9447e4fdb8cd63f6a8bec66f25cd167e33d859e99971a1c8be4c59802e332a30ac61518b131fe3088c7e9b2719c46c94fdd8c323f72866c33b2199491e2859246a4bf14f49b252598a364d52929c36f06f212ba4e8c1e303ce06fc4e8524b819e1d62642c66b0ce23212297c0cf0a5d1eae02687aa92d309144b45249809646c61b8839c93930a843018f128e4b05f439248db91b627248d84a25944a463a8e2c51d09861b942ae41ff854607fa519c50d071e28ca8a3c66b0f721a3c4088641112537ae8e2889289cb20ec6f587ff228e1392922c8190cd6143444986170c8e1f528c5d18b0d252ce63718b38a4734ac485552358d1e1a3432388faa4570ffc92f83fc89b3177c26c5223891214aa90fc10b072e12b290ac4c3095503be28e84c301de0394255520d872a12a2905c4c505c5481e28481331195481619f8314a3ff14449b651f18ac226ca8dfc44b1b5127264e491bea3df4e3c781446d933611b42ae49c78406271a8edc6b50d66182c30486630d8e13da12dc0830a2a476c12d51e983aa075c64851e78c56159c306861d1d15477e18f851b028e48aa6c2c66d0cde36122b9c56f0ae608fa430c075254517c62ac8860826f100c09b85f0a3bb1a140d050598cde416259ccb390db10bae92482eaa3b30ce459c93e8a37307643274a3d8dc60c6c51e42cb8d4e0b2c41e464f8ce21f94357881d0f1e193a8d4c61903b620643c3864f8c9e162a8c9d1c91b120e2c6dd51838a1a4eaa8bdc3f508d1194e2b0867f0ca52fb61638beca2db16bc4664b458d1214dc31986d49673)) (q (ReplayFast.packedGroup 6 0x1a2433483c5181e21c48e985c511f507a613384890a320254257804b016606849c790c10d561aa45fb8bc68363068404a82670912385485c84cb0a3212bc05986ab0d52367c6cb81b1271e012c62290c117ee2efa0d8c09504ce122470a8cb70002025413384891c2a365c85c84cb1b3e068428c84af07024d2c33a80b30d561aa431c91d30dea212c4268d9910323644344856f0b8a19a4438925327f9068604a82672172132c3518dad1b1a42ac3518da304ce122428c8095095e0e0435586a90c72212c4268819251a364204ac2670166025417280010d0a1b7c265851909121a6c9a586750aea4e7c33484fd0616081c74841498d0a1464261852282170004135409584ce0254072c519091214d437084c508d9025607b82670a3212242a380e50342025427e40e58002099c9a580f70a8e15d428c848901661b0407284fd060e182a072c267024e4e7a04ac00104ce4d2c07b85470aea042c0598149028e122433a86a3034231847f2853b046619a4168830b061e03948ed860d08d20ba4315809503d217242f080bf03f63a8479c8ec11dce3a5478d8f350182413c0bc843303620a2c12388608467000413381a118c214ec9a58575021602cc0a4814b0d56198434486d10d9a03941e383110c0a08cc11a820103ca47d42e480bf00623d2476c8f1b1d423cbc060835f052605e42ce926a83430004133934b021602cc207810327fa08d40d083108a8f1aac35186a9192e45ac6d64523800214d484491a508d506860d083270d561aa46d7837586ea3f6a0d0c1a11a850ece31583b288d714d48d34369a16e42047fe42e9867e18c436b42078c5617920d0c6a51b2a0684059853b05ca0ba417a820685d3000419c8a5b1fd628f433092e104664272103c0b30672296c0d0853b0a7a081c00086e3034604ac05f8f411c8e179a172c6a31b55081e0598339040e1a8c37186890dae18ac6d54207800202cc19c8a5b0b920bd45be41a18166099c10380b306721b8c93286db22b24b5c98e818906363fec10081a109aa3cf478b8ed51e563a7425c82e51969099e3528d94840f4fa432f851705d106863778c60816f18ac45b40b58c3a1b12059c6a71a390296926854880c7000482f906b045a48ca030c56f0c56181c35988b680bf179478840438d4a47aa009c0d522690006021801305ea010c00986e71222291c1338525016a000434f81a124ca0ce42699141135a26c44bc854703362222011c1d1253d004e00988e48043185c2cd40138026270a00fc61321d5004e00980210a32140428d801f12e2251c50a88b900c228aa00fc959003e24a4348884b0fce11dc24d893f2662223c1c788a68043244401080b50026017c05b80a500c6132401184a708d5017e02180131222066c2914021802624440108a2b12e2251c00985010086066c02f88b909922854030c47701f6466a010c0b5148e25643488853101e010c28086b50a8a149436c8353254607444b5929f127d007e4fa892d26622262009c911148e010c05b80b300c2004c01089ed0cea007c05a81e72546081c2e284c903361b8c877835306ae40d407b86d90dae183c30e853f06d222cc2448a6e894b10d42ad402380861b8c05b80b30045007e48880b512aa280c4f68043016e02cc26486e314ae178c9498a69003e008e85c8351118d007e01180b72526104c02186e3016a19d452380b3003e03dc08484a51166297c29f85cd06721b5c537c5ab058624fc920863f0d4641dc5374a5f8086007c01093e923660b542d54a57922227b426480b7014a018c235495593da24444aa4a0393da24442e2895589924382494c95512524a7c0ec8a029467080c7394a0f88be49b24f6ca7112222564348884b016e02940318023002611bc1d083f90b8a283c52b91ff13d9289e30e860693531a94347405f8086018402f8ce7215a0d4c8bf4911834e010a475c519213d21be26b84108e770ca469091ce8087010c4e1459b8d4a397a128c2c51801067e16286a52481010e021819f14be010c4b5812b05ee23944f68a57127e076430b8561058a2f720cfc2f709a6177c78840998132019a0b4c6e12891015630b8a328087010c4d48fcd00aa05a449489f5215621543da806106960aac4aa929f03a2166a0b4c9c30166029426490ef021206aa02acfcd02d224b44e184cf033a43bc07b895900a905a64e184cf1f9a09440b48911135245fc193819e84a33f3433d89c3099e067487780f700a905a602f90ac80ab25ac37089a91386018c16288df20ee1e1c2e287ad07fa0d2439d92b080874a9402a89470086291c24989c3099e05a2087c3290691010e02180551259010e23b850b2156212c3f3849d2452010c429880f0a82015405980a500be3df42a482511c0a1c1c39481ab02aa0bf407f80db01ba40140b1908a80ab270c1e592a51352015408780fd1e12291c28588eb1f9a2564348921910a6215440787b50a920d2421b80cd02fa0a14513825100ce1c14437871c9f9b4a9453848eb80c2288440588130f0e1ed41a582ab1efa25c49ab81d109da23aa7bec95921953c2607b84cf21dd0946031805f1efa12e47e6416980be4a9a087c9a9254a270c959866f09260f2c02f801f025a043c0b48155033a291c2858fd31e1240ec1288842a5674acc8ce850b099e291a959ca2b099e291c7f087ef0f1e) (ReplayFast.packedGroup 6 0x2a8c2868aaa95bb4f3c56e4c45877e14fa59cc4c920352cce59c85131665310e16280fb071e373a620c67b0cfa339235bc5170d6d2af655e82748943144c07d84a08d6f197435b4c3d819e09e2607c5091c7d2b1e6078ac70a0e2b5a607c5150a123732600c535139a292a5fbcccd1bd233a2071c0e31ed23f7c1ec8fe697db32347e883d7231d2fa628a850919852b06568850715812f7e94f8b209793075494f4bc78a223332537c51314dd2f0e2898511158d2f066698507197d2efe324849a8e8719f43518ddb13f21d0a5d1c6a70d462e8a35bc6630a6a1adc2354bb794ce455436a4a2b945614dc49f4ba59aa2186c5da4b7d96fa50b47004b7d8a1650c259ec461093614446e64b39967e14545404b338a2229fa561cb5716224cc4545471f81521c7a55fc0df03552af69958278957702ac05d81aa94e314445614a6f81f64162440c395110129a62838563166527ee35389fa839b073430445bd8cea122433445718b7a16ec229857094bf09d40248278939f273c2554a038912280a52bc44722d1291e30b8515257117f628185fc947b069445c425b8c36096a515c19713b1148e28b8522942b144c2828ad0927f1b8449f46358c6a18cc05f4a038cea47ba4fdc6a31a7127d670489ed2122144c56d49ed8d161a824dcc31d1fd926d6162929891eb03dc4df484f8cda4cf2415c53d24ca062c2d2481788ea213a135c8f509d50526135814923ba27b22e6c9b90dad0e7640b882b1a9905261ce826b13da173455e850f0a1236740a48d948b9b26d44f68f110b8a02546d28c4d167a17348dc49ed873a09ac55e89ed0a1e14246ce80e51b2927b66d78da512fe025441885cd0d1d27660d280be938718e4255493f927e1b521c1c48921720e0c46849b59a8609ac6d289c30b9a130c3368095136a1d946ce49c39b4a09ac04a89b5098a36bc6c78d9d0a1e17342b449b5873a2af24d8c3b10db5252626281aa923304fc45945e78a4242e4255848d18f50cf637183531259000e001833c873b066c135839d0bce1b7c0ce81310c1e02546d28d9d1b0219b42868919178e32f43dc923126b2313248cc19d1b3a09ac1ce85e70dbe36042868da50cda363c098860f012a18746d58c4d0ac61ee46ac8cbd08ea364a450d3fb0325179e6d78d8f0cf606746ce8da5012a36042e6850d0bcd1fd6290814718a6276413390dc8b234f6440d439d84d614842c884cb1ab24f0c788848b070217141ce8bc71a3a3694626861903b62fb21cec3250fea13cc1ce485d8d0a24fc9af47f58d0a1b7c9328185229d16464bf819d04d6369445085911b5d0e7687b839c8b2309ac2448fcf033a1a4c424884b012a24642e68591275a25241c087f50afe411c42e48a1821236bc29084af07021646349884b1032228404a89190b9a4eb42c881d10d2621543da884b0f3226c419289c30a1a32cc6bf8d19136a34fa4e1cd1b1a8232dc6cd89b58c3a2a3a4a4c095189e31044a48c450a06310a4d8c095280626c451d8bb70a1a2efa4d8cc450a1a30f24d6c62b23c525e6853916892e3198c3338c8492d70ce437193e928961b5a2bac51f0ae91d9642b944105f503ae0eb8eb5055e20843b291ca800300040754959800240da4aac0012299251e0008fea927f00048d247ab80021eaa496c0011f35040e0008102925300045be4911800246fa47dc001167123960009078918f000493f476380021d8a45cc0011b511e9600087a491670004770433d80020cf2453c0011c3d226600089fa911f000463540f5800203d2444c0011ac922060008c7c90c300049fe47a3800222023b4c001260d1d4600092e08e13000490146e780024282321c0010ed1064e00081928b6f00042db40bf800202fa018c001006118e600091d08c1b042c3ae45fd8a4e48e22f3d2b91899173630b8d808aeb00043708bde84d709ac6c44547a62e190c9d6426b9b4a361404a8d8104d614443dc87e91ffa363a236c511071e01543208643103e1c221e2d1ff223d0eb60ec8561058a4d8c8c8435f8b0e16048cc4307847e26d414f86d685cb21c44ef91f323cd0a2e2b7862b0c1909ae30b8da484cf0c74831424784624ea47f24233863e0eb45f44095812a0b92059c31f09dd025604a8d89046602546c482670166313418f851b028e418c6c78bc71b4a360465e9359217e3ff2119c6ab0c96192455e8c4d01f64d22103cd8b0ea2369a0f4c00124661e8c01841b1a10a49642fe905e83430c7c849409584ce122428c8095095e0e049a5867501661aac0d081b103d2091c103826b05160e741b88da523be318427e8233157614940978d7d1bfa441c9cc428b978208cc5e1426b80021a242b7862b0cd20b4416993fd1aca406418784fc840f02cc13386750a32122404a84af034207a412390b90996081c5e442478c3a08c482691b123b5081e13380952172132c6278267012a42e42658da70912146425783810c961aa43238c5c83d3068413380952172132c2448519095e02cc9c7804b218207a46c18c4f1b4e2f240ed8e8701062afc18f8147282107a613384890a320254257804b016606849c790c10d561aa40f48bc1188e2e9432241e984ce06842448519012a12bc1c081e9046631242b7820684671aa432388b10b8e23ea103c1e90166099c00d81a1012a122428c84af07024d2c33a86a90c8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283a089cae115aa2acc64240ff8c9a127a02ac19d092a19f40f8868d10961f9c0aa80e10cd601544f48dd31bb237044f2850b08ee48a41c8838709ba1aa42bd811301fe0b3441e44dd8cfa07c4346884b0fce374c7f080f7192e374c28589eb1bb219f40f8868d10a6203c9ea88fd0d4e13743a18d2680ab125433e81f10d1a214c407884b0fce0384288861500aa29547148fe101ee14c450988028c2b38847fe8e4c8a6327ec3a18bba892b038424a8dff1b7237b45a1850d192e283433e81f10d1a214c407884b0f0e237c2b480f70d4e37e43a18d2c892b03846f180e11632284c084867d03e21a344258819109a50243238531190a267c24a453193f61fd45dd44958702121e9f08148890703846b8443d80fa01e413d42cfa49609f2166c2cf059a4a521b2ce330a122b6a07fc7e70cfa19ac23b913b107a0b3c07f42ed88fe3002070c2ed0cfa12540f8868d10961a8c24180e106ca2a746349071132d0d9633e868d10961a8c3088c6d132e2a82070c1f10d1603841b286ad0d410d9635181f101c20b1429840e18cfa1a34425878711be2e2402088490f220b1447888550f6a20b43cc86a30c22158c94790b506ca18540e984872572206c52382c90a120384240810f12021bc4195876b0fa24b2c6a6843d0edd120e2418c9109060bb40f8867d1a35120e0aa82ed092a07c435583658cfa2ecc94780450d1a212c41690b50ac6184442487910f321e1c35182c511be074c95c881b090e23c41b2848109064a5a176c81705da0674648867d03e21a8c4fc8a13257127e633e868d10961e1c46f80f709be176240bc2ed0a3a131433e81f10d1a212c3c386a30c22158c9478817070212c480d810928121646550850919050bb60f88591192207c42c889f8822b0cb408a82ec93f319f435189f92572393c2868dda8b2319f4346884b0f0e1a8c308928f0b222e6c33e86110d461a344258787251e16441c0881927c22faa40bc8df102e206a559c38111d512566bf81f1092a2ae254ac689158619a224acab71afe07c433e868d109a212c33584951b062a542448ab3214614246a44ab39566166c55a4d83892a359254ac7871c2a360c07b90a311be2a526c1ce1501ee237c6184d818a6a470a55ccc390cfa1a34425878715720dec6ae4ab79afe07c433e86a3156e12543474d7f833a35a424a867d0d464eb42868d5099a3122466885a49afb335c6099097162d359633e86a30d1d2d0e5a18e069a87381c5aa8d2183b24d5a68ec50d19f92e6e5508b9b19152fbe1578bee9a37346c6364beb98be2fac0a44d1b878a317a627c209189d2e6e287940296ff4e0c4e081d716fd1cee9ac873a959b2b3457044dd83e238d471e846d1b95136e54d9408892b184c6a844878c22474c42486a30cfa0b1424a92b886cb4d64070c045216a158c351867d058a237c0e9881b11e20d9407086f70de64b7424384db09ba2e6c3b7880d051a4b2a68cca9b0fa933a63098ccc99cf022c05f4ce58a1a5022551cbe91546166c5544591a81214042c84cd38c7208b449a4591a53e0e042bf859090ef19c482940038672000a031c87700c5119e06684668e0319e43804969818625a2527c63f149d0df6227837c9587198456141a18a360682123c31d048d17ee35f85fa98b300b462c4cc580e640521f0c30907c1271e3388f8085070a0c4e34cc38d4e481a659c6a32669249e4938606990b19b46c841f380b607ca22ec0b908b910a61c48428826f184c09b46538cda194a527c6a921610df61be8a4e847b141c11e4c0f8c3a423a376c2910dd9300633893628dd7082437544b78d4e12da39dc73b1a711856162861495a30e2471284611c2d25c632f8970959b07c456283c515992b0e3338c0111a112563358563251e125437d4ac18a06143c56849f58a1214546e548118cd61ee434788110c8219ec33e858919c5173619c85cc8e87146c0d0808d0a8a149403146ab9cba38243a18c9083e307c435586a3142627d45608de9158507c60ce81f0978703dc7b34b199caa14346f14ac3969217546ed4ac19be22d6a54cc66b0f72213485593ad150b19f458c49f59786393a355ce5d0baa2dda0f8d15d03e2323435586ad196517666078ac083e31a2c4c181f10bb22a142608c8d13ea284c9ea49f593ea2f12542ca85191a0b1435686ab0a6217545994a85991a2a142ea8b7716ae1a8c2b1811316b52a167048ae301f60dec3c687ed227638aa089c477022527d634485228b071b8c19c915883e3225c345915f13ea32142ec8583191a4f547b38bc501ee07c24fac9f50baa2b0a538c6a31cb921d6542887514e12a5e6618a990a222a5a661c5130a2a314265eccbd159a14445624cbd8a2614546dc4cb799ee143c5564cb5998e14545564cb3996a32cc6ed4c6b98d62c82298ce090a622b8a65ac5d515162d2428a93d4996714545714c8d9a0a17545904c859062393c5718e5d0a1e1a8c50993ac970f4f546824b3d970e2cf2250c2c5094131f633d867d19c531ae2e78d0898bb3fd490e4bc38baa2daa567cbc31b76145456745838b06184494f8d0c989f0a0c1594c49899212ac264920d0205311e33e86791a0131068b7935719452d0e30b8db895974e046da85071be92aae33c8c40950b21d45654a7f9556143c28a8cc48e4b2a145a1850f14fd110e22187249557) (ReplayFast.packedGroup 6 0x2f94504872514762bec5778af30cfa3f54236868d154603dc0708af497cb2c4454d8b8d15f3075c4fc4aa394761a3c3528af894ff069c63e8b71192227a453f8c0294c72f9468240178462303c0968aa3002e006c4758ce50cca298c8374ce59fca460c2084c7195c622b47044b698a2a2a2a5aacc711fa9165e33a8596938b2da45a3846d16a924661188247138a26e4228891899a3317c645846d18d9165e30e859693f3293c4fc868e997b130480d8bf697e72fcc6014a37922a28da65dc38f18bd328684b8a96993f429c3b8407b80f601fc27d4c9d864613ba63dc1d521f1014e046805298eb031c9404c7181ee137a5dfc7e7177d21de23b8876988b148400b810d18f5300690b85c297fb2dac2868b48846b08d407a4bf797ee320c2cd8c5e97ef2e3430d8c5e913b03ec44e90fb0d192fd660a868e97db03ec912837a97d74cbc6124be9a146325a5f2c67d25064f5a53fc68d10961e1c9eb93df14fe192c3474b6191d62d82493c231124d2f8629c80be83071b0c13e412d981e012c860411b825a060c08d4bd58c7e3e425e3c3f309a92efe5df87d4978309348254bb3845e249a570cae116f52e8e3538d2e973701e44018db106a92d0e2b780610cd10b7e03e8079014602bc16f406180c233ec14540bb8176104a39dc73b02911c7e38f83a69607112c22486da951b2a345a5808316052c6619f831095c34a146ba4add8b8a277c4c2439d873a29b2531ca63029d2b6e071863187f20522317c6310c5e02fa1dfc6890c5602dc36b83bf25552b5634488b70dae16e40c78c44948f15bc30e86890c56291c2b391f30b852b165628b70860f4c24183433b8dc60cec7234a478c5607146588a46952b2e7430d8ccc8d6f122435b8a94950b19ec54243bf8c5615bc1df844f23ce46b2566c6171b752b2630b8ccc958b185c5a44ac3958633ac33f8d0a95871a043418e2c9583145c29a86e1025615721b2cac106c92ad6370862b196202dc0b4822b156927fe52389de8d571aac0a4420793fe081a4f5c9eb1bcd28ae2678a2a95731a943538d16956f130c43449658702259255ac539068507ae8f181eb0dad2ace1cb88ea954f14f46384aa3981e011c8604a9d9c9e185c6ea4a93806e3e9a52ac3811f2d27e632089f8948f15bc31586891d1601843038c3f27d529163368e6e94830c440c5831693cb2794605483d907a3d5a512c63f246928560a3851b091e103c27e4a07940e39823a7c7e51f064c5c40e874e941f283c30b86191795281e30b8de68123024413a49ff93fe281c7054a0f97c2186c6da4a0d9c06384a503c389071a37724ffc38b071a36f24fcc66d254127d635286a71a6927ae1c78e1293d332ec601861b1bb5279630c8e60933f0e2c1c68bca8d5717843554901883a16746ef483d907a415247ecb6b08b62d221efcfc522f20f548ba43d987be23f41ec83db1ff123f67f983dd238d221622a91b2907b0f54825482d905a3e7a374c3cd0291165e28e86e883fb3e4c0fe80c3207116562ca85970b32465a2cad1270b2a44ca416d12707aa44aa40bc6070c1201fc085481181c605221efd1bb236e0f7c7f148039006281c7cc820921fd200e89091d921e11fd67cc911107aa443a3e8c39907991d0e7d5913907aa44fa2d8c5b122d11cee90b88da87a700d40198f8c81c7038c1e946ab97da1aaa1e6ca25079a29147e846f18cce12b2355cfd7233e0f548ca46159dc64b5c9af458988b6379a1e6c9ff079a3f2a298c0d708dd148e50a8df50a122b2226ecae3026638fa24fc48919a20dc427e44959a960e3c6ab40e195660e1a02ac0551a1a01540708d04890729045e040e181c2120c02a81f1092a2f1c6be4495898a067424a86770cf6148c5f48aa6892b1ab4335868d251e21341c0901b1545120e02a80e119fa1ab43518bf68227327c6508ca308da3272070c0550d4633a40f8940280ab19f40f8868d10961e1c02a80e1192e0b145c4907701ee044c0ce848315c20dec70384c50a3a137c2588bbb1c7a0e04284933f1021120e16281f10cfa41dc07b868d10961e1c3358a3b15260dec5f284c50a3a137c70a84b117ea31d423a83810a1220f42be88108227038402a8c9709064cfc24a80df0225125699f81f1171219f434688550f6a212c3cc87870e7607c45fe8bd5174633921c3c84b109a206464242cd9a422a2202ac05501c20b3433e81f10d1a212c3c38c97159a0dec6a142cd859a19f40f8868d10961e1c0708c9711be03dc02a84c50a3a137c25883810cfa07c4346884b10322134335849513ea284c0f88387102112565628ae100422b521c3cc8517750b3602a80e10906284c089c67d03e21a344258787192e237c5c4804110921e4416288f110aa1ed4429880f103221340898cbd159a0b241bd8a0b1bfe381c6f68349190a074c08a85450a920cac29482cd1b71044e33e81f10d1a212c3c38c9711be03dc429880f103221340898ac51ba637646e0850f190a22141c088eb1b95044e089851515b9044e33e81f10d1a2134335859b10961e1c64b88df01ee214c40788192812191c089838711d642e41c084c90b12052464c8e4c870f19f40f8868d10961e1c1649409109a19ac2cd88df171201044248791058a23c442a87b510a6203c40c8e1b283638f451a8115069237f464281d30a920cac29482cd870a)) (q (ReplayFast.packedGroup 6 0x246622b931491e32dc41578c02859f20fc16748bd987a2af23acc4550eb122b67fa8d771c2908f62b2823c914313c429f48978aca32ca440c66f0ce231a243acae901f63842428c1d91705208e0ec92ac8b1f19b42c7481f855e2e320ebc1d724ee2c020ebc1d703b62c423d3c771082d1e96290810d21ee26fa3c1c10d15651d3e72c850d1bcd19261c68c50840f11a41cc84d5040d163e3a786470c92207c2c74207840e46dc2c4ce590b1236ba392c53b017d1be63528c5483d308bc0f4452b8c3a4f84911852b072e198c5d986388def023462246f3817a0a9c60046b7a55a325a33cc07d1431190644087a483d3146c0a281e88beb114c22a86da8b4314ec31988b68b3f24648a545918336043a2c3c02f2301137e0f180e0870b2c4c0e289de865b086c58942d78ac2167a166c62b0ade2b52164c2cd155d09462018b7683a7074445e8b891591067e33e89b50021043e0cf85d5021e2d220cfc19f002207445c4801103a22b2445e419f98be043e087819f112e074c008419f80220744087819f03a614542838641159d074e0e886170c89067e30b88bd0ba60524954866b15ca342428a935710ea1e2c3c78e03103a1abc0cf86471ad5043e8ae8617002207444fc851515362a5c33a801103a24aa44fc8a9f0d6e1642008c0111bb600440e982d704a20cb4008810f1bd2393a128c38505ae00440e98dd1021e31c48b590ab01ee214c85c880f0992052464c8e4e83a7043c00880e1059214541c281d304a22e1c196c6a51c7d094637080550d1614d405b898283a70b24008810f0a2a0cb4a0486a51c7e043c1648515070a094407b84df03a50e160088c90865b004468242d7802238aa0e9c01113d9043e16b80e100aa0cb40e9801118fa1a4442a87b51a0a043c69d4337872e12c2196c0110d5a27b216bc0e1002235b2128c01104a232d445042c980222b8a0f9c66b0f5a1ebc5ea87d483a7005c4f440f99f6a494439940e581f60b842c390f48023004407c909701ca317a07cc0f901ca00442ea80e100aa074c33e868d109621543c387b51a4207cc16b90c10e660344155930f05920d1a16bc5d5170222b457c41f38cd627ec5f241d398222b2450440f981ca00440708ca50cfa175461892831a4103960088617141203e46508a9b0b2219d435b8489133e03944b292d481f3185c00885d509820e2c1c7838113f2282407080550d160bdc0a481d30cfa50243468f0d0bc603e44d481dd87662ad20e9c0e100aa26346098017181a1a9c5fa401180222d2204aca8f164d004607080550022171c5b4915d16ea17d43158add17e607146584011865a004459987250a2a141c53d8a830cfa2d52008c32d0c2e0cdc45e81d303ba28ec070868b05ee015426088a107020e3c1c583850afe03dc16b85a1002219f4a04868d0d4a1a9c735809510921e4447881f30cf223ac9398b5e8cf32ca45a88b4f15ea1b8428b861d2099004607b81dd1476038402a8b1702922bbc4759273002e291c0088b1c8b432a0453d88eb28121a94541433781c20cb402a8b1501c229f428a86171476502443a8af10d4e2cbc00b8b24865b0cb428a8a78865b185c2608381071e0e2c5828149161250243528b3916150b2619389b883e719f434688550f6a212c3c38747059246143cb83490dee1bcc196832b0f061cd409e86f924c503e63528cd11672320a008c0f703a628ec07080550cf222c44e3884b10a2215435286a70e8e209c3da8a4f150e03e43cb834903e6208c2d0805d08821bdc00887a70f8e0cdc91c83b6950f2a944758aa8949f1a9c3528b9719aa005c52746418cea1adc56b44c18cd648d4320863f2679067e2609273203603dc0cf8e4090eb145430b8c4281cb141c28a861702920e2c37a887501ca2b4a542c33f0db526a6426866b197a31b23bfc9a918a907be0f7877e949f34cc4758d2a944b185c5c5838b144927ee57d8c90938b0e3476f47598eb20fda4cfcc5b0a2a2a7a456c6190c2e2e02450cbd30c7e192c83b472d8d122d0a26ec5cb23e1127e28c849e86fb198c1be44db8a3e2282135c50904d5110e1498442875b19c41d641e980f607a2178c56f05e10e1e4cf86f481c30e1c0cd80e0870f1b8c34581f113062b74344862b0ade071436b80610c0e1ae448340e181c2069c26d8725158a13741c3872d0d4e2cb21c3cac516221c9419086e306722a8c1c38b1f0d461cb6542868e870f2b14392867d0d1a212c396867d1faa50241c380f70d4a1a8c1c08b608e5b1c94335942f138913763928b0f150e2c6c456940916a61a9c3518b2b002e2dba26dc0e1034e137426d81d9149e425c3968ac90c9d1cb607081a709ba136c0ec8b8889b7307c07081a709ba27ec3968c2b15f6136a4fdc72d01c2069c26e83210dc6305430e8afb153619ac346884b13f62fac4e98c270d1d27ee3358a9b10962f942368a9b18ae0e3c1c3472d8dc6038419083391546284c0d384dd141203840d386e306420ce45518c970d462a6c5098bf489bb374460784dd142627ec39644dd864232446078c711ba21b8c30e89d313ea1374396cc7d0d1d137619086e30c3a32446078c7113a62a74396901309ba51347154c0f86421b8c19c8aa3142637446828d651cb92f969978c2295f7185c62f40e38732038a551c23107923fea53fca3b1601038653f81a713d2) (ReplayFast.packedGroup 6 0x1b494e836307260162036c00b019e407c06b912b084a449421380a3015602a43a8911b0a4a2abc3ef806d02920fcc52889dd16b648e45bd406d81ae44ac0079127086a2abc644400f80162abc06b912b01563b1c8129125001e44c4036901f01a23e7c528911b0b6a1c3448588292252240c2c985dd13be07c2036c39d0016409489280d72256109476380ab001e0aac7cf8a51023a1544900890b087244a4899890309e2088a007c3ed0b623b8a005c0d7225602ac05380a91d8e44bc21b800b225a190c06a8f9f203e446c007912700da04741f68a7d078e25c4908411d955e035c89580c1245a0d8a036c00b001e449c05380a90156035c89586430eb6407a007c0a7015202ac06b912b225e190c80f8f9f0066035488d912d155e01b4894811d084a003c892913306e20a1c11082b3243e13b41c9c3f3260908868958425224a446c120824d048a43b488a805125b104760369129014e02a405580d72256190c80f8f9f01aa446c21b811d0482093412290ed222a272478991330bd60a1c42386270fc1047605380a90156035c8958643203e3e7c21b8aaf0182119441b40ed87e61792036c0d72256035488d80a7015202ac321901f1f3e10dc5578367083a01b45fd87150e221f043db823b0a4e1012036c0d72256107455780c101520904126824521da445478985eb080e1edc927400b81ae44ac8978437155e002c89380cf203e03547cf911b006601b4894841d156a31d4156890e80db3e7c01980d5223601b406b912b086e2abc060800f08c6243c3ee84ed0e2620dc12082451551003e06a911b1f3e035c8958437155e02ac21287bb224a44541b88909082617ac00783930ed5003e122828106e20174110918d035a003c87687630922047453d817702f643140769094823b1f0494e83b706c612e41d7811d21291eee21281b706e24492233caaf072501b6899806d073b035488d4393a53a2472036c0d722562abc23387df253a2a1202ccf9f09da2a4c876400ba25e0164036912906ee002c80f80d10725002e897800b1f3d0e4e88d8287050244cc0db91148017035c8958437155e03040058aaf123901b606b912b086e2abc3ed87df0fba4a743dd87cf00da446c0688a85203d01b6143828100d90d8e90f89bc80db2abc7cf836300da44c21b1d133155e035c89585c50786449401c841b19720d8c7518393041e0e723edcaaf01ae44ac0608463083a407c0688c892235016602c8087819e407a02cc0d7225644bc21b8aaf018202ac0388087212a01640bd871d0fb6118c3adc425224a1d6c896408780e2035c895912f086e2abc06080ab0152028c7bb8f9f2236015c0198abd228e3f648629123010e01a438787e31911021e0768f9f0066446c55780d72256030490f891d0e0e1c3c38987e3010e119c55b4abd80662abc06b912b01821c143ed806908c6119c90f8ab7884a44cc1e19124956b3e7c0198057223601c406b912b086e2abc06080a9083a31d4231890f048209143ed84ed222a451c7ec92bd218a0c348914aafa25a2abc0558ab50eb6449255ac0d722562ace1ed8f9e955f035c4164aa993924452542c91d1f3d021e0448087048a05549749114950743140c4909494331b7c342935f250e1b5a4acce990d890dae0a3826683d31874192827d04ee02340f441b38e1225648f24139a2ee326a020c2c50d4a19c42e086af0f2a4904021836b0f1e48dc16d84e70366010409c49a98d660c940458e0c8ddf091c1e486ee933711fc6c940ff8fda03fa4cbc5270a06094a4cac671265d264e8e28f1114fa0e6439d498b96422c445b18b57151611fc5f648818b5e0a9497e44f5956203ec66e41b989ea1efa003c66d11010016220859d000e06e400780051e2a0ee2453c07525e520f668885911a091d0e0f18ebf0e5b264c396898b27622e3a39dc8db02911cb65b9898b18091bce818904087bf1abc9b5868e87ab0bd44a341f5a7ae0abc64040e58fce1e1c4cb851301c902be2c38ce4815b02bc056848b0912198c32f86df14f2423489e834305461bca058c3d5154902b605780ad016105a64788d6c8163132c2c9848b0912199c33186750dbe29e4788908d227a0cfc0a48a19258602c431985af114e1cec54187f507be20f40fa8742816329e484691ad26be071492d921b04e61cb455f40af815a199c331865f0cea22ac4ca8197034a28645a28635017e46b40b4833f135102b605880ad0912197c36f80af220248046d9831f229d02be00a802703ce130c55b80af23ee01f40fc8b9a8707147437085350912406c1c1899b0aba31842998371032e02fc98d862f15092a961e980668507017403b843b2515080e38a87c11f46164c2f141f5835e0a0c10181f493832dfc4e08c3703aa2ec254fd16d13512a6e2c88054952f390c67a81ed16c9167e18e86e30672167c5514a87a0de19947f2497992f2485a2d1c5cb0ac2168a541c83323552a0612e81e280cb02a40324a7d8b5a4b5a53dc0c51bd52116219841b10890c2e18591fa85ff01d417f400d8e5e1ef425c843f001a432253cc185030e4992050c0a1176d293e9328e910a7218ba523c22b04f5286634385ad1bca45a24e3cb5b137f2fbc6b049b59f6e456c1e8915693533a4461f935e933f02f497a44118ee210424c6c2991d2125960ff88cd1d211b5677192d70da9))) (q (q (ReplayFast.packedGroup 6 0x78c39682f721f1017632786b680b340b4855403d8c962f72019c6e31ee9003e054829b190d002e896803307963e7c005800f22520fa41f2912b00b24492019c0332256026c0054033806644b4005836f242e4f7492b81210016114c8978f9f07c644ac06591330b26015c0079129212a05ec01e911b050e231201ed1330016114c8978f9f0196164c02b800f225201dc01e8443224500f605e83328017002c090912c806b0c346ad400ba12a449c0079129010e41847cf8035007a002c04c823a801700f404390611f3e00d4005909501b6003c894912706ce10ec02e8077079620b41eb912d22623e5489990d9225e05ec86491610e621ce40d687cf0f8e101c1de85eb0b4e188c8ea80c90186446c80f825f047100f67cf800b212a449c25c912f225a00f41e590d9105900f60439061006a003c8949127087600f489580cb245a019a02cce050196016201ec5510111002e0439061212a036c0079129224e10ec005803d2256028c892830301ba44bc22480c081331f0c3e392130e1e02646b140a3a12a00f4895912d07de0ea201ec00f2252002c20e841b203e4494025924b262214bc0aa816d218a00f40658f9e807b05cc043906101b6449c0079129007a1cc493e873d050604ec13f84e1225e061c321845722660a1c146911b04be445201ec17308b2021c83080db001e44a4893843b00ba01dc864912f030e3e7c416803500ce00f405187048137002c96940598e1e1f8c43e403380b24492007d12d0016047404d9125225a01fc005912b1f3e015c0658e050e0a4adc0748033224e11341bb87a107da44c40909095001e02fc472895502e2061489790c524ce448c21b914705260a3c19791330c0604f426b8418801f01fc896912b0066449c22689030f420fb48988121212a164c04d91251f3e38143868829253a0f6c06580571d9213242678b7d001e29442ee85db0b022a62007c0b90016003c14c876922463e2488a4033a25a00cc21a912d01d2026c8928f9f1c0a1c14397929d0196015c00590c9225e15443af88e5218a09fc0398173251503a6043906101b600ca06ed0c909721ce43e38858813744b4043906101ba407c09a912701d244ac04d80c702ae43147cf882d154a1c140909095001a3ecc89740e9a25a11141f785f081bb0dc4896804b249213241d040c18aaa11ba058c62f0c19026e04390610136036c84a80dd01d1026e896814d2256031c043906100763e7c0589129083a49a404d871507961cac0808493073102c67cf814d2256031c0438081026a449c05887050e5e030489790c90065030604380c7010204d489380b106e201fc2a887bf0ebe03020b0c45b02910536895912505fa3e7a060c4d70182431209ac3e50f410306043906102ae03743828707256e1c4c060813a823b11142ac846e8183021c8308157001605dc0ba912f2246113c3d186e7018103c670292eb108903a60c490c4818344544b4911a814705cc39792b70e3a45cc92e827f065e0be41a1912281372474061813481131124005846e810f049c896406d88ae02fa02ccab3029100f61a28f9f019601cc763803d069a0d5c891911b01360a1488a8f9304c613b201ec04b0016475c876931104da099488d84ed053a4452019c1212129003e21c843722662264897400b807a44bc00580ab014e02a432180d5203e446c019906100b21cfc0368241048a003c88a90c502ee072c11b815701ba419a036c0590e2a029c05480ab0c86407c7cf806d01ae44ac01f8bfb224a24248944059814e02a40558643203e119c7cf403380da00f4897800b02c243140bb808700b2029c05480ab0c86407c0388f9f0066035488d80d7225600f48978437155e030427690ed137a07f41268707050e0a043899133222a2fec04487bb2251021e06a911b014e02a40558643203e3e7c55780d72256013402784ed21da44944de824d25a200fa036c03d0016199c06b912b09ae01b404390c509f21afc36180cf203e055c83080d52236028c026804f09da43b413e9125049a109457940a38016135c0368087218a033c80f815720c203a401e85a5258d021e043800b00da05544e6912301e2029c0a6830f222a00f4897817d01ae44ac21b80c11f3e015c2338db680db035c895803d225e10dc55780c1019e407c06a8f9f223644b40368121212a04744ae80a321890476019805700e21cfc39a929d0e2e1c8c4de82ad0109028e06a911b1f3e2abc007884280db00f4897817702f62a0a02cc1c103cd00f602c9125014602ac05487512236029c321901f1f3e002c3308667155e035c8958ec7123a1c143b3803d083a44a41b881b9286a43142f5806d1086055c83080e9009e00c43d581cb21da463488a406d801602a40518241049a09148769115038201444308236807b2abc48e87070e26002c33086671d8e307401e824121da01447814059814602ac05487512236029c321901f1f3e002c3308667155e035c8958ec7084a016486282fd183a055c120824d20c243b40268f0280b3029c05480ab0c86407c06b912b084a028c3a8911b1f3e2abc60e800f80161994330866701523b1c120824512a24452005d12d019e407c00791271f3e002c06b912b086a2abc060922d1239002e05180ab001602a40079127019e1d4488d8f9f203e2abc06b912b083a1094894912506e2) (ReplayFast.packedGroup 6 0x3fe07d81d905c2439407f878c822f185c28691b88213020c4f8808081072dec590802396222f0c011404180820204588802301ee2c847b38b7b23ba097a040cac503ba2dac58880411516143c01180f7010242cc596408183ba2dac0208a8b004603dc588850f01022ddc351823a81032c440208a8b004603dc0ee8b6b166a143c9de815f01020564097808316020c74118906f21820c5416181d119d9020e0208a8b01062d22020cac516422c4401180f711be48c40ee80410dbe1a140848b2d17fa2d2433888e90ad6166c3518b6316ee146c92f81b105d214ec0cc80be808301045bd410983ba2ff401180f716220b1c3538ac524810106588802301ee07745b5811702122d5a011c04103fa06ac0118d7b16f5008e0208b211622008c070404196b607745b581fd043a06ac59a824f04ce2d8c28186a516222c84162815505f219c447388e30d0611fc293825100821f543c9811484cf0c7c290848918a641ac0a38371286a099ca07425183fa06ac10e860f0262094436f8b7a84a307742fe8b6a849f2c440ee8b6b03fa19c44758b630d4a2d6c5628996835709b40d591dd03f906ae54581dd16d6143c0fe8b35099642e45b18b5b0a4e06ac9328327069228043d941ab83fa077426590b9243629e40d5421d83fa093c5bd821d277e2d8a10ec1dd16d607f41278b7b165a2d6c2938bfd16921a9c5888671099608740a4845b158a218a10ec1fd158a2dc485c8b6303ba2ff45a48b2d0d4e2c4433888e9096e1f940eb87d704f22a2c1538325043a248c2f386410cc60e04040828504a210b213ccac503ba2ff459686a7162219c45b58795246e12fc5ad424f965a07745fe86a716222c8456293d483fb07745ab8b7d03fa2dec59091d310962d245b88ac5071e0a320fec1fd16ae134c7888b710b8a177c5ba856116920da45ad41fd96ae2c440ee8b6b16b607f454580fb049d097e5888a8b16ae03ec5ad81dd16d6093e7f087ef0f1e2c4446f8b2083fb07f40cd8b3483fb07745b58b1116ae2df40a48b5b04be2a2c1598b630ce61b7c1278279064e49940fe8525165a28844c8916e84f307745b588fd0149093e5ab814905662d8c0ee8b6b16222df45ad825f1516093c13c87ac849f2c440ee8b6b06920c9c1a5867316fa2d5c33886df24ca07f42928b2d14421a9c407883b0c1e093c27783251601097e07d825f1fc21fbc3da874d0f1e0d2c1a4815f17f20b82159c1dd16d605245ad8b570a4e491c5a4425f8a1e32641c48a1c83bb07745bd819d04bd02e619280b880b7016c17f42ad8c3a291a153c3250ded0a765558ac2852703a464d428f83160c2a11ac07d04690a363378bbe850f01f45cd42858c3a2eca141c51317d90a0630e8926822b1a0c08a41dd96b61a145888281165a13440168b63164223a4142812f050e2d5c28e819710ba14dc14184d111d2147442e852516421a0c0168b6308fe0b14338819d1516142435281a70f161e143c78741246e1bec9dd8401051a2dc42b18b7703ba0a2c580821b111a2d22146c02d16c611fc3528b750ca62dc2143cb2116220674545837b01f6319a142c02d16c611fc5888281165a06745458509164223a41428b5713160dec3c2878d246e1d2c275904108422d22142c47f0d0a134428e819710ba22b4292853709ce1fec918828391be03dc90a8667034a02fc0d9833f06310a06268819d151600b45b185091642069c59a88e902660ca4406879b24622c4471c8b5716b6147423f83010a4a217213cc7e71c4a2d22125c2f5049509b65bd825f80222c440e88bde848b0e240a4423b8ad62c8211cc66b07bd08de1688a5e84672cdc0a7422396da33fa00fc565003d08863158b13076608ac50c41fd863e02cc119814703421dcc18a41b9a0da1a6484141898716185c2eb81d920ca34820c2c7871a4100b629a86e1005a45645a28d81211228f20c0ce8101c73cb41e88f22805b069c84485350dc2145c016926514961b6c32f84f711a206240c081a50c5e42940718983030a178c649418580aa3442071d26505ed00b60d290890a6a1b8428b802d11720a9c48886cf08aa157451584d115821aaa016c185034e11ac32f88d10582038c05e833f08d6197c46885170a6a13dc32e935f034e06742f6802d0112289c20940e38a2e14d4235865f09ee240c9af81a721121b844d880bf118e0ed42998949099e05242f080e282fb14ec2288c6082ef114c442417589ba445c7cb417189ea30820b6c5950e15053601d87a8827b144c44e413b8df615e424d4135983e07b4588411d897a30d2074c0e918da324463c90ab10961f9c7fe8c5e81d303a40878c9081d3324463c8c5f01d20e041c5848681d303a464590ab1096213433d8c5f0cd6047409a9245189904d64a192230a562fda08ecc9703e24a3a074c0e91906250c262838281d320c4348884d1922317c3358afb0b35037640f8b10818707b400540b9811a09e2054c6711ffd028e28d836a8133454c410878f05b6192c32740898112021c04c8c0316e2298c64840998112021c0eb8099171a2e245ce4099810e022404c80a3187202a460a868c815321543da92c88147021c0448a3a8137147c008409994fe2c42044c0871f9e078c5f9915f05ee3234044861926b217540ed810f0f1e3abc357819d17f9022615d816918f62dc2043c2bb15c2)) (q (ReplayFast.packedGroup 6 0x244a089c113049629ca117d3770ed9074e3b687f72081044e524811303a629ca0f9c7eb085507be83d905683a727c403782f509a6132c0e98933142e26dc4fe8929130e415c3cd87e91c4a27520e9c9f10996134c0f7806f05ea27c426984cb030a20043cf90571252074a0f7c1850ff61fa4497891f125611fc43d893883a706143fd87e9130225ec23c887b1311061603980770eda47344fb41158a1e14344484113949229cc4a0811303ca14344f741138ce61b8c64e88b523ba143c0398071022a05740898748822b03ec50841138fd248c446f82dd0ca212744ab410b934200b44d1405980b2042c0a485d302261434512411380b2164454d8185012a19d4087852102be0c946d9811319e220cc48b81150292174c085861707021bd430e93ed1a6e1a34425885510321e643da8ff103a2074c6b38a8f19f1074e08580591536061404a8675021e14840af83251b66044c6788833122e04540a485d327da1a3442588191126157c34484e2830b0ccc5ff810b00b214340a485d31449042e1998bd7021e0254290867500b22a6c192815f1b66044c6788917106604540858148822b0454924876321810456118861d048e1b24304410b821e2a6c04a83251b66042c04682a7271e0ab4447840d0a763182085c10f00b202542c88a9b064a36cc0898cf11066245c30e88890216181430586210436045416b818503a634942428cc883a72a6c30e8566830b18ac6a741159a8e347c2428cc08227198c2468489091608bc67282a70061025602c8b7d012a380408a8d7906ae36fa04ac059030a044c02c8149030a02545be8a9b021e0ccc2e986ff071a1a4c32684792316212c42a860f10321e643da858d03a233346e68bd701460c945478d28830b045465f91d3109632fc6288185167d04560e985d30229074e02c8148822b2df4512409596fa01642c880951aba16440898d3f06ae351a089cb9508d9025602c859116fa352c24a8e011a82185c2e9918a80b3164404a811316fa07cc654833327ee212c0e98059174e04545d440598ff22a6c08785910cd608d46a28ca508ee01640f78d13059615fc2bd84b7186107be05181ef1a9108d63fc8a9b021e164430b8115046a345405181ef1aa908d64ca8c3283a7044c0f980950b22352c08a8e008227164404a8d510b22025454d810f0666044c5d789a50a55044e08781f3012a2a6c2c88333046a074c08985fd1759044e089810e83df51340f791cc846b185c08781f3012a16446f49223157107ce2c880951536043c1998bab1a8e26742958d5f1aa62cc423641d3863e36cc11a4113863e36cc2958a9a812b043c04a8a9b0226164409dc68b0111044e1928db30a55025604a85d502262d04087833317ae2df454d81d30462028c6dd90ab10961f9c91485810b0a191437c90ab10961f9c914858108ee212433d833317ae19ac09d82c32572487462a8b851915074e855884b0fce17545be866b03a61f542c09229167d074e3538d28822717542e38b7d0cd6185c08981d3022a42ac4258ba30fa9074e5a681130c2e2df41c785470d4e34c2089ca9b021e0ccc089811503a62bdc35280a3076638620e9c38f0c2e2df42a341158cf6416c7fe41138c2e2df454d810f0666044c2b48dee82271a945f380a3076637da04acb7d1536043c19980950c2e13044fc81f3071e07442bf8e0103d21a9431f864b0d1a21244298791101e044c0e9829d172623dc47c8bdb022a0dd491c854906960cac294845f0ef90a7631f834683a72a6c087918910a2028c63241138c2e13041c781131412074a0f4cb7d2805074e3538b28823b07a4115808b0a7a1c92089cc15143e309204aca9b0bd60ccc349884b1092214c42a8791101e1ed40e9829d0c3a02546458c1518a23044611811d090a0cb462d409583a60254349884b0fce2df465f8cc1022648a44ca82c706bd025654d8693109621243c88853101e21543da81d3053a187408783250f321e1c9ab8d2103a2025214ec787153617ac1998bd117222f2c5d08b810cfa121408e90451a4220d20e9c69310aa1ed4425878716fa0ccc0e98b911702348457941d39536043c34580a307660a740e989fb0efd074e54d810f03a60d1e118861d063e1ccc86080f9087a0aac068808d05a61bf40588327182d07be0978401150d04763cc8329208a269c8e7811d03de0d1a1abc5d3138908d63c18a15028e08d44308316869b1e9443043338b220cbe345824101110c6611781e6861f4b6c13e422f805e08ba185c6af0d1e1e3c6359357280908be30e8577045e0c2a186c03110c228ba185c6071876182a0ebc1d718050c0e02883f6830f3a5c362406d830e01b2180c203007d01260de804885ff0ff40a4426d84da052217ec4690e750b06160880885db07146d0827485d319cc34280a08583114c8aa85df10810ace0ea81d918050a3635282ec84e309c40b54285946e4d6213cc5070ad504d609a8c9483ff185c68241c78402071c0ff928880bb076402e426d91ae495c1ec42678b0e0db4452425d86420d7412e909a84bf002c0f6804084a307fc6d0835c849f3e1c7fb84b91fd108ee373892c8473074411c80e8843b0a6c4c641fda0223f420eec615079903362a98fc4818b1cdc06680c51ea906c6162886711bd06ae34387fc82bf0c9405a41598ac234840ec85cb1275) (ReplayFast.packedGroup 6 0x18c05789fd1c0206143fb8796815f01cc0389041015e1d244b0923106f502be039807700e2074a049c67100ca2df4031803500e601dc44f88950d4a1db43fd87ff2462024c41d406580ca018c01a8ac680cb29cc36f868500c619cc01a806f00e601dc03881e500ca1474261904d127e1494057880109d2227c499898720ae1e743a5815a815f07940328a730dbe19cc28e904d006a044c039874d0f3e092c0579057046902be039807102b6220a032c07300ee01943a48745246248dc0578063006a227c49989fd01f6237c4b04065806a019445a40af8eda13ac23f89f680cb2844039807120822502031c06314e600d4089802d10f2246c0838c8a80c7018c5398035022601cc038806501661b7c079810b12ee0c740578999208203ec3e5410b80ca03cc53981078f2e1d343a588130f6602861a48327014103ce539802d01660194039807101e61e343a590411c024f043bd815c81e700b446f837b27823802059c02d12c629cc36f806500c619cc28781e501661464826894c816701944ab879701f61d243f48fe112b501960318a73006a220c01686df063a228c057806510fd02be4e9811503c9019601a802d114629cc03188830ce201dc038889516fa0794448889b00ca134c4458e250712116c0f94065806a22440898a730dbe01dc03282210356284c214814880cb21cc03b807514c2071c4d781ed115e08c488c406380ca018a049c87f26ae226c23b8d930afa22a2032ca73012601940168c8b278207ba032c09300e601c40168c8b00ca3802049c09300e601c43cb87770e8a4a6c82b891281432ef4932409389ae29cc01a811300e601c408588870a1e246c82b879d0e9641040ae93c113310196379905680c722d401aca73022606740328a3900c61b7c01a807300ee1a94050850303ca04c40598671015e23bc4a9809312ad02ce352807300ee23b4492892b0c3608ba057c0630dbe00d4050850303ca04c435280af11f2272c30d80a9119d02be33886df0142140c352807300ee1db43fd87ff246220ec48693d70c362322050c07300ee24144b18c8b13b6141c0f281311c021db43fd923127ae2362049c61b235d01960318147006a037c50a831f0ce601bc34286df09de17ec0f28b7d09120d342de406380de018ca06809324ca4d7c03288b88127028403180350dbe1a1433980af01263a4405983730bee05aa059cc9f2869024e050803500c602bc04986d3031e5034342853f0a360dfc1be86730cd201d403990d7214e30fc8618ccb14c2240c2ce90d08127018c01a80a1015e1b4c1be807500e6435c1b980b30c0e1b040f28b7d0f4a019404940b380e601d42b7857714c2240c868859d19be430a057d40d0dbe1a1433981eb0c063a440c788a112790286031875f24ca394c0c5834280c71b7c01a867300c602bc050816502ce062c36281e516fa371c6ac40a1815e00d403186df0d0a19cc039807700ea434c0f5911d127a0a7c00c80a126be07340f28b7d0126122490d40a180ee01cc03a90d3006a02bc88e81cb1d16431c4d690db21ce298436f86850ce601cc03b80a10d32438c2cc90e8815f00d403186df0ce601cc03b80751d2202bc869909902d502be932803500c61b7c339816502ce13cc36281e51ab22df2031c6df0d0a19cc03b807100ea40ac66281eb00c6499474884f321323ae415040638dbe1a14038807700ea40ac0f58cc50ce6447449e81cb21be41444f380a110d6412415d9009097240bc4df88d2806b19cc03b807100ea018c0598035015e041c8158cc524ca4d7c7298d73051e00ac0798601047d041ea0680af0166018c339810706e61a14932828f0821041e01a80b30c7a4d7c057c0350166018c039807100ea02bc0c6818f198a403c31e8e90815f02cc01a80630a861a143398cc502a647ec279802b0cd214fc038807700ea40ac05e845708a615cc0838a60806b018c0388077015e01d4815822d0462331401a813f01664232057c0b3015e08c49e593c316fa02cc0d040af8166018c1b98163015e4f2c9e18b7d0343091c4f74163851e50343398685082102be86089b90bfe02ba083c52d03f64082059c06300de01cc03880750166051c0d080a3198a403c116822918b2223c083840b241d02ce192867301662df436f81e509dd02ce28d8063064a122433986850dbe20ac05a830706e649e43af914e80c70c94339807300ee01d40b186df00c602cc28d84ef016a09940f2894121a62df41d1940d093e435486e90cf01ee108c0f7897c8167018c36f8163064a19cc039807700ea02cc14e852114ba02d4132841521a50a765be807300ea0ab414e89d5130e31dc499429d80e601dc352829d0ed90ab603980751396260463b892a853b19b43ff829d278a249214ec8010f3e1ffc3369057278a25f2059c0630dbe01cc03b8989147e28c449c8a4320ae07943ce8a5d0ffe1db4502406380de19cc0b186df00c60c94046808b054e01cc03b807514260a7451f8a3114a6290c31d406381160234192851b24be02cc03182650a760c5419f80be853b01bc192808d01160a9c36f867300e601dc03a841521a609943628a5d0a020a72153d06f04620b4c18a834101610a76336807300ee01d450984151d4e1e54879923714161db451a424b92ee415c48d424780e601dc03a8a6b1472184c31d4235901a)))) (q (q (q (ReplayFast.packedGroup 6 0x133c00881e30b2e18742c3836d2292159c079826682a700440f8814b03a216440b1414b89be018c0a9868902962e644b541538dc60c6c19c8aa300c6059208ac15b00c604540a983210dc60ce4551816582ca19847bf8011173208ca0b2c6e308ba17320b1c69310961e1c09e80e882b7018c2c885d9022a1a2c2e4815a82bb112c930415b802207444fa80732805054e2c881490d1620f460180e9058a38ac4a78040822b1a2449b86e3022a22dc36b857124b6004208ac0630b22176408a414b968a0cec19c858314b606a45f0411580c618ac2c88bbb03e2284c11c801080c7066c031802d0b2231f400881d11ba219ac34880731096191408a8c28827b45bc94f8ca280eb01d4039c9fb253e01c60ff8cc680c7164403180e900e22dc2031c31b06721c842c88c7d00e64fa429e85250dc61b5c09e802d03362a8c0d1812b024a01b40f8803521720a940798b7d228a11cc031413d80e623ea098c67f10ed04563c386a722de3462089d3d722ca4b22086c6a51ea5042e33382c304ae12ba004c0091f5d041e00488d4820b00241ad40ff8a6e06ca07cca9105d903ce2f180770bc9030e59d80b387161922057c6190c9d02060408e3e813b03fc0204081990601746798b630312373202ec081190639240a4805d115613347208e3f0ac22d8c0ec8cf3058a404c5ee405d9c7e38dc641809d178a01742638f110b8a02cc5b1405d813a39143088bc519062df42698f110b8a01745b1409d9c6e320c0578e410ac202742638f110b8a2d8c0ec803d0167045c6e6403d8d5200f2057c6df0bbe0b3204ece1d1c8215846fd84d31e2217141b48dcc810302042c88e3e8103320c8098e3f1412020200bc339002e1bba04bc31d154501de26989f080cb008c09580970dc617d4581807700ca066c0118359013a028e46d83f70291027635f924b04fa01444e840978d0a01dc28c8073004600b4344812b0a62024e2f1809280ef01cc016868500461a24371865f0bc601dc092812b0a6242e4049d22b040d01de29d90430db501ce07081d100e501d6335864506161a9c61440738d0a0a4c2c8929f1a09019603280e103a21a14149802d253e2a546668d1d0c8901c66828bc91805019634486851cca326c60580831a224f5c3c5881d1d6a3982011c0230dc61a2412886850bc6260c03a8c928047066c011802d0dc61a24128800b06ba1a140328e650446341c5918c2119d6172c0ec807113a6178c134910480cb00b406a86e30d1216440318ce31636340460d8aad196e48e42e7813d0a4a335c36d85a502fa0a6c4aa4023834e1b8c3448251004633f412f8e5080c7392c5b381ed19ed008e34486850dc60944005806300ca164429286db06ba035401181950c5e07c42f1807300eb04848d040739306178c6498cef0bfa338a032ce65152e088c293806480e3308466e806f033605c2037c4b505c1018e371868904a2018a032cceb01862d72031c6e30d1201942c8806f00c6389a037c0650b221b8c037868900c638ea037c0650b221b8c34485fd00c6392a032c6850d121b8c73280638d0a1a244c185e300c6468c2fa920080c71a1434489830bc6468c366816c806b1b8c19d85a1017d008e52d82f280434fd49c39316802f0ce419186e30b3e08c47fd89b901160c540c6862e801300244618017004600260578063002e00844258adf14c200241d980e9121a00d44b64009931e250403a806312da473c3cd9231002e1c0c010884b0cfa1a343c990450416025c004809d00ca22c49ac92ce80cb01d400b806312da0084425867d0d1a1c0c3c9904504162372010c0210126005a010c9410f32415c4c780650ff21e1c3ba807300ee01c403a80a301f200840e882e105b603dc32888eb00de03cc12c810b13a901be039807711e602cc47f402181f2028c00b8065109a1fe43c387750cd601c403a80110a424f6403781071fba23cc01088fe80df0c7c057806f11d6051c50a810d020a21848e0803081f3028c00b884d0f9a1dd4335807700e201d41c08a591fba23cc30b859b085a23fc286802d1209028e057878700ca005c18e861d00de03e405189d3002207449c782db058641bc7da814b0d92183207cc063002e019442a87b50f0e02bc08981d101f2004433382c30cca0b7414088f482271e1c42687f905b64d5c328810713de005c33586170b362582083c07300ee27840598a3080cb019408389ca82171ab4275410780ca041c03b80730ff21db43cc8747015e01c44ea892520ae41044be80a31121041e52c877500c601c403a88f31fba13fc45f406580ca2962079c07100ea2382032c84d0f9a005c30b8065012a005c335802d0b3627f2059c50709d502be00b8063068a0152049d1d312d9018e03189aa80cb01dc03886172151018e00b859114b1005e08989ab00c6005c486406380c6044c040406380c607544a04063855e01c403a82550e821ec49644035858a01c403a82af03aa1d5200bc03500ee018c0328093015e227c4518879113619c429391cd08fe1fec40092310f3e415c441887f11224d5c8f681d1002e22ba057ca7300ca018c08980af145a26843cb874b0f660d2419392650fb24802057c113135601945398a490a1201cc03b87970e8a1d2c91b87b30e4e13a2049c063006a01cc03b8071012624cc43c892b08f209aa049c09300ca) (ReplayFast.packedGroup 6 0x1ae47838bc707da0fd409381211df63bf478281871d360d8421a80cb01b604142ad8fa50015003e1e5800f0126021c06c80d1034a0fe403d86570caa1af433986b914ca01dc7d4808d8b7e260a03dc3810cea2df406880d90156029c33982b700f6279439680751ce23a147348eb31d76384c4c1891d086a164c38287bd07720eec2409316810f023432a833c801f19d401086570d72003c6c38095258a267c05f81a510720f2c06886b9010e026c4818a811625026e532809b1d5a39dc1098040810f19cc5038086813719cc17b40958d72003c3398095070a260a04ac3591e15024e33a8020801f19d40108093001e19540bb400f8126025400782b5032a02fa007c6570caa19cc97692ff057a01d40078982812b19cc05380ab01b2034415b807b0e5a3aec74292af012a107475b40938796023406c80d1034a4abc3398df3010f19d433980870482024c8af8e13012a19cc33a8b7d008239840ec838f0b1d02563398de681273a0479b8f3309763a4a046c99f258a195435880bf0532302203dd3391166078a03bc67305ee19d40f18ead00421cb203ac6730e8501ce60c8c8a80df1874110405d9c1e01740a4838d192e2df403785d71512128458f406f871a2b9c04e8c9680bb008402e8e571c1e008464b88751c5e2de4037405d80ee383c02e80211ccd01765738c9700ba05241c684a11a190176238805d004237cc02e86a9192e43f43e48e5501ca1eb440580a080bb325c3368b7d00ba1e2c3c79231103a1abc6428647071e162c0ec8b4680bb325c02e80fb0591017664b88df05c2076458f402180ba00845be810f13d901c616891c08043018c010813b00db0c7c05985eb02aa018c34582410c3a08c41d98025229609ec98985e3130a019617b9151207e002c14481b50eae3f5a012c31f00f2022c04682a7028604fc058402180ca0c9402e809518fa02cc30e807100e6051428d807b00ba025403180210d22212c3c38025081e024c589809b00ea074413d806d011602341d1862f074200c45538903126a217c56d4075812a2df403a409b8c3a051436e8607102e198c05c8aa724a9024e301822b07621b72012c0b30c3a146c03d806309f6318c0a08663229e1814305862f04360094049813c80e7017404a8b7d0a4a31f4348884b10a6203c2a28072812707444d44073991634dc54e899480e3017404a80b316fa27d403985c500e24eb41728c4680e3017404a80631ada017404a80711096474c682407180e61714032805d0166187403887af109a474c1728c6a80e30254038407380ca017404a89f500c602cc30e81e90d26212c42a87b51ada01c60388799064a01cc0e88a8f1a7501b61928277023a3e8202ec19d00b90196031813a80bb043c016852313d9009661b8c1b090a30a2010c68505260094010806d0dc219dc32a805d00ca026c087801103a2409c620405d804a024c036802d0d0a338433b89e901da017456585110a0a076c5e7405d8d22212c3f3884d13d203cc3dc86a51b922b4402e40f38d22212c3f380f30b0a2cf2079c1db078a462c5e68bcf172215fc23b86a5103503b6322929f0905008603680b30d0a37cc0168779012639844f580208167018c02a409380da00b434286890126399424c8c6f19ba382c01a8b588137147c0af409380da1b84016868519c219dc32a806300aa1a44425884d0f0e024c66b8c691bea36d49ab809b0b35024e03186770d22212c02a806d0dc200b43448655021e024c28f815f0292283c2e980ed2352348c05984c081db0e1c5f1409380da1b840318055021e147c32a815f141e1a140168ce10cee0f2c049805d0d1a1a94425884d0d1e1e1c2cd8d23185e120a04dc1d1141e026c0af801081271a243428a0c80db01b404980951c11024e03680e900da0254076806d0cee1a44424879110961e1c5be919d01fa1a1404a80930d1238ac71f86a11cb634141da93571a761c042428131132a077c82240ed80c635b2049c4790cee1a4442587e70ff2126c72780e90d4a19dc95c8e2b1bb6107c8e640658cba1984032406d8d0a009414940659f6a1b3c3ae4025804a1a147304025804a1a145bd86850d12399401a806508ee056430b8dbc80cb1a147184035875a1aa40ac40258d0a3442011c00300c61b8c19c8b9914b6069c0d18023006a00944a381150256049423790b90125009619c802306360192011c33914b60c6c0d1819b034e2e6437180250cc2427486680bf0bea2c0c011812b00da235c17f406d8d1203ca012c33914b60c6c37193e90dae117403640038d0a0f5403b8149004a43640018ee305ea054a012c003004a01dc932835113ba27c49af8f9503ba0522012d26506a227744f880ed000729e419d802526be499431992bb0346000a012c33b0d0a1b8c01281f9004e16dc0ad86d706a2277426c85b3029220cc1e6415b867600940fc802714f2058a012c9f10aa229e40ad8e910fb214c40128163834618d2012c68513e219cc0138015004a087c0f082d513ba13648f085ad0dd1056e4f88551067629e434292bb06a2068c001891913ba16a426c814913e227748bd8153a3ba1f42001c0bf1f16000a0a5c6a51195045636c84570dad018e0cd801103a21b8c03181150296054c0ad83bf0b220d941e5805d0d4a1a2c3358c4713060c2c4fd8b8900e1056e0a9811500c6)) (q (ReplayFast.packedGroup 6 0x1a6002871880c700142d5405b800a257a02cc005056101560028906809300140e44045800a513a01fc005209900e6002826e806f00149044021800a152a00ec0050d8900569eb8040802300143d0880906f24844184828a801f003c02c819d021d003e0318d6d1a0a49ec0088063001e34ec0368c028023018c197400f800a015400789850b8a0084344862b13be21c400a86b30d7e187405b86d7002227fc229834110b606f4501886d05e248ec18484b1118245a200ac00f0b8a01541c28984801f067c074400d88aa458a002c6730106005400680050ce6007400780371ce639dc03d8e810bd200e401f8e7b07da39fa01fc381074a04ac1fb40398b0e19d41b68e78806f161c339821504123b4476b85e91dae164c01b8ecb1c0a1c143de8fa31d9e0fb476940378cea0db2007c0370d72003c35e800d003a078c52f81ad0b0e005400286730cea3bc473a8edb1d8a3ba4803807b1dee17a401c836d1dd900e62c9800f007200fc2528eee807f0f2c14481e30482164c00786730b5a3be421c80670e0a1d9c938805b259607dc1988eeb06a20bda01bc005001e00dc0f181bf04c609040f38051007e3bc473a8e8d008a3bb201fc077006e06fc0f3805103c60904131800d000a00fc1048ed11d123b2c022c42507b6307201fc005006e098c03b81bf03ce01440f18241002a00343398e7d1ce639b473c807b007e1094740871b040617a43f18e7b079620542d68e82806f00343398083003b007401b8e7104123aa201bc20f146500760078e751d5608147624015801a003c33985e313063a0477b8ed70412020a006c00f0d7a19cc35c80150bc6260c1008e811dee00740068ebf04ea083c580400d801e1af435c81bd0019007612081e3001e3bdc75f82431dc900563398045006e078c00a8e7105260acc0204015803a01140358037009201a400a406b800a19cc1e585e9205101a6339808903c601a42d780e100e901a60a481e30cae19542dc83f30082083c75e4015808a00dc0f18049003a164c00280690b5e00540358f2680d340a43184015802a003c00290070b26195c32a86730b7217a41e580691e623c947618fa32616021a034c4390082083c759855b1d610116024801d0b663a04020820f01423afa01bc049003a164c0028673006e3a042d785e91d0601141f98e7e808b39f473d8e791f461f144028628806f012401b8041041e02847594037809200742c98005001e1af435c80450b5e3cdc814814907f23eb413e8ebf160e00dc04380691e6501162c980050cae195433985b90bd201141fb806b086a003c00290070b2604ac2ad8efa80d7003c8038f3b201a3c7a022c00f0d7a1ae47d6804480d34c2c9784049803a001400786bd0d723bdc77885b31dde0124022800f000a007477b85b31dde3bc402480931d55012600786731f5a01240f18eed1d1a0904180401d801e1af435c809d001e007473a86731d56084c041401d80d2003c35e86b90082084404e8e70800b007473f801d001e3bcc0028069842a01da00ec0050ce600744bf4045838a09d200ec069008a001400e86550d62244436c406987d200142e286570caa19cc034404587d200142e286570caa19cc02280698b72260a022c3e9008a001400e82a50b6d011600285c50cae1954339808c800b01ac1e5806907ea3a0400283ef002a003c77b8ebf010e1c143de820f01920fa47968045012a153c36986591e8e1bb476b82a30b6d02561f483f51e5a0fbc791836107963d1421f83b709723a7c0918f0a80d301ac00286731e7e3af41f580690bc5024e339872d01c20222043c20f096501ae002800f0ce619d403585e91dee3afc107808712de3c8a043c675073101ae33985e91d0101a61e58593001e3cfc73f8ef31e520fc401b820f01923c8403483610e0a1ef493883b908823d0c2d78ed3035e027a022c6b10caa1b6422480d7018100560498e79008a39c2002c06b0142001400e85c5002a195c32a8673130616ec17b80d7012901ee007820d041639d2002c07b000a0fac1f48f3e800b01ec1e580150d761af435886b9010e026c1fd812912b200140918e9e8143003c35e86b9013b06f40e2800d94be078a002cf2d013a00145488ed6800b003c77b80c918e61c140068f450e5e036c104800507823d1c3698f18813b195c32a907f263216fa04dc6730bc6078c99c8015001e1af435c809b037a071452f409b81ae195c32a86730b860bdc04ac1950c69021e03d8e8107ea39fa03dc1491f7a021c2238587242d005600a8efb00d7014433a85870741005600786570caa19cc2c38ee91cee00e400a8f0b0bd2178c1f583cb0b263bf403d800b0b86082403586eb0e0a10ec9388f01207a06dc76e407b801e3ba40648881201a3c3a00ac00f1dd20854020400f802a01ec007867312fe3a0203dc07b001e42f400a800f00f61e840a486730cea0e641ec84d50a8225fc7998f3701e23c8a03dc00f029219d47de839900f6038a049c039006e3ac2043c18100f701ec78e8e7a80f70f3c1eb8e78802b3ef4007c00f002a01f4013807912ce4c7a03bc6730105003e32a86b1001e4b0c05e823a801f0d6473b819b06a60d641e586bb0cb61af435886750d72003c756811103c62cdc12e8a1b1d1e09042f681871086055c752400f834e0d6400783cb0d761af435886730cea) (ReplayFast.packedGroup 6 0x19436e408b804a08a410d8a23000e0a4c007831f016602f4091811d0626199c1618661010204ec36b81270252100435980bf0ede022c417827d02de48c416c40bd8436003c05e86db0dc2028205ec00f0436028429b8192814302742b186110d4619b43dc90f308060282059c0250436003c00385630c221a8c14986210be620bc059812f024602840b18136814302c44cd80a08167019400780070c22158c012821b0c4217cc41792310452288c149831f06260b0c33081150166047400e8265248502ce3088563043619b465981930139019600780070c22158c012821b0c4219b418f86b50dc21b1c05983130cce019404040b38dc2003c00386110ac619b40918065813a32ca012c00f000e158c308831f062a0c44097813f0246199c330802500ca1acc07740658db21b5c08a85250c422e7c5f880b324160892012c31f0622198418a8123025e003c0038563004a1acc36c86d70a4a18840af4025863e01a41888661062a048c09f92c3017a0a6c11286dc800f090418f8155012618741d98007046200944c180f90bc64ce400b806482c711fc05a415f973e027a0adc621013a19c444b8092827b048c08e813c82af12dc03e4153811e473405a414f80aa0444255409d8a06141c04e40f381e6213a033c3cb00cd05261e88148828f0f5c0a441458bae05220a1c3dd0291050626b8416810313e4040413d89f6020209dc4fd010104e620680808263103c04041298a7a0202093c53b0101048e0a380808243123c040411d8a360202088c5190101043e340923e82131b7c17440c585560312082c6a5132d00ce3158689006503fe04f8515012903f60a4838b050903ce1c5814881e3172c0ba40ef863a08da076cf850101003e0078e6081d3003c3a740e5801e04e2071c00f1cc903860078a8c81b3003c4a240d7801e162206ac00f13d5034e00789e481a3003c50340cf801e2b82066c00f23f9032e00789f28183003c4b940b9801e293205bc00f14e902d60078e308167003c6de40b1801e333a053c00f17b102860078dc4813f003c6f3409d801e375a04ac00f15d5024e0078e66811f003c72c4083801e33fa03ec00f1a7901ee0078b4a80ef003c5584075801e384a030c00f1a21017e0078c0a80b30514040405589120202016c2af195d00a630e856f0456361c31682a8804f23ac0404021a6720b7a00fc5a5010100462648c990291003623c850b09c9001e01290c0800313440038001005215542ab885c800f001c0108148800f00440008029034a29e43428059001a3c4437283cb012614dc11d80bf067e01dc7484001800e008401380930da600044f88011033a29e4788916d057618841c0800d005a020434281a51006023c0508db111762bb45778af714ee18d4527847f05062bf457f8af5003e2bca013c00700420572003c00700430004010400993e20aec04a400780be0524008939d00224d7c29c800113e214dc7488009001a00b4040819d034a1554384808f0fea0bc43c089c1267e142400380ad2429001e19380810d4a001c8fc400980223c441e1836f00124d7a008c0010022008637281ab001a04244b289f10576200a008c00d1e2227c4000814900ea00449328e910a4a188415c916d14fa200c06689c70bca05a4315802100fa029c1aa4021800200b4040809d15fe29a4579401180ea3c440138a7d088e3c4400086850dca4d7c36a808300f60044182861f0041009e03a886905ce003404f814900ea3c4443482e7001a009c04e80cd0b8a27c400086850212200c02a896500c205a46038b8d19b22e7204ec0cd001a1a1404e80d30aae217405080a7814e26d4121910a814f029c1e889b50486443a053cf9904863eda04ec0cd013a3e641268f56813b24c41e88bc1221d009e0139275050d01de8b6809480eb3c443428a790126028c29b800900f629f40148e91067e2762006c1e300031344000809d0aaa155c99c885c80030004268809d1e22161c004800d26bd002637282c0800302742688f1113e21a1437280a300a2079c01b81c100020f2c04980750a9a00e405685e480031344051809d00a2161c34281e7037a070c99c82410dca0e8428e91c5000200e429b823b00123fcc89f917907a6313a004c4d1013a028c99c805103ce07040df85870742070c34280010dca147401c80a7238a14dc11d8a7901de00b418c8077037a06b459b82410011029e19285751632179a004c02d029e15040538737029200b40408a2b04fe02c44218008814f3d5c7b880a71fdd02c64eb80b51eae02cc05840b58e6e0f4c0048c7521ce055c83e4009a04640cc80b900b209608240b98435001102ce0ab803b18ea3e3a058cf8d1ebe3db47b28f631eba031c0b9813308660eaa055cf611ed5029e01d8c74813b027406a809d043a13444f882be814300b429c80fe813b134404e8273013f071404a409d89a2027435f86c304ea147c33c855714f2033c04f853726be1d64049409f817e1c245dc409d89a2067433c802d0d0a217429c85370c863c444f886e5013a0c7422e409d953e025204dc6bf0305025640180408127264c9af401f89861474016885d0102149400f823d105e11d43289231247a4852046c02d010100160028270810f00140af4083800a295a03dc00512f101de00287a680eb0014937406d800a02d2035c0050ee1))) (q (q (ReplayFast.packedGroup 6 0x382400180071aba31b40898be7058a07640a2878919b20c9c194805d24ca0f2469740038006001a011c39912de461a00fcc4b192d004e1cd81f88013001c788800710d2001c009801f0d6a06ac34a802309460022011c0070d2a007c35a81ab0a421474011400980920022011c1250de2008a004c00703c60022013d291000d006e8a78025245e0892009c0070d6a007c0d585210a3a004c34a801b0cce128c011c00713e22aec29880450145004e00386b50a42147436186bf13e21a7c32f8013094e046c59b82ce803f007c290851d08d2006c24584a3000e27c40518abb242d007e00f851d1c9e008c013851d08d2300c003804102c227c415d82af22f1009e0208c5f199a044c5eb4023800e147423489f11ad2354400389f1057605840b49178803f001c2e281110d4a148428e850113e2078c234801f16fe008c5d78c8b1a9603f46554023800e27c488881611aa1007e23489e903c619b4011801f0f02193c0399110804727a46458b0d0c9d007e3b280068037001c00d80130a3a1b0c35f89f1059e001c0f38685006d004e00384a90d861afc88684ad124227c40098c8f0e3e0c3c3a9827c8027001c4348007002612b425486b5004e007c0114027800e12b41ff801f8d2a016a009c4ad069e001c25486bf1242006c361809113e2004c04d401b800e27c400d89cf0d7e1ad4361801f03560e5c256804d008e026c13d8295074e267c99b80a2803f001c4e7851d0d861afc00d89f1004e12b40268047003e026c13d9217052a4bd2013c9cf0a3a11a400389cf0d7e0144361804b04f6026c088851d0d6a27c40118027258a267c11280070d6a49944f388b707c2018a013c9cf0d6a1794011c0070d361a1c136401f809e0bf200bc001000d00563338a411fea0c5a008c4c9091618e40818336801f00ac02a8036801b2df4282808c800f005c003809f052601d4163800d01260104124800e801b02d400b807508ee0a4c00386a701a200345378094801b0344008801719c202d400380150dc60a4c00f8087023a01d4353809f0a4e003200fc0110a8200ca00bc0b5002e066c00a4017802e11fc0088527000e0a4c33880d11986025200bc007052603fc00a86e305f2044402a8017064201b400f80150dc60c84007806d0126158c00382c70ce21a9c06887b92726076403d897f01e5007e02a81110992053c254839500ca01c200bc05f000e1a9c07f80d1052619c400b87b92462329c0704017852619c400380ff00221a9c06887b92462005c0538ca700f5005e07f901d0fae150485980f7029e009c264838101ae10ba00ac0110a82001c35380d1013e0a4c07486710f721fa400a8075016a3ff40074015802a00442a08293000e03a406886a7058e490407b8671029e005c29284c901ae218a00bc01500221504149800701d2034435382f90ce21e5494d801f025e033419a401580220a4c0688671020a02d2008c0b5011e0674047808d08fe027c2838007052619c405b80d1012a04cc85980f701ca131470a851d0cbe24fc292814a800f001c03e809f0082010c00880d10526005435286a3011a00cc049401580be19c40ea825b01fe02a403b40118046033a003c01500fa024c0088007052603fc35180d100d5004600b809301ee001c14980ff0ce21a8c068883b0ffe203c04f8053011e00440a7840302a5014e07b800701fe0234201800f21e6086c70a81970cce317200bc09301a2001c14986a300c1005600b807d0c3a005414983b301c603fc0688053001d005e046861d00fa005418e8231002e20fc45e40178c3a4d0400b4071827650d4040406181fe0184072856a80d715ac03040699ede421c0a3907480cb039c0a880bb221100ae01582d1244e06fc520894a80b3461c7e88149231d00ce04480e901a6017c02081d5001e055c019806080870194021829300b2001c06f800f0c320184020803382b200cc0714059800e069c044401d88a221ba00ac007063e01a406f80150246047400e8059027201ac03f888e80d70c7c2fc920480b30474091831f027a04ec365817e802b001c0698007063e01a400a8b7d0d4a0162032c007011101660078061052603649c64043800e017a00ac00700be001c0698061063e01a400380df00860a4c338808f021a48c400a40538ac219c4352879500c20a3405a4043863e36cc290812300aa04ec03887a5026203d2012c1150449001e03c8053008600941a080070526003c032822502460162032c065024d016618f8db3067e16dc29086d10682001c2f58293001e089402c875100aa04ec9f392af286a2b6c03585c5061209cc0e88a6d122a042a03cc02500a6010c292833f001e001c30886a30cda020c093888f0fa602e202cc07919cd014e0128043067e003c00386110d460a4c18f8537011a064c26d80c1019603dc13c4043833a001c18f80430106048c08e8081027a0164090807f061a444c87b80528107003c5be86a30cda184441d87ed01aa118403a4043801e001c2b18611052619b402180ec80cb158c308866d008702d404e86a308fe019420187b90086364c293808280cb02c434185c0804b008c18f8025011609840348a23043608a40598065000e0a4c00780a1024e1d42059c025043608a40458261063e01a4511800f000e18442f582930cc21a2418980e30246056c05e40658db2) (ReplayFast.packedGroup 6 0xca441380710c422b6472e80971a75002e02080050006011c2e2800b002207b40fa805a80230014682400b980600160018005008200040ec85cb002e2df45668098800b000402085cb001615840068047006e000c0ec80070009002e00180410ac2172c0ec800b006a11dc23d847d03da07642e58681058a15841c884972442086477f878500ae1d843c98825042e043c3f882ef020e13742d180c924fa05e40dd8441114d000e0018040801f179402340039922003c02681e3006603740018046801f000400b8b7d008e003c02980810022012401b85c51896325c30e8135183e32544fd8a4501e21a943538ecd0c42011461683e707e2174409682310606205a008ccbb000231b2007c0010186000402385e50b8a005c0378b7d003d00260298046800b2b248dc4001812200dc00d8005002e0002002c00500f9000600980370012006c01e80010042004400c8043064e08b41688063007e183c18e806d00ea071c2e2800f002a073c25484ab0abe0e0407b802d003a0aac02090e51ba229c42b590bb00a1007602080371005006e01385e48027009c04885e500be018c03a805d001200040108011005e2edc0028009002e017c03184a9014601548a1801a801742bc9ab4005872a0e5c0048029095612340008021006200140058227045a022a005c3950052053c00484ab0cbe00041cb848d004200c4002917d028206b4120804b0cce124c0138063002e01c403b80830036024c04085c507e20be419f8cd3063a005403c81d100720554027800b018a004c055806101b600740118f4d0b3a3d42011c03b1452021200ecfbb029a3d6a009cc951a12396c63f8e6280173ec47e48fc11f7e3e747a78fc30bde2402002c027119a0e545338029029e00741cb80090956123432f8001004200c40d682410096198c2498063002e01dc041801b00460fc400582f9067e334c18e8fe5045a1b4c00780050c6e0554218804f00263dcc7ac8fc7029a3ee2009c9d7092601947c680131eca3d747b180c702f60eaa032c06101b601943988729020200ec7ab406582f6036c127811880c33de47bd814d1e95013e39b83d300ce1c1438387670e261ca40428f8d0202036c800900305124b2a005d05d0015012e08f800a80930194005403d80c2002a01bc0490015009e00581250016011c029803d106625d40248027001212ac01b89c2807b002c0238049004e002409284b08053049400540278016012c023804900a600f41cc80a30b663f8c89b8027008208248b840278016011c0298399004e012c02491bd007a028c2d99137052246dc21c8593055601348fb809501121b9c9668241005206d495791b51a1e17bc312404b808e014c8c98ddb048a382201ec04700a600f2023c00b025601da022c11d010d00de025808e804f014c2d6815d0089009632380068047005c0318024800300dc020800105c601543528017004e013c02380230066140c03f80a8804f00040208069009a02440f180038136009a000c00b024a01ac020800100062a82000c06b00820004001c1d5012200dc00484b103c60e042e2804d004e000c142808c80d701045c6801701222ffc2e2806b0d4a2f5c08b8c0280d7002c01b8125029d01a6034806b002e2ffa035c03705c60154352806901ba02442e28bd7022e0232034c2af0081011600580a300922042012c02500f5002e022806b001601a40208045006e38045be8c8b19fa393c04f8e228017010404e8069008a00dc5be8469001605846e18ccd1bb601cc6dd809fa3921a74690409d80d60112034c0690089026e8f481d6807b005c234402d80022a82001c0030059006e001801a8043000c0104007807a001a04ac0032675024e084800680df001c001806e812326ec003408f800e000c056408d800605a2045c0031432001a044c003133d020e53c800681032594003407f80062e9203ed3c3000d01ee932800680f3000c96140779e22001a03ad13d000d01c6748800680d7134c003406989a2001a032c697000d018e36f800680c31a54003405f8d0a001a02ec4c7000d016e0018d6c80b3000c6b740538bbe001a028c0031959013e0018cae809b000c15d40498d32001a023c0031769008e0018d688027001c00984c72105004e00380130372421a009c023002641ca011c047004641a4001899f10c9011e2e280688047010410a8f6e8027050c7b7400b800e15b400380130016463c229845526bd002e003800b008a132c1d2839f00b1004e003800b008a132c1cf8587242e1ba2005d1030016459c7e8820f0045002e0039103008a132c7e88023042607f48cf800b0bca16cc14b801300b1008e00380450996008a022c869000d010e0178861045a4a2201bc4cb000d00060018c39000e010c0228001008201cc00180070002322c28780a5100e0c9c40f926500de149464b86a3006d011600386df2279010e64a8003008630e2008c0111891010e00380011916132c78885c5192227ec0218327000e1b7c34286d70c4227ec2b0866d0002322c2878041183e317c07589b313c62e344128c2d012e2fa2021c66d00120bec1a486a50f5a015440c8a55095100de83888570cda3242019c003187100ae66d8c6d0006001c16280170056357420485c51c12010408987f303b201743c483270652499469783c917cd00ae00b8cdb0082)) (q (ReplayFast.packedGroup 3 0x2e0078047008200dc001800b000e29c403788f1009a3bd2003c64703b2001a006c00f0006004c02385c5006e01040ec8025002e006c41181d9015e0054037801080030004006401b80022df200cc001073100560008e0e802300045f3400b800a009c02c4005800a016c00b8011000a2b8c0028e4f00c6010400580050b26011c01b80150d4a1a9c35180451a72340c0e381ed1da900560058021000a000c020800100c6011c01e8b7d0ce23414162868103da0bac1938191033201c436c862f0a4a284c129401380023822008c00100c6011c2e281550056000c07d804100160014682868103da0dec0d8878b064e) (q (ReplayFast.packedGroup 1 0x3c02380410b8a00340018001001600440098a132371004e0238041000617148dc806f13d1004600b800d008e00dc00c84691c9e376c1228161236d) (ReplayFast.packedGroup 0 0x8009000a000c72d8017008e171401b8041000e394408b8de08003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29097 : (runProg 6 (evenMask 217) (s29097,get4 s29097 0) p29097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h68 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29097 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,Z6904,(R u1 Z4 1)⟩,⟨(R Z969 u91 91),Z4564,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,(R Z5299 u114 114),Z1871,Z1871⟩,⟨Z2758,(R (R Z5771 u56 56) u120 120),Z2758,Z2758⟩⟩,⟨⟨Z247,(R Z4064 u91 91),Z7162,Z247⟩,⟨(R u7 Z1132 7),(R Z4911 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R Z5393 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),(R Z6022 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4224,(R Z7525 u28 28),(R Z462 u12 12)⟩,⟨(R Z1470 u30 30),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,(R (R Z5494 u91 91) u114 114),Z2348,Z2348⟩,⟨Z3339,(R Z6546 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4383,(R Z7738 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1712,(R (R Z5197 u90 90) u102 102),Z1712,Z1712⟩,⟨Z2572,(R (R (R Z5660 u56 56) u102 102) u120 120),Z2572,Z2572⟩,⟨Z3547,(R Z6757 u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,Z6965,(R u65 Z26 65)⟩,⟨Z1046,(R (R Z4600 u107 107) u114 114),Z1046,Z1046⟩,⟨Z1931,(R (R Z5325 u90 90) u91 91),Z1931,Z1931⟩,⟨Z2825,(R Z5798 u107 107),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4092,Z7242,(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u44 44),(R Z5424 u91 91),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3123,Z6227,Z3123,Z3123⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4268 u90 90),(R Z7584 u44 44),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),(R Z5534 u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,(R Z6614 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z800 80),Z4439,(R (R Z7764 u28 28) u44 44),(R u80 Z800 80)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5224 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2635,(R Z5693 u114 114),Z2635,Z2635⟩,⟨Z3608,(R Z6809 u68 68),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,Z7003,(R u1 Z43 1)⟩,⟨Z1076,(R Z4652 u114 114),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R (R Z5354 u90 90) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R (R Z4128 u84 84) u90 90),Z7314,Z334⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5006 u102 102) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2279,(R (R (R Z5455 u91 91) u102 102) u107 107),Z2279,Z2279⟩,⟨(R u126 Z3208 126),Z6395,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z629,(R (R (R Z4303 u56 56) u90 90) u120 120),Z7625,Z629⟩,⟨(R u127 Z1595 127),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2454,Z5591,Z2454,Z2454⟩,⟨Z3446,(R Z6695 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),Z4496,Z7825,(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),(R Z5252 u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2664,(R (R Z5721 u102 102) u107 107),Z2664,Z2664⟩,⟨Z3645,(R Z6833 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R Z7097 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R (R Z4699 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2048,(R (R Z5371 u90 90) u102 102),Z2048,Z2048⟩,⟨(R u121 Z2957 121),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4172 u84 84),Z7364,(R u1 Z396 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5043 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,(R (R Z5474 u91 91) u107 107),Z2310,Z2310⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6470,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4339 u91 91),Z7675,(R u80 Z679 80)⟩,⟨(R u1 Z1663 1),(R Z5168 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3509,(R Z6735 u68 68),Z3509,Z3509⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4531 u102 102) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1839 u44 44),(R Z5271 u114 114),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R (R Z5744 u56 56) u102 102) u120 120),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3694,(R Z6858 u68 68),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,Z6911,(R u1 Z13 1)⟩,⟨Z976,Z4570,Z976,Z976⟩,⟨Z1897,Z5308,Z1897,Z1897⟩,⟨(R Z2769 u125 125),(R (R (R Z5776 u56 56) u114 114) u120 120),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z270,Z4074,Z7176,Z270⟩,⟨(R u7 Z1141 7),(R Z4917 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z5399 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6050,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4232 u114 114),Z7540,(R u76 Z479 76)⟩,⟨Z1484,(R (R Z5078 u84 84) u90 90),Z1484,Z1484⟩,⟨(R u62 Z2358 62),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,(R (R Z6555 u28 28) u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),(R Z4399 u114 114),(R (R Z7744 u28 28) u44 44),(R u71 Z742 71)⟩,⟨Z1723,(R Z5201 u90 90),Z1723,Z1723⟩,⟨Z2581,(R (R Z5669 u56 56) u120 120),Z2581,Z2581⟩,⟨Z3566,(R Z6766 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z6974,(R u65 Z30 65)⟩,⟨Z1051,(R (R (R Z4612 u56 56) u107 107) u120 120),Z1051,Z1051⟩,⟨Z1945,(R (R Z5334 u90 90) u114 114),Z1945,Z1945⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z5803 u107 107) u114 114),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4099 u114 114),(R Z7251 u28 28),(R u71 Z321 71)⟩,⟨Z1177,(R Z4958 u91 91),Z1177,Z1177⟩,⟨Z2183,(R (R Z5434 u91 91) u107 107),Z2183,Z2183⟩,⟨(R u62 Z3181 62),Z6350,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4274 u90 90),(R Z7591 u28 28),(R u76 Z588 76)⟩,⟨Z1554,(R Z5105 u84 84),Z1554,Z1554⟩,⟨Z2406,(R (R (R Z5539 u56 56) u102 102) u120 120),Z2406,Z2406⟩,⟨Z3413,(R Z6638 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4458 u56 56) u120 120),Z7776,(R u80 Z804 80)⟩,⟨Z1768,Z5237,Z1768,Z1768⟩,⟨Z2642,(R (R Z5699 u56 56) u120 120),Z2642,Z2642⟩,⟨Z3613,(R Z6813 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,Z7016,(R u65 Z67 65)⟩,⟨Z1083,(R (R Z4663 u56 56) u120 120),Z1083,Z1083⟩,⟨(R u71 Z2012 71),(R Z5358 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),(R (R Z5835 u56 56) u120 120),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4147 u84 84) u102 102),Z7332,(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z5015 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2283 76),(R (R Z5459 u91 91) u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u127 Z3246 127),(R Z6411 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z641,(R Z4307 u90 90),(R Z7639 u44 44),Z641⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z5600 u102 102),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3454,Z6711,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),(R Z4514 u102 102),(R Z7845 u44 44),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),Z5256,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2669,(R (R Z5726 u102 102) u114 114),Z2669,Z2669⟩,⟨Z3653,(R Z6838 u68 68),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z164,Z3881,Z7123,Z164⟩,⟨Z1115,(R (R Z4710 u56 56) u120 120),Z1115,Z1115⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5376 u90 90) u114 114),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z5899,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7386,(R u65 Z421 65)⟩,⟨(R Z1362 u28 28),Z5052,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2319,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z2319,Z2319⟩,⟨(R u126 Z3306 126),(R Z6494 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4350 u91 91),(R (R Z7693 u28 28) u44 44),(R u80 Z689 80)⟩,⟨(R u1 Z1675 1),(R Z5174 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2524 57),(R (R Z5635 u56 56) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,(R Z6740 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4539 u102 102),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1849,(R Z5278 u107 107),Z1849,Z1849⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z5753 u107 107),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3710,(R (R Z6865 u44 44) u68 68),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z6921,(R u1 Z18 1)⟩,⟨Z983,(R (R Z4579 u56 56) u120 120),Z983,Z983⟩,⟨(R Z1919 u102 102),(R (R (R Z5316 u90 90) u91 91) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 Z2777 62),Z5784,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4079 u102 102),Z7208,(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R Z4931 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6079,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4254 u90 90) u91 91),(R Z7557 u44 44),Z493⟩,⟨(R Z1495 u125 125),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2365 62),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,Z6577,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z4412 u56 56) u120 120),(R (R Z7750 u28 28) u44 44),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1732,(R (R Z5211 u91 91) u102 102),Z1732,Z1732⟩,⟨Z2586,(R Z5681 u114 114),Z2586,Z2586⟩,⟨Z3572,(R (R Z6775 u44 44) u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z6987,(R u65 Z34 65)⟩,⟨Z1058,(R Z4627 u114 114),Z1058,Z1058⟩,⟨Z1977,(R (R Z5341 u90 90) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2866 127),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4108,Z7259,(R u71 Z326 71)⟩,⟨Z1203,(R Z4964 u91 91),Z1203,Z1203⟩,⟨Z2188,(R Z5441 u91 91),Z2188,Z2188⟩,⟨(R u126 Z3200 126),Z6370,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z602,(R Z4281 u90 90),(R Z7595 u28 28),Z602⟩,⟨Z1565,(R (R Z5118 u84 84) u107 107),Z1565,Z1565⟩,⟨(R Z2427 u63 63),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3424,Z6650,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R Z4478 u107 107),(R Z7799 u44 44),(R u1 Z817 1)⟩,⟨Z1777,(R Z5241 u114 114),Z1777,Z1777⟩,⟨Z2647,(R Z5709 u102 102),Z2647,Z2647⟩,⟨Z3617,(R Z6818 u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,Z7024,(R u65 Z71 65)⟩,⟨Z1092,(R Z4676 u114 114),Z1092,Z1092⟩,⟨(R u71 Z2019 71),(R (R Z5363 u90 90) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4154 u84 84) u107 107),Z7336,(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5030 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),(R (R Z5464 u91 91) u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3256 127),Z6430,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z650,(R Z4322 u91 91),(R Z7650 u28 28),Z650⟩,⟨(R u80 Z1638 80),(R Z5150 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2487 80),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3477,(R Z6724 u68 68),Z3477,Z3477⟩⟩,⟨⟨Z864,(R (R Z4520 u102 102) u107 107),Z864,Z864⟩,⟨Z1822,(R Z5261 u102 102),Z1822,Z1822⟩,⟨Z2676,(R (R Z5732 u102 102) u114 114),Z2676,Z2676⟩,⟨Z3665,(R (R Z6843 u28 28) u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4050 u84 84),Z7145,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R Z4722 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z2081 u120 120),(R (R Z5382 u90 90) u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5974 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4208,(R Z7497 u44 44),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R Z5060 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2332,(R Z5484 u91 91),Z2332,Z2332⟩,⟨Z3321,Z6514,Z3321,Z3321⟩⟩,⟨⟨Z705,(R Z4362 u91 91),(R Z7708 u44 44),Z705⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R (R Z5647 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,(R (R Z6744 u44 44) u68 68),Z3525,Z3525⟩⟩,⟨⟨Z935,(R (R (R Z4544 u56 56) u102 102) u120 120),Z935,Z935⟩,⟨Z1856,(R Z5283 u107 107),Z1856,Z1856⟩,⟨Z2740,(R Z5759 u107 107),Z2740,Z2740⟩,⟨Z3716,(R Z6873 u68 68),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,Z6950,(R u65 Z22 65)⟩,⟨(R Z994 u28 28),(R Z4592 u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1923,(R (R Z5320 u90 90) u91 91),Z1923,Z1923⟩,⟨(R u62 Z2790 62),(R Z5791 u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4086 u107 107),Z7221,(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z4942 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2154,(R Z5413 u90 90),Z2154,Z2154⟩,⟨Z3117,Z6162,Z3117,Z3117⟩⟩,⟨⟨(R Z515 u12 12),(R Z4262 u90 90),(R Z7574 u44 44),(R Z515 u12 12)⟩,⟨(R Z1499 u125 125),(R (R (R Z5093 u84 84) u91 91) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2380 126),(R Z5521 u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z6594,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4431,(R Z7754 u28 28),(R u80 (R u76 Z795 76) 80)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5216 u91 91) u114 114),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2623,Z5688,Z2623,Z2623⟩,⟨Z3591,(R (R Z6802 u44 44) u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z6996 u28 28),(R u1 Z39 1)⟩,⟨Z1072,(R (R Z4639 u56 56) u120 120),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2934 57),Z5821,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4114,Z7278,(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R (R Z4988 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,(R (R Z5448 u91 91) u114 114),Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z6379,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,(R (R Z4291 u90 90) u114 114),(R Z7614 u44 44),Z620⟩,⟨(R u127 Z1583 127),(R Z5128 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2437 127),(R Z5573 u114 114),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3430,Z6683,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z827 1),Z4488,Z7810,(R u1 Z827 1)⟩,⟨Z1788,Z5248,Z1788,Z1788⟩,⟨Z2660,(R Z5713 u102 102),Z2660,Z2660⟩,⟨Z3627,(R Z6826 u68 68),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,Z7047,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z4683 u56 56) u114 114) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,(R (R (R Z5367 u90 90) u102 102) u114 114),Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4163 u84 84),Z7347,(R u71 Z370 71)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5034,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2297,(R Z5469 u91 91),Z2297,Z2297⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6443,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4334 u91 91) u107 107),Z7667,(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),(R Z5155 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2498 80),(R Z5611 u114 114),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3501,(R Z6728 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z879,(R Z4526 u102 102),Z879,Z879⟩,⟨Z1830,(R Z5266 u102 102),Z1830,Z1830⟩,⟨Z2686,(R (R Z5739 u102 102) u114 114),Z2686,Z2686⟩,⟨Z3677,(R Z6849 u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4059 u90 90),Z7155,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R Z4905 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z5998 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,Z4215,(R Z7512 u28 28),Z446⟩,⟨Z1447,(R Z5065 u84 84),Z1447,Z1447⟩,⟨(R Z2344 u125 125),(R Z5489 u91 91),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3326,Z6530,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4374,(R Z7723 u44 44),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5188 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,(R Z5656 u102 102),Z2563,Z2563⟩,⟨Z3533,(R Z6752 u68 68),Z3533,Z3533⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z4556 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1867 u68 68),Z5290,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2749,Z5764,Z2749,Z2749⟩,⟨Z3735,(R (R Z6879 u44 44) u68 68),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,Z6905,(R u1 Z5 1)⟩,⟨Z971,(R Z4566 u114 114),Z971,Z971⟩,⟨Z1879,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1879,Z1879⟩,⟨Z2761,Z5772,Z2761,Z2761⟩⟩,⟨⟨Z267,Z4067,(R Z7163 u44 44),Z267⟩,⟨(R u7 Z1135 7),(R Z4913 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),(R Z6026 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4225,(R Z7526 u28 28),(R u76 Z470 76)⟩,⟨(R Z1472 u30 30),(R Z5071 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),(R (R Z5495 u91 91) u114 114),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,(R Z6547 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4386 u107 107),(R Z7739 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1717,(R Z5198 u90 90),Z1717,Z1717⟩,⟨Z2573,(R Z5661 u102 102),Z2573,Z2573⟩,⟨Z3550,(R Z6758 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R Z6967 u44 44),(R u65 Z27 65)⟩,⟨Z1047,(R Z4602 u107 107),Z1047,Z1047⟩,⟨Z1935,(R (R Z5329 u90 90) u102 102),Z1935,Z1935⟩,⟨Z2838,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),Z4095,(R Z7248 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z4955 u91 91) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2167,(R (R Z5425 u91 91) u114 114),Z2167,Z2167⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6245,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4270 u90 90) u102 102),(R Z7588 u28 28),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),(R (R Z5100 u84 84) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2396 u102 102),(R Z5535 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3386,Z6622,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4443,(R Z7766 u28 28),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5231,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2637,(R Z5694 u114 114),Z2637,Z2637⟩,⟨Z3609,(R Z6810 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,Z7010,(R u1 Z44 1)⟩,⟨Z1077,Z4659,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5355 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z5830,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4131 u84 84) u91 91),Z7320,(R u7 Z335 7)⟩,⟨Z1235,(R Z5007 u102 102),Z1235,Z1235⟩,⟨Z2280,(R (R Z5456 u91 91) u102 102),Z2280,Z2280⟩,⟨(R u126 Z3209 126),Z6398,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z631,(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7627 u44 44),Z631⟩,⟨(R Z1600 u91 91),(R (R Z5141 u84 84) u102 102),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5595 u56 56) u120 120),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3449,(R Z6698 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4502 u56 56) u120 120),(R Z7828 u44 44),(R u65 Z847 65)⟩,⟨Z1814,Z5253,Z1814,Z1814⟩,⟨Z2665,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2665,Z2665⟩,⟨Z3647,(R Z6834 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,Z7101,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z4700 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2052,(R (R Z5373 u90 90) u107 107),Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R (R Z5863 u56 56) u120 120),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7377,(R u1 Z398 1)⟩,⟨Z1355,(R (R (R Z5044 u56 56) u114 114) u120 120),Z1355,Z1355⟩,⟨Z2313,(R (R (R Z5475 u91 91) u107 107) u114 114),Z2313,Z2313⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6471,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4343 u91 91),Z7677,(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z5623 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z6736 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4532 u102 102) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1845,Z5272,Z1845,Z1845⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z5747 u56 56) u102 102) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3696,(R (R Z6859 u44 44) u68 68),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R Z6913 u44 44),(R u1 Z15 1)⟩,⟨Z977,Z4575,Z977,Z977⟩,⟨Z1908,(R (R Z5310 u56 56) u120 120),Z1908,Z1908⟩,⟨(R Z2770 u125 125),(R Z5777 u114 114),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z287,Z4075,(R Z7178 u28 28),Z287⟩,⟨(R u7 Z1143 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6055,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z481 76),Z4240,(R Z7542 u44 44),(R u76 Z481 76)⟩,⟨Z1485,(R (R Z5080 u84 84) u90 90),Z1485,Z1485⟩,⟨(R u62 Z2360 62),(R Z5501 u91 91),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,(R Z6562 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4402,(R Z7745 u28 28),(R u71 Z745 71)⟩,⟨Z1724,(R Z5204 u90 90),Z1724,Z1724⟩,⟨Z2582,Z5670,Z2582,Z2582⟩,⟨Z3568,(R Z6767 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z6976,(R u65 Z31 65)⟩,⟨Z1053,(R Z4614 u107 107),Z1053,Z1053⟩,⟨Z1946,(R Z5336 u90 90),Z1946,Z1946⟩,⟨(R u127 Z2862 127),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4100 u114 114),(R Z7252 u28 28),(R u71 Z322 71)⟩,⟨Z1182,(R Z4959 u91 91),Z1182,Z1182⟩,⟨Z2185,(R Z5436 u91 91),Z2185,Z2185⟩,⟨(R u62 Z3182 62),Z6358,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4275 u90 90),(R Z7592 u28 28),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1558,(R (R Z5109 u84 84) u114 114),Z1558,Z1558⟩,⟨Z2408,Z5544,Z2408,Z2408⟩,⟨Z3415,(R Z6639 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4459 u56 56) u120 120),Z7782,(R u80 Z808 80)⟩,⟨Z1771,(R Z5238 u107 107),Z1771,Z1771⟩,⟨Z2644,(R (R Z5702 u56 56) u120 120),Z2644,Z2644⟩,⟨Z3614,(R (R Z6814 u44 44) u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R Z7018 u44 44),(R u65 Z68 65)⟩,⟨Z1086,(R (R Z4664 u56 56) u120 120),Z1086,Z1086⟩,⟨(R u71 Z2013 71),(R Z5359 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),(R Z5838 u114 114),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4148 u84 84) u102 102),(R Z7333 u28 28),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z5016,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),(R (R Z5460 u91 91) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 Z3247 127),Z6418,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z644,(R Z4314 u91 91),(R Z7646 u28 28),Z644⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5146 u84 84) u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2482,(R Z5601 u102 102),Z2482,Z2482⟩,⟨Z3456,(R Z6714 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),(R Z4515 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5258 u102 102),Z1818,Z1818⟩,⟨Z2670,(R Z5728 u102 102),Z2670,Z2670⟩,⟨Z3656,(R (R Z6840 u28 28) u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3915 u91 91),(R Z7131 u28 28),(R Z165 u12 12)⟩,⟨Z1116,(R (R Z4711 u56 56) u120 120),Z1116,Z1116⟩,⟨(R Z2078 u102 102),(R Z5378 u90 90),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5915 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4182 u84 84),Z7489,(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5054 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,(R (R Z5479 u91 91) u107 107),Z2320,Z2320⟩,⟨Z3317,Z6498,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z7694 u28 28),(R u80 Z692 80)⟩,⟨(R u1 Z1678 1),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2525 57),(R Z5638 u114 114),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3521,(R Z6741 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4540 u102 102),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1850,(R (R Z5279 u107 107) u114 114),Z1850,Z1850⟩,⟨Z2719,(R Z5754 u107 107),Z2719,Z2719⟩,⟨Z3712,(R Z6867 u68 68),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R Z6922 u28 28),(R u65 Z19 65)⟩,⟨Z986,(R (R Z4580 u56 56) u120 120),Z986,Z986⟩,⟨(R Z1920 u102 102),(R (R Z5317 u90 90) u91 91),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2780 62),(R (R Z5786 u56 56) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4080 u102 102),Z7209,(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),Z4933,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R (R Z5406 u90 90) u114 114),Z2136,Z2136⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6094,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4255 u90 90) u91 91),Z7559,Z509⟩,⟨(R Z1496 u125 125),(R (R Z5086 u84 84) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2367 62),(R Z5510 u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z6578,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z788 80),Z4414,(R Z7751 u28 28),(R u80 Z788 80)⟩,⟨Z1735,(R Z5212 u91 91),Z1735,Z1735⟩,⟨Z2613,Z5683,Z2613,Z2613⟩,⟨Z3574,(R (R Z6796 u28 28) u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z6988 u44 44),(R u1 Z36 1)⟩,⟨Z1064,Z4630,Z1064,Z1064⟩,⟨(R u7 Z1981 7),(R Z5342 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2868 127),(R Z5817 u114 114),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4110 u56 56) u120 120),Z7267,(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),(R Z4980 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2200,(R (R Z5443 u91 91) u102 102),Z2200,Z2200⟩,⟨(R u126 Z3201 126),Z6374,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,(R Z4283 u90 90),(R Z7596 u28 28),Z609⟩,⟨Z1574,(R (R Z5121 u84 84) u114 114),Z1574,Z1574⟩,⟨Z2429,Z5559,Z2429,Z2429⟩,⟨Z3425,Z6666,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z821 1),(R Z4480 u107 107),Z7801,(R u1 Z821 1)⟩,⟨Z1779,Z5243,Z1779,Z1779⟩,⟨Z2649,(R Z5710 u102 102),Z2649,Z2649⟩,⟨Z3618,(R Z6822 u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3863,Z7026,(R Z87 u68 68)⟩,⟨Z1095,(R Z4679 u114 114),Z1095,Z1095⟩,⟨(R u71 Z2021 71),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),Z5845,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4155 u84 84) u107 107),Z7337,(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z5031,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2288 76),(R Z5465 u91 91),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3257 127),(R Z6434 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z651,(R (R Z4327 u91 91) u102 102),Z7654,Z651⟩,⟨(R u80 Z1640 80),(R (R Z5151 u84 84) u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2488,(R Z5608 u107 107),Z2488,Z2488⟩,⟨Z3491,(R Z6725 u68 68),Z3491,Z3491⟩⟩,⟨⟨Z873,(R Z4522 u102 102),Z873,Z873⟩,⟨Z1824,(R (R Z5262 u102 102) u114 114),Z1824,Z1824⟩,⟨Z2680,(R Z5734 u102 102),Z2680,Z2680⟩,⟨Z3670,(R (R (R Z6844 u28 28) u44 44) u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4051 u84 84),Z7147,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R (R Z4723 u56 56) u120 120),Z1123,Z1123⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5383 u90 90) u107 107),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5978 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4211 u102 102),Z7503,(R u65 Z431 65)⟩,⟨Z1367,(R (R Z5062 u84 84) u102 102),Z1367,Z1367⟩,⟨Z2334,(R (R (R Z5485 u56 56) u91 91) u120 120),Z2334,Z2334⟩,⟨Z3323,(R Z6518 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),(R Z4364 u91 91),Z7712,(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z5181 u84 84) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z5648,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,(R Z6745 u68 68),Z3527,Z3527⟩⟩,⟨⟨Z938,(R Z4548 u102 102),Z938,Z938⟩,⟨Z1858,Z5285,Z1858,Z1858⟩,⟨Z2741,Z5761,Z2741,Z2741⟩,⟨Z3719,(R (R Z6874 u44 44) u68 68),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R Z6955 u44 44),(R u65 Z23 65)⟩,⟨Z1023,(R Z4594 u107 107),Z1023,Z1023⟩,⟨Z1925,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1925,Z1925⟩,⟨(R u62 Z2792 62),(R Z5792 u107 107),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4087 u107 107),Z7225,(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z4945 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u44 44),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3118,(R Z6194 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4263 u90 90),(R Z7578 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1530 126),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2384 126),Z5525,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3380,Z6595,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4434 u107 107),(R (R Z7759 u28 28) u44 44),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1760 u102 102),(R Z5218 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2629,Z5689,Z2629,Z2629⟩,⟨Z3593,(R Z6806 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R (R Z6997 u28 28) u44 44),(R u1 Z40 1)⟩,⟨Z1073,(R (R Z4640 u56 56) u120 120),Z1073,Z1073⟩,⟨(R u7 Z1990 7),(R Z5350 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),(R Z5823 u114 114),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4124 u84 84),(R Z7283 u44 44),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4997,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2210 u44 44),(R Z5450 u91 91),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3205 126),Z6382,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,(R (R Z4292 u90 90) u114 114),(R Z7619 u44 44),Z621⟩,⟨(R u127 Z1588 127),(R (R Z5132 u84 84) u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3441,Z6686,Z3441,Z3441⟩⟩,⟨⟨Z833,(R Z4489 u114 114),(R Z7813 u44 44),Z833⟩,⟨Z1790,(R Z5249 u107 107),Z1790,Z1790⟩,⟨Z2661,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2661,Z2661⟩,⟨Z3635,(R Z6828 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,Z7062,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z4684 u56 56) u114 114) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,(R (R Z5368 u90 90) u102 102),Z2041,Z2041⟩,⟨(R u121 Z2953 121),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4166 u84 84) u114 114),(R Z7356 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5036 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2300,(R (R (R Z5470 u56 56) u91 91) u120 120),Z2300,Z2300⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6450,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4335 u91 91) u107 107),(R Z7669 u44 44),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1652 80),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2500 80),Z5613,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3503,(R Z6730 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z882,(R Z4527 u102 102),Z882,Z882⟩,⟨Z1831,(R Z5268 u107 107),Z1831,Z1831⟩,⟨(R Z2689 u56 56),(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3689,(R Z6850 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4060 u90 90),Z7158,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R (R Z4906 u84 84) u91 91),Z1127,Z1127⟩,⟨(R u57 Z2091 57),(R (R Z5388 u90 90) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3021 57),(R Z6002 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,Z4216,Z7513,Z459⟩,⟨Z1461,(R Z5066 u84 84),Z1461,Z1461⟩,⟨(R Z2345 u125 125),(R Z5490 u91 91),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3327,(R Z6538 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z723 7),Z4375,(R Z7734 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2566,(R (R Z5657 u102 102) u114 114),Z2566,Z2566⟩,⟨Z3534,(R Z6753 u68 68),Z3534,Z3534⟩⟩,⟨⟨(R Z966 u84 84),Z4558,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1868 u68 68),(R Z5292 u114 114),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2751,(R (R Z5765 u56 56) u120 120),Z2751,Z2751⟩,⟨Z3737,(R (R Z6880 u44 44) u68 68),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R Z6907 u28 28),(R u1 Z6 1)⟩,⟨Z973,(R Z4567 u114 114),Z973,Z973⟩,⟨Z1893,(R Z5301 u114 114),Z1893,Z1893⟩,⟨(R Z2766 u125 125),(R Z5774 u114 114),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z268,Z4070,Z7164,Z268⟩,⟨(R u7 Z1137 7),(R Z4914 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),(R Z5395 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6046,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z473,Z4227,(R Z7529 u28 28),Z473⟩,⟨Z1474,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1474,Z1474⟩,⟨(R u62 Z2354 62),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,(R Z6550 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4390,(R Z7741 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1718,(R (R Z5199 u90 90) u107 107),Z1718,Z1718⟩,⟨Z2576,(R Z5666 u114 114),Z2576,Z2576⟩,⟨Z3563,(R Z6759 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R Z6972 u28 28),(R u65 Z28 65)⟩,⟨Z1049,(R Z4604 u107 107),Z1049,Z1049⟩,⟨Z1937,(R Z5330 u90 90),Z1937,Z1937⟩,⟨(R Z2848 u56 56),(R Z5800 u107 107),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4096,(R Z7249 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z4956 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R (R Z5432 u91 91) u102 102),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6254 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4271 u90 90) u102 102),(R Z7589 u28 28),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u126 Z1546 126),(R Z5102 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z5537 u102 102),Z2401,Z2401⟩,⟨Z3388,Z6626,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4444,(R Z7768 u28 28),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1765,Z5235,Z1765,Z1765⟩,⟨Z2638,(R (R (R Z5695 u56 56) u114 114) u120 120),Z2638,Z2638⟩,⟨Z3610,(R Z6811 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,Z7011,(R u1 Z45 1)⟩,⟨Z1079,Z4660,Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z5356 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R (R Z5832 u56 56) u120 120),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4132 u84 84) u91 91),(R Z7322 u28 28),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5008 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),(R (R Z5457 u91 91) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6406,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z632,(R Z4305 u90 90),(R Z7628 u44 44),Z632⟩,⟨Z1606,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1606,Z1606⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z5598 u102 102),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3451,Z6702,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4504 u56 56) u120 120),(R Z7843 u44 44),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),Z5254,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2666,(R (R Z5723 u102 102) u107 107),Z2666,Z2666⟩,⟨Z3649,(R (R Z6835 u44 44) u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3878,Z7102,(R Z162 u12 12)⟩,⟨Z1112,Z4702,Z1112,Z1112⟩,⟨(R Z2053 u56 56),(R Z5374 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7383,(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5048 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2316,(R (R Z5476 u91 91) u107 107),Z2316,Z2316⟩,⟨(R u126 Z3302 126),Z6486,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z686,(R Z4344 u91 91),(R Z7691 u28 28),Z686⟩,⟨(R u1 Z1668 1),(R Z5170 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z5628,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R Z6737 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4537 u102 102),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1846,Z5273,Z1846,Z1846⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z5748 u102 102),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3703,(R Z6861 u68 68),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,Z6918,(R u1 Z16 1)⟩,⟨Z980,Z4576,Z980,Z980⟩,⟨Z1911,(R (R Z5313 u90 90) u91 91),Z1911,Z1911⟩,⟨(R Z2771 u125 125),(R (R Z5780 u56 56) u120 120),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z290,Z4076,Z7182,Z290⟩,⟨(R u7 Z1145 7),(R Z4919 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5401 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6058,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4243 u56 56) u120 120),Z7546,Z484⟩,⟨Z1487,(R (R Z5081 u84 84) u90 90),Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,(R Z6563 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4410 u56 56) u120 120),(R Z7748 u28 28),(R u71 Z746 71)⟩,⟨Z1726,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1726,Z1726⟩,⟨Z2584,(R Z5676 u107 107),Z2584,Z2584⟩,⟨Z3569,(R Z6772 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R Z6978 u44 44),(R u65 Z32 65)⟩,⟨Z1054,Z4623,Z1054,Z1054⟩,⟨Z1949,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1949,Z1949⟩,⟨Z2864,(R Z5809 u107 107),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z324 71),Z4102,(R (R Z7253 u28 28) u44 44),(R u71 Z324 71)⟩,⟨Z1183,(R (R Z4960 u91 91) u114 114),Z1183,Z1183⟩,⟨Z2186,(R (R Z5437 u91 91) u114 114),Z2186,Z2186⟩,⟨(R u62 Z3191 62),(R Z6362 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4278 u90 90) u107 107),(R (R Z7593 u28 28) u44 44),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1559,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1559,Z1559⟩,⟨Z2412,Z5547,Z2412,Z2412⟩,⟨Z3417,Z6646,Z3417,Z3417⟩⟩,⟨⟨Z811,Z4474,(R Z7787 u44 44),Z811⟩,⟨Z1773,Z5239,Z1773,Z1773⟩,⟨Z2645,Z5703,Z2645,Z2645⟩,⟨Z3615,(R Z6815 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7022,(R u65 Z69 65)⟩,⟨Z1088,Z4668,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z5839 u114 114),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4150 u84 84),Z7334,(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),Z5017,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2285,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z2285,Z2285⟩,⟨(R u127 Z3254 127),Z6419,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z646,(R Z4315 u91 91),(R Z7647 u28 28),Z646⟩,⟨(R u80 Z1635 80),(R (R Z5148 u84 84) u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2484 80),(R (R Z5602 u102 102) u114 114),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3458,(R Z6718 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z856 65),(R Z4516 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R Z5259 u102 102) u107 107),Z1819,Z1819⟩,⟨Z2674,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2674,Z2674⟩,⟨Z3661,(R (R Z6841 u28 28) u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3927,(R Z7132 u28 28),(R Z166 u12 12)⟩,⟨Z1118,(R (R Z4712 u56 56) u120 120),Z1118,Z1118⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5954 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4191 u90 90),(R Z7491 u28 28),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R Z5057 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2323,(R Z5481 u91 91),Z2323,Z2323⟩,⟨Z3318,Z6502,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7695 u28 28),(R u80 Z693 80)⟩,⟨Z1680,(R Z5176 u84 84),Z1680,Z1680⟩,⟨Z2530,(R (R (R Z5640 u56 56) u114 114) u120 120),Z2530,Z2530⟩,⟨Z3522,(R Z6742 u68 68),Z3522,Z3522⟩⟩,⟨⟨Z926,(R (R (R Z4542 u56 56) u102 102) u120 120),Z926,Z926⟩,⟨Z1852,(R Z5281 u107 107),Z1852,Z1852⟩,⟨Z2726,(R Z5757 u107 107),Z2726,Z2726⟩,⟨Z3713,(R Z6869 u68 68),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,Z6926,(R u65 Z20 65)⟩,⟨Z989,Z4582,Z989,Z989⟩,⟨(R Z1921 u102 102),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2781 62),(R Z5789 u107 107),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4083,(R Z7217 u28 28),(R Z298 u102 102)⟩,⟨(R u71 Z1158 71),(R Z4939 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2141,(R (R (R Z5409 u56 56) u90 90) u120 120),Z2141,Z2141⟩,⟨Z3106,Z6095,Z3106,Z3106⟩⟩,⟨⟨Z512,(R (R Z4256 u90 90) u91 91),(R Z7568 u28 28),Z512⟩,⟨(R Z1497 u125 125),(R (R Z5089 u84 84) u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2368 62),Z5511,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,Z6579,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4422,(R Z7752 u28 28),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1740,(R (R Z5213 u91 91) u107 107),Z1740,Z1740⟩,⟨Z2619,(R (R Z5684 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3579,(R Z6799 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R Z6993 u28 28),(R u1 Z37 1)⟩,⟨Z1067,Z4635,Z1067,Z1067⟩,⟨(R u7 Z1984 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2869 127),Z5819,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4111 u56 56) u120 120),Z7272,(R u71 Z328 71)⟩,⟨Z1210,Z4983,Z1210,Z1210⟩,⟨Z2202,(R (R Z5445 u91 91) u107 107),Z2202,Z2202⟩,⟨(R u126 Z3202 126),Z6377,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z611,(R Z4288 u90 90),Z7599,Z611⟩,⟨(R Z1577 u63 63),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2430 127),(R Z5560 u114 114),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3427,Z6667,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),Z4482,(R Z7804 u44 44),(R u1 Z823 1)⟩,⟨Z1782,(R (R Z5244 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2651,(R (R Z5711 u102 102) u114 114),Z2651,Z2651⟩,⟨Z3619,(R Z6823 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7027 u44 44),Z88⟩,⟨(R Z1097 u30 30),(R Z4680 u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),(R (R Z5365 u90 90) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R (R Z5847 u56 56) u120 120),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4158 u84 84),Z7338,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5032,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2289 u107 107),(R Z5466 u91 91),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z6435 u44 44),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z652,(R Z4330 u91 91),Z7661,Z652⟩,⟨(R u80 Z1642 80),(R Z5153 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2489 80),Z5609,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3498,(R Z6726 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z875,(R Z4523 u102 102),Z875,Z875⟩,⟨Z1825,(R Z5264 u102 102),Z1825,Z1825⟩,⟨Z2681,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2681,Z2681⟩,⟨Z3672,(R (R Z6845 u28 28) u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4052 u84 84),Z7153,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R (R Z4724 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2083,(R (R (R Z5384 u90 90) u107 107) u114 114),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5986 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,(R Z4212 u102 102),Z7506,Z436⟩,⟨(R u76 Z1439 76),(R Z5063 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,(R Z5486 u91 91),Z2336,Z2336⟩,⟨Z3324,(R Z6519 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z719 7),Z4370,(R Z7714 u44 44),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R (R Z5650 u56 56) u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,(R Z6747 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z940,(R Z4554 u107 107),Z940,Z940⟩,⟨Z1861,Z5288,Z1861,Z1861⟩,⟨Z2744,(R Z5762 u114 114),Z2744,Z2744⟩,⟨Z3722,(R Z6876 u68 68),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,Z6959,(R u65 Z24 65)⟩,⟨Z1032,(R Z4596 u107 107),Z1032,Z1032⟩,⟨Z1928,(R (R Z5323 u90 90) u91 91),Z1928,Z1928⟩,⟨(R u126 Z2807 126),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4088 u107 107),Z7231,(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R (R Z4946 u90 90) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u44 44),(R (R Z5420 u91 91) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3119,(R Z6219 u44 44),Z3119,Z3119⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4266 u90 90),Z7582,(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1535 126),(R (R Z5097 u84 84) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R (R Z5529 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4436 u107 107),(R Z7760 u28 28),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2632,(R (R Z5690 u56 56) u120 120),Z2632,Z2632⟩,⟨Z3595,(R Z6807 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R Z6998 u28 28),(R u1 Z41 1)⟩,⟨Z1074,Z4642,Z1074,Z1074⟩,⟨(R u7 Z1993 7),(R (R Z5352 u90 90) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),(R Z5824 u114 114),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4126 u84 84) u90 90),Z7308,(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4999 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2212 u44 44),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3206 126),(R Z6386 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z625,(R Z4294 u90 90),Z7620,Z625⟩,⟨(R u127 Z1589 127),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),(R (R Z5584 u56 56) u120 120),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3443,(R Z6691 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),(R Z4491 u114 114),(R Z7814 u44 44),(R u65 Z840 65)⟩,⟨Z1791,Z5250,Z1791,Z1791⟩,⟨Z2662,(R Z5715 u102 102),Z2662,Z2662⟩,⟨Z3642,(R (R Z6829 u28 28) u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,Z7089,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z4686 u114 114),Z1103,Z1103⟩,⟨Z2043,(R (R Z5369 u90 90) u102 102),Z2043,Z2043⟩,⟨(R u121 Z2955 121),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4167 u84 84) u114 114),(R Z7357 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5038,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2302,(R Z5471 u91 91),Z2302,Z2302⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6454 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4336 u91 91) u107 107),Z7673,(R Z677 u30 30)⟩,⟨Z1654,(R (R Z5163 u84 84) u107 107),Z1654,Z1654⟩,⟨Z2501,(R (R Z5614 u56 56) u120 120),Z2501,Z2501⟩,⟨Z3505,(R Z6731 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z884,(R Z4528 u102 102),Z884,Z884⟩,⟨Z1834,Z5269,Z1834,Z1834⟩,⟨(R Z2691 u56 56),(R (R Z5741 u102 102) u114 114),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3690,(R (R Z6852 u44 44) u68 68),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4062 u91 91),(R Z7159 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R Z4908 u84 84),Z1128,Z1128⟩,⟨(R u57 Z2093 57),(R Z5390 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),(R Z6010 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z460,(R Z4220 u107 107),Z7517,Z460⟩,⟨Z1464,(R Z5068 u84 84),Z1464,Z1464⟩,⟨(R Z2346 u125 125),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,(R Z6542 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),(R Z4379 u102 102),(R Z7735 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5193 u90 90) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2567,(R Z5658 u102 102),Z2567,Z2567⟩,⟨Z3545,(R (R Z6754 u28 28) u68 68),Z3545,Z3545⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z4559,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1869 u68 68),Z5294,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2755,Z5766,Z2755,Z2755⟩,⟨Z3738,(R Z6891 u28 28),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,Z6910,(R u1 Z7 1)⟩,⟨Z974,(R Z4568 u114 114),Z974,Z974⟩,⟨Z1894,(R (R Z5307 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2767 u125 125),(R Z5775 u114 114),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z269,Z4071,Z7165,Z269⟩,⟨(R u7 Z1139 7),(R (R Z4915 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2105,(R (R Z5397 u90 90) u114 114),Z2105,Z2105⟩,⟨(R u121 Z3046 121),Z6047,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4228,Z7533,(R u76 Z477 76)⟩,⟨Z1481,(R (R Z5075 u84 84) u90 90),Z1481,Z1481⟩,⟨(R u62 Z2356 62),(R (R Z5497 u91 91) u114 114),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,(R (R Z6554 u28 28) u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4391,(R Z7743 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1720,(R Z5200 u90 90),Z1720,Z1720⟩,⟨Z2579,Z5668,Z2579,Z2579⟩,⟨Z3564,(R (R Z6760 u44 44) u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z6973,(R u65 Z29 65)⟩,⟨Z1050,(R (R (R Z4610 u56 56) u107 107) u120 120),Z1050,Z1050⟩,⟨Z1939,(R Z5332 u90 90),Z1939,Z1939⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z5802 u107 107) u114 114),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4098 u114 114),(R Z7250 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z4957 u91 91) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,(R Z5433 u91 91),Z2180,Z2180⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6271,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4272 u90 90) u102 102),(R Z7590 u28 28),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1553,(R (R Z5104 u84 84) u102 102),Z1553,Z1553⟩,⟨Z2402,(R Z5538 u102 102),Z2402,Z2402⟩,⟨Z3412,Z6634,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z4446 u114 114),Z7770,(R u80 (R u76 Z803 76) 80)⟩,⟨Z1766,(R Z5236 u102 102),Z1766,Z1766⟩,⟨Z2640,(R Z5696 u114 114),Z2640,Z2640⟩,⟨Z3611,(R Z6812 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7012 u44 44),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z4662 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R (R Z5357 u90 90) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2942 57),Z5833,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4142 u84 84),Z7326,(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2282,(R (R (R Z5458 u91 91) u102 102) u114 114),Z2282,Z2282⟩,⟨(R u127 Z3245 127),(R Z6410 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z635,(R Z4306 u90 90),Z7637,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5144 u84 84) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z5599 u102 102) u107 107),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3452,Z6710,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R Z7844 u44 44),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R (R Z5255 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2668,(R Z5725 u102 102),Z2668,Z2668⟩,⟨Z3651,(R Z6836 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,Z7112,(R Z163 u12 12)⟩,⟨Z1114,Z4704,Z1114,Z1114⟩,⟨(R Z2055 u56 56),(R Z5375 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2963 121),(R (R Z5869 u56 56) u120 120),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7384 u44 44),(R u65 Z418 65)⟩,⟨Z1361,(R (R Z5051 u56 56) u120 120),Z1361,Z1361⟩,⟨Z2318,(R (R Z5477 u91 91) u107 107),Z2318,Z2318⟩,⟨(R u126 Z3303 126),Z6487,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z687,(R (R Z4348 u91 91) u114 114),(R Z7692 u28 28),Z687⟩,⟨(R u1 Z1672 1),(R (R Z5172 u84 84) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z5633,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3517,(R (R Z6738 u28 28) u68 68),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4538 u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1847,(R (R Z5274 u56 56) u120 120),Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z5750 u56 56) u102 102) u120 120),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3708,(R Z6864 u68 68),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,Z6920,(R u1 Z17 1)⟩,⟨Z982,(R (R Z4578 u56 56) u120 120),Z982,Z982⟩,⟨Z1914,(R (R Z5315 u90 90) u91 91),Z1914,Z1914⟩,⟨Z2772,(R (R Z5783 u56 56) u120 120),Z2772,Z2772⟩⟩,⟨⟨Z294,(R Z4078 u102 102),Z7203,Z294⟩,⟨(R u7 Z1146 7),(R Z4921 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R (R Z5404 u90 90) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6062 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4244 u56 56) u120 120),(R Z7548 u44 44),(R Z491 u90 90)⟩,⟨Z1490,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1490,Z1490⟩,⟨(R u62 Z2364 62),(R Z5504 u91 91),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,(R Z6566 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4411 u56 56) u120 120),(R Z7749 u28 28),(R u71 Z751 71)⟩,⟨Z1729,(R Z5206 u90 90),Z1729,Z1729⟩,⟨Z2585,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2585,Z2585⟩,⟨Z3570,(R Z6773 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z6986,(R u65 Z33 65)⟩,⟨Z1056,(R Z4626 u114 114),Z1056,Z1056⟩,⟨Z1950,(R Z5340 u90 90),Z1950,Z1950⟩,⟨(R u127 Z2865 127),(R Z5812 u107 107),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4107,(R Z7255 u28 28),(R u71 Z325 71)⟩,⟨Z1193,(R Z4962 u91 91),Z1193,Z1193⟩,⟨Z2187,(R (R (R Z5440 u56 56) u91 91) u120 120),Z2187,Z2187⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6363 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4279 u90 90) u107 107),(R Z7594 u28 28),Z599⟩,⟨Z1564,(R Z5117 u84 84),Z1564,Z1564⟩,⟨Z2423,(R (R Z5548 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3422,Z6647,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),Z4476,Z7798,(R u1 Z814 1)⟩,⟨Z1776,Z5240,Z1776,Z1776⟩,⟨Z2646,(R (R Z5705 u56 56) u120 120),Z2646,Z2646⟩,⟨Z3616,(R Z6817 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z7023 u44 44),(R u65 Z70 65)⟩,⟨Z1089,(R Z4674 u114 114),Z1089,Z1089⟩,⟨(R u71 Z2018 71),(R Z5361 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4151 u84 84),Z7335,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1251 57),(R (R Z5018 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2286 76),(R (R Z5462 u91 91) u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3255 127),Z6422,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z647,(R Z4318 u91 91),(R Z7649 u28 28),Z647⟩,⟨Z1637,(R Z5149 u84 84),Z1637,Z1637⟩,⟨Z2485,(R Z5603 u102 102),Z2485,Z2485⟩,⟨Z3465,(R Z6720 u68 68),Z3465,Z3465⟩⟩,⟨⟨Z859,(R (R Z4518 u102 102) u107 107),Z859,Z859⟩,⟨Z1821,(R Z5260 u102 102),Z1821,Z1821⟩,⟨Z2675,(R Z5730 u102 102),Z2675,Z2675⟩,⟨Z3663,(R (R Z6842 u28 28) u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3963 u56 56) u120 120),Z7139,Z194⟩,⟨Z1119,Z4714,Z1119,Z1119⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5380 u90 90),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5963 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4195 u91 91),Z7495,(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R (R Z5058 u84 84) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2325,(R (R Z5482 u91 91) u114 114),Z2325,Z2325⟩,⟨Z3319,Z6506,Z3319,Z3319⟩⟩,⟨⟨Z703,(R (R (R Z4360 u56 56) u91 91) u120 120),Z7699,Z703⟩,⟨(R u65 Z1689 65),(R (R Z5179 u84 84) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R (R Z5644 u56 56) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R Z6743 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z932,(R (R (R Z4543 u56 56) u102 102) u120 120),Z932,Z932⟩,⟨Z1855,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1855,Z1855⟩,⟨Z2735,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2735,Z2735⟩,⟨Z3715,(R (R Z6870 u44 44) u68 68),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R Z6928 u44 44),(R u65 Z21 65)⟩,⟨(R Z992 u28 28),(R Z4591 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1922 u102 102),(R (R Z5319 u90 90) u91 91),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2789 62),(R (R Z5790 u107 107) u114 114),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4084,Z7220,(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R (R Z4941 u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,(R (R (R Z5412 u56 56) u90 90) u120 120),Z2145,Z2145⟩,⟨Z3115,(R Z6130 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z514 u12 12),(R Z4258 u90 90),Z7572,(R Z514 u12 12)⟩,⟨(R Z1498 u125 125),(R (R Z5092 u84 84) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2377 126),Z5513,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,(R Z6587 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4430,(R Z7753 u28 28),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1753,(R Z5215 u91 91),Z1753,Z1753⟩,⟨Z2620,(R Z5687 u114 114),Z2620,Z2620⟩,⟨Z3589,(R Z6801 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R Z6995 u28 28),(R u1 Z38 1)⟩,⟨Z1070,Z4636,Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R (R Z5346 u90 90) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2874 u120 120),(R (R Z5820 u56 56) u120 120),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4112 u56 56) u120 120),Z7273,(R u71 Z329 71)⟩,⟨Z1222,Z4984,Z1222,Z1222⟩,⟨Z2204,(R Z5447 u91 91),Z2204,Z2204⟩,⟨(R u126 Z3203 126),Z6378,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,(R (R Z4290 u90 90) u114 114),(R Z7608 u44 44),Z615⟩,⟨(R Z1579 u63 63),(R (R Z5127 u84 84) u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2435 127),(R (R Z5569 u56 56) u120 120),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3428,Z6682,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z825 1),Z4483,(R Z7808 u44 44),(R u1 Z825 1)⟩,⟨Z1787,(R Z5247 u102 102),Z1787,Z1787⟩,⟨Z2656,(R Z5712 u102 102),Z2656,Z2656⟩,⟨Z3620,(R (R Z6825 u44 44) u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7045,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1100 u30 30),(R (R (R Z4682 u56 56) u114 114) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),(R (R Z5366 u90 90) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z5848,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4162 u84 84),Z7342,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1296,(R (R Z5033 u56 56) u120 120),Z1296,Z1296⟩,⟨Z2295,(R (R Z5467 u91 91) u114 114),Z2295,Z2295⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6442,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z657,(R Z4331 u91 91),(R Z7663 u44 44),Z657⟩,⟨(R u80 Z1646 80),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2495 80),Z5610,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3500,(R (R Z6727 u44 44) u68 68),Z3500,Z3500⟩⟩,⟨⟨Z877,(R Z4524 u102 102),Z877,Z877⟩,⟨Z1828,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1828,Z1828⟩,⟨Z2682,(R Z5736 u102 102),Z2682,Z2682⟩,⟨Z3675,(R (R Z6846 u28 28) u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R Z7154 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z4904 u84 84),Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R (R Z5386 u90 90) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R (R Z5990 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z440,Z4213,(R Z7508 u44 44),Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5064 u84 84) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u125 125),(R (R Z5488 u91 91) u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3325,Z6526,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4371,(R Z7719 u44 44),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R Z5655 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R Z6751 u68 68),Z3531,Z3531⟩⟩,⟨⟨Z943,(R Z4555 u107 107),Z943,Z943⟩,⟨(R Z1866 u68 68),(R (R Z5289 u56 56) u120 120),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2748,Z5763,Z2748,Z2748⟩,⟨Z3733,(R (R Z6878 u44 44) u68 68),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R Z6961 u28 28),(R u65 Z25 65)⟩,⟨Z1044,(R (R Z4598 u107 107) u114 114),Z1044,Z1044⟩,⟨Z1930,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1930,Z1930⟩,⟨(R (R (R Z2821 u102 102) u114 114) u120 120),(R Z5794 u107 107),(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z2821 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4091,Z7232,(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z4947 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,(R Z5421 u91 91),Z2161,Z2161⟩,⟨Z3120,Z6226,Z3120,Z3120⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4267 u90 90),Z7583,(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1536 126),(R (R Z5098 u84 84) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),(R (R Z5533 u102 102) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z6610,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z799 80),Z4438,(R Z7761 u28 28),(R u80 Z799 80)⟩,⟨(R Z1762 u114 114),(R Z5220 u91 91),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2634,Z5691,Z2634,Z2634⟩,⟨Z3596,(R (R Z6808 u28 28) u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R Z6999 u28 28),(R u1 Z42 1)⟩,⟨Z1075,(R Z4651 u114 114),Z1075,Z1075⟩,⟨(R u7 Z1995 7),(R Z5353 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4127 u84 84) u90 90),Z7309,(R u71 Z333 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5000,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2213 u44 44),(R (R Z5454 u91 91) u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3207 126),Z6394,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z628,(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7623 u44 44),Z628⟩,⟨(R u127 Z1594 127),(R (R Z5138 u84 84) u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2449 u107 107),(R Z5587 u102 102),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,(R Z6694 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),Z4494,(R Z7823 u44 44),(R u65 Z843 65)⟩,⟨Z1797,Z5251,Z1797,Z1797⟩,⟨Z2663,(R (R Z5718 u102 102) u107 107),Z2663,Z2663⟩,⟨Z3644,(R Z6832 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,Z7090,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z4698 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2045,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z2045,Z2045⟩,⟨(R u121 Z2956 121),(R Z5858 u114 114),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4168 u84 84) u114 114),(R Z7359 u28 28),(R u1 Z395 1)⟩,⟨(R Z1312 u28 28),(R (R Z5039 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2306,(R (R Z5473 u91 91) u107 107),Z2306,Z2306⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6469,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4338 u91 91),(R Z7674 u44 44),(R (R Z678 u16 16) u30 30)⟩,⟨Z1659,(R Z5165 u84 84),Z1659,Z1659⟩,⟨Z2507,(R Z5618 u107 107),Z2507,Z2507⟩,⟨Z3506,(R Z6732 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z887,(R (R Z4530 u102 102) u114 114),Z887,Z887⟩,⟨Z1837,Z5270,Z1837,Z1837⟩,⟨Z2700,(R Z5743 u102 102),Z2700,Z2700⟩,⟨Z3691,(R Z6856 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4063 u91 91),Z7160,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z4910 u84 84) u102 102),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R (R Z5391 u90 90) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R (R Z6014 u44 44) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4223,(R Z7518 u44 44),(R Z461 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5069 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),(R Z5492 u91 91),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,(R Z6545 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z728 u16 16),Z4382,(R (R Z7737 u28 28) u44 44),(R Z728 u16 16)⟩,⟨(R u65 Z1704 65),(R Z5195 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,(R Z5659 u102 102),Z2570,Z2570⟩,⟨Z3546,(R Z6756 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z4560,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1870 u68 68),(R (R Z5295 u56 56) u120 120),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2757,Z5770,Z2757,Z2757⟩,⟨Z3739,(R Z6897 u44 44),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29097 ok29097)
