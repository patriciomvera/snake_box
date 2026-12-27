import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s19333 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 6443155508) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 7969786148149640167432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15504007331) (lf 8191327243009885143088) (lf 15504007331) (lf 15504007331)) (lf 9060286492)) (node (node (lf 1302673) (lf 1144016568389795898) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 6051225691885624573972) (lf 135802102669463) (lf 135802102669463)) (lf 811059) (lf 786443)) (node (node (lf 18143619768329) (lf 136347495645256) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288670369) (lf 114361558548502) (lf 106115288670369) (lf 106115288670369)) (lf 3244301) (lf 128653061701656)) (node (node (lf 35736342732825) (lf 1144050653250650202) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728707) (lf 1044953871543894048) (lf 1728707) (lf 1728707)) (lf 3457353) (lf 126455380754484))) (node (node (node (lf 1409359877) (lf 864791188845625398) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 999913475613114376) (lf 7449468971) (lf 7449468971)) (node (lf 13208400242012121219110) (lf 122059750834270) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 102263641554996)) (node (node (lf 2214731785) (lf 1144016568389992506) (lf 2214731785) (lf 2214731785)) (node (lf 136351858475160) (lf 6125057704176870785044) (lf 136351858475160) (lf 136351858475160)) (lf 8523800663) (lf 15301558283)) (node (node (lf 119307280507017) (lf 16643981402) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 8191327228716233981974) (lf 1613893) (lf 1613893)) (lf 3408153) (lf 5771788316)) (node (node (lf 2886000675) (lf 5534689829625983565832) (lf 2886000675) (lf 2886000675)) (node (lf 47834326425623) (lf 999913477492162596) (lf 47834326425623) (lf 47834326425623)) (lf 3539297) (lf 1409096))) (node (node (node (lf 319495) (lf 15704965174) (lf 319495) (lf 319495)) (node (lf 106114751766673) (lf 7231817308207136849932) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076843046387410583718) (lf 1071984267414585406) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 100061598367755)) (node (node (lf 10403094675) (lf 105559559422016) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 999900282278887444) (lf 1564735) (lf 1564735)) (lf 25233924184) (lf 10200776728)) (node (node (lf 1269787) (lf 15301558358) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 8191327230915257237530) (lf 48933166964805) (lf 48933166964805)) (lf 3227943) (lf 589852)) (node (node (lf 125905692565637) (lf 828744803935240200) (lf 125905692565637) (lf 125905692565637)) (node (lf 16711884953) (lf 7305793449980110340134) (lf 16711884953) (lf 16711884953)) (lf 3219847) (lf 139649520484442))) (node (node (node (lf 221195) (lf 1035927976699232310) (lf 221195) (lf 221195)) (node (lf 169328347856932) (lf 936856484028383244) (lf 169328347856932) (lf 169328347856932)) (node (lf 8523735087) (lf 999917878491463768) (lf 8523735087) (lf 8523735087)) (lf 12885426187)) (node (node (lf 1237015) (lf 9371981922920320254016) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 936836693489877014) (lf 140200551833759) (lf 140200551833759)) (lf 140204310388927) (lf 864774697110732824)) (node (node (lf 2080595991) (lf 139653681234006) (lf 2080595991) (lf 2080595991)) (node (lf 16040730831) (lf 891813892027105312) (lf 16040730831) (lf 16040730831)) (lf 3522875) (lf 139646433148956)) (node (node (lf 8486322024707295297670) (lf 1044923083607244808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139652943691934) (lf 1044953872214982698) (lf 139652943691934) (lf 139652943691934)) (lf 10200743947) (lf 1035933474257109044)))) (node (node (node (node (lf 1597573) (lf 15301558324) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 114361558433800) (lf 95119232770189) (lf 95119232770189)) (node (lf 128108474425509) (lf 127556101013566) (lf 128108474425509) (lf 128108474425509)) (lf 9328869404)) (node (node (lf 1433739) (lf 15302344762) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 7305604288900155785236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2023635) (lf 16643981323)) (node (node (lf 48930482233365) (lf 139646433230920) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194036617376) (lf 7305766419586253045782) (lf 869299194036617376) (lf 869299194036617376)) (lf 3211535) (lf 1143997876692271128)) (node (node (lf 53330676293649) (lf 128658296324192) (lf 53330676293649) (lf 53330676293649)) (node (lf 14564352149) (lf 7969741127546529169444) (lf 14564352149) (lf 14564352149)) (lf 3490135) (lf 100067101589558))) (node (node (node (lf 10000343173) (lf 8486367065097252634678) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 1044953869933281288) (lf 11879702695) (lf 11879702695)) (node (lf 135805726957799) (lf 1071975470918910040) (lf 135805726957799) (lf 135805726957799)) (lf 425995)) (node (node (lf 10805715085) (lf 9372062984415078187066) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629418) (lf 6494001592850987663380) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 7986667575) (lf 139646433181703)) (node (node (lf 119307280490633) (lf 16643981408) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630279) (lf 1071984264730230806) (lf 1630279) (lf 1630279)) (lf 3162395) (lf 100061329932316)) (node (node (lf 11476967587) (lf 6124985639985762959368) (lf 11476967587) (lf 11476967587)) (node (lf 1777753) (lf 828759099599880230) (lf 1777753) (lf 1777753)) (lf 3482023) (lf 1409120))) (node (node (node (lf 1368199) (lf 100062001283126) (lf 1368199) (lf 1368199)) (node (lf 105564995960976) (lf 6051252709085342334988) (lf 105564995960976) (lf 105564995960976)) (node (lf 136355080093924) (lf 127557309071428) (lf 136355080093924) (lf 136355080093924)) (lf 128655075369014)) (node (node (lf 12013723795) (lf 125357211205696) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705591) (lf 936857584076898324) (lf 69823216705591) (lf 69823216705591)) (lf 136904835801273) (lf 1035911484024258584)) (node (node (lf 102265185853578) (lf 139646433181782) (lf 102265185853578) (lf 102265185853578)) (node (lf 1477229061188665412) (lf 7305649331493499338784) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 3309867) (lf 704540)) (node (node (lf 1026915284114751620) (lf 7969669054559328321544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1558297154224275482) (lf 7969885243834116915238) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408255) (lf 139653278957694))) (node (node (node (lf 1269899) (lf 1144039661892517942) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 999913475881549836) (lf 1499191) (lf 1499191)) (node (lf 140203773485231) (lf 1071978771064406110) (lf 140203773485231) (lf 140203773485231)) (lf 1116998268757737483)) (node (node (lf 84023517546408279848181766) (lf 1867848) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9371810785588751483038) (lf 6125057705276382412822) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 140204243140798) (lf 10201137176)) (node (node (lf 6375596055) (lf 15704260698) (lf 6375596055) (lf 6375596055)) (node (lf 14966972615) (lf 7305766425083811184672) (lf 14966972615) (lf 14966972615)) (lf 3350935) (lf 15704211484)) (node (node (lf 3288637449) (lf 7969732104954111623176) (lf 3288637449) (lf 3288637449)) (node (lf 193520556818520) (lf 972878686393663536) (lf 193520556818520) (lf 193520556818520)) (lf 83571944194072) (lf 126450682888244)))) (node (node (node (node (lf 1204363) (lf 15301607476) (lf 1204363) (lf 1204363)) (node (lf 96768634470540) (lf 936853185225015304) (lf 96768634470540) (lf 96768634470540)) (node (lf 127558718603428) (lf 972885284000301124) (lf 127558718603428) (lf 127558718603428)) (lf 136348502523932)) (node (node (lf 1695879) (lf 139650460008506) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 6125039689778361270292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728691) (lf 6443155467)) (node (node (lf 10330573011789929414664) (lf 1867862) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624713411) (lf 936856484699471894) (lf 13624713411) (lf 13624713411)) (lf 3178773) (lf 1143997876692320280)) (node (node (lf 106113677861009) (lf 139653681234016) (lf 106113677861009) (lf 106113677861009)) (node (lf 1777861) (lf 936845490522554404) (lf 1777861) (lf 1777861)) (lf 3440987) (lf 1116992774689718326))) (node (node (node (lf 11074117765) (lf 100062001168438) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 6124985642184786214924) (lf 12819226795) (lf 12819226795)) (node (lf 128108608413863) (lf 936857586895470654) (lf 128108608413863) (lf 128108608413863)) (lf 6040223755)) (node (node (lf 14026940553) (lf 1035933474257174592) (lf 14026940553) (lf 14026940553)) (node (lf 105015911276715) (lf 8191102047635353419796) (lf 105015911276715) (lf 105015911276715)) (lf 17114783975) (lf 126452897726560)) (node (node (lf 119309428072601) (lf 17047519358) (lf 119309428072601) (lf 119309428072601)) (node (lf 98531217785703672605851654) (lf 7231844337501482516506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3440925) (lf 102260621656092)) (node (node (lf 12013854883) (lf 936830095480487944) (lf 12013854883) (lf 12013854883)) (node (lf 66526426882121) (lf 8191147093527231856678) (lf 66526426882121) (lf 66526426882121)) (lf 3375481) (lf 16644407416))) (node (node (node (lf 4899151881) (lf 1116992771199778870) (lf 4899151881) (lf 4899151881)) (node (lf 3959857203) (lf 7305631306099873546252) (lf 3959857203) (lf 3959857203)) (node (lf 131407411962027) (lf 999913479773864006) (lf 131407411962027) (lf 131407411962027)) (lf 102263641669690)) (node (node (lf 1220629) (lf 1144019866924826688) (lf 1220629) (lf 1220629)) (node (lf 140200686117051) (lf 127557308678164) (lf 140200686117051) (lf 140200686117051)) (lf 1121531562716496056) (lf 94568201322520)) (node (node (lf 15944730714125) (lf 136347495694422) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263322349706) (lf 8191102054232423186464) (lf 113263322349706) (lf 113263322349706)) (lf 3506485) (lf 15435874332)) (node (node (lf 6912663591) (lf 6051252706886319079432) (lf 6912663591) (lf 6912663591)) (node (lf 53332690034775) (lf 127557308825638) (lf 53332690034775) (lf 53332690034775)) (lf 83571943637016) (lf 100061598367796))) (node (node (node (lf 9887580933094851559428) (lf 864793388808405050) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512784544503578646) (lf 5903633724897170210836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144045712696983726) (lf 1071984269562069086) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 9060433992)) (node (node (lf 711652314142883974) (lf 17046683720) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356162593) (lf 7969741119849947774998) (lf 35738356162593) (lf 35738356162593)) (lf 3482023) (lf 10201284632)) (node (node (lf 14966595743) (lf 15705342042) (lf 14966595743) (lf 14966595743)) (node (lf 14027440272) (lf 7969885240535582031904) (lf 14027440272) (lf 14027440272)) (lf 3473729) (lf 136347495694364)) (node (node (lf 1400875) (lf 7305658325498614562824) (lf 1400875) (lf 1400875)) (node (lf 193520556769312) (lf 7969849220534656024624) (lf 193520556769312) (lf 193520556769312)) (lf 1143997877296545816) (lf 737332)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 936857583271591944) (lf 4228259887) (lf 4228259887)) (node (lf 1892455) (lf 999907981276201030) (lf 1892455) (lf 1892455)) (lf 105564659515403)) (node (node (lf 7600842271574581133446) (lf 1116994970223034426) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136901614297241) (lf 936836693355659284) (lf 136901614297241) (lf 136901614297241)) (lf 8121147495) (lf 139647037456470)) (node (node (lf 101715094462613) (lf 786522) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161600707) (lf 972891878788366358) (lf 14161600707) (lf 14161600707)) (lf 3227927) (lf 11543461916)) (node (node (lf 105563922088080) (lf 5460866824533992112136) (lf 105563922088080) (lf 105563922088080)) (node (lf 118761350267028) (lf 127555698196516) (lf 118761350267028) (lf 118761350267028)) (lf 3408225) (lf 105564659695680))) (node (node (node (lf 13221798021) (lf 12214550582) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 7969660049559096819724) (lf 16040583343) (lf 16040583343)) (node (lf 131407143297191) (lf 972891881472720958) (lf 131407143297191) (lf 131407143297191)) (lf 100064618414134)) (node (node (lf 7674638256168252833928) (lf 12885639232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104466155454634) (lf 7969786154746709934100) (lf 104466155454634) (lf 104466155454634)) (lf 2039929) (lf 139646433230859)) (node (node (lf 7969822190145161576596) (lf 16644915320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1035941177349128326) (lf 114361558581274) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3211553) (lf 105559156588572)) (node (node (lf 8338730055520019054755) (lf 5903633718300100444168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53332287234073) (lf 999900283486847014) (lf 53332287234073) (lf 53332287234073)) (lf 3473785) (lf 11543511130))) (node (node (node (lf 83572078723204) (lf 128655075000374) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282388627) (lf 7010555458514021908492) (lf 12282388627) (lf 12282388627)) (node (lf 129207784521898) (lf 1044953874094030918) (lf 129207784521898) (lf 129207784521898)) (lf 128655343837242)) (node (node (lf 10182728842672787832836) (lf 1144019866924875840) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911309487) (lf 8781650059574266019860) (lf 105015911309487) (lf 105015911309487)) (lf 1720444884563640414) (lf 83568655499288)) (node (node (lf 1279039888305586188) (lf 139653278580822) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7449862223) (lf 7305703374689027883040) (lf 7449862223) (lf 7449862223)) (lf 3522871) (lf 6443155484)) (node (node (lf 819750800901554310) (lf 7305631303900850290696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69825364451415) (lf 1071984265803972646) (lf 69825364451415) (lf 69825364451415)) (lf 819738704125280280) (lf 102260621656116))) (node (node (node (lf 647215) (lf 12482838586) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 936831195797438484) (lf 105015777091751) (lf 105015777091751)) (lf 9372022478413690945710) (lf 15704580168)) (node (node (lf 1253401) (lf 136347495612488) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 936845489583030294) (lf 175926222913568) (lf 175926222913568)) (lf 3178761) (lf 83568924213272)) (node (node (lf 12819095703) (lf 1117019159478976602) (lf 12819095703) (lf 12819095703)) (node (lf 1712272) (lf 999913477223727136) (lf 1712272) (lf 1712272)) (lf 3162439) (lf 1144050653250650140)) (node (node (lf 102815948431523) (lf 1044926382142177288) (lf 102815948431523) (lf 102815948431523)) (node (lf 15369789635) (lf 8191246178216592326704) (lf 15369789635) (lf 15369789635)) (lf 100059182235659) (lf 1916980))))) (node (node (node (node (node (lf 1138821) (lf 126450683002932) (lf 1138821) (lf 1138821)) (node (lf 8633913991695816810634) (lf 1044931879700398088) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772442819) (lf 114361961480254) (lf 15772442819) (lf 15772442819)) (lf 229387)) (node (node (lf 1433745) (lf 12482953274) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 6125012668180596998164) (lf 105015642841255) (lf 105015642841255)) (lf 679987) (lf 1867915)) (node (node (lf 48930482233367) (lf 139646433181768) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115624272048) (lf 972878684648833046) (lf 106115624272048) (lf 106115624272048)) (lf 3260685) (lf 1116976278525362200)) (node (node (lf 53328528777241) (lf 126459138850912) (lf 53328528777241) (lf 53328528777241)) (node (lf 1728659) (lf 1044957170078826528) (lf 1728659) (lf 1728659)) (lf 3490121) (lf 100067101442102))) (node (node (node (lf 1409392645) (lf 864791189785149494) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 127557308579848) (lf 4228243495) (lf 4228243495)) (node (lf 131407277777123) (lf 15570960568) (lf 131407277777123) (lf 131407277777123)) (lf 105562176487476)) (node (node (lf 3288604689) (lf 1144039662160953402) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261784) (lf 6493992585651732906004) (lf 136352328261784) (lf 136352328261784)) (lf 8523800631) (lf 136348502523994)) (node (node (lf 88520954912905) (lf 1867872) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369543875) (lf 1044953870872805398) (lf 15369543875) (lf 15369543875)) (lf 3424537) (lf 6040223772)) (node (node (lf 3422871587) (lf 5682263782215928414216) (lf 3422871587) (lf 3422871587)) (node (lf 52232641372183) (lf 127557308809252) (lf 52232641372183) (lf 52232641372183)) (lf 3457383) (lf 126455380754504))) (node (node (node (lf 581639) (lf 136351656640566) (lf 581639) (lf 581639)) (node (lf 864788446912544912) (lf 7305604284502109274124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076870068535266164902) (lf 936857587298123844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 100064618610742)) (node (node (lf 12013707411) (lf 1116998268757917760) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 127555698065428) (lf 35738356244535) (lf 35738356244535)) (lf 136905775456473) (lf 83568655302680)) (node (node (lf 50031738724379) (lf 126450683035734) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 1044953871141240858) (lf 40136939708425) (lf 40136939708425)) (lf 3260711) (lf 126450682888220)) (node (node (lf 94569074278532) (lf 7010438362724686807048) (lf 94569074278532) (lf 94569074278532)) (node (lf 16644776088) (lf 936856485773213734) (lf 16644776088) (lf 16644776088)) (lf 3416479) (lf 15302230112))) (node (node (node (lf 352267) (lf 128655075049526) (lf 352267) (lf 352267)) (node (lf 169328347856916) (lf 936857583540027404) (lf 169328347856916) (lf 169328347856916)) (node (lf 140203773485287) (lf 127557846040664) (lf 140203773485287) (lf 140203773485287)) (lf 105562176667712)) (node (node (lf 47832447000599) (lf 704584) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084410014100092207262) (lf 7969714098252183502870) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 140203773386943) (lf 1026926278357811224)) (node (node (lf 4228112411) (lf 1144050653250650198) (lf 4228112411) (lf 4228112411)) (node (lf 13893198023) (lf 114361558630432) (lf 13893198023) (lf 13893198023)) (lf 3244351) (lf 6443188252)) (node (node (lf 3288653861) (lf 828752500516749320) (lf 3288653861) (lf 3288653861)) (node (lf 139652943691934) (lf 855785096081817648) (lf 139652943691934) (lf 139652943691934)) (lf 83571944112152) (lf 589876)))) (node (node (node (node (lf 1204359) (lf 126450683035700) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 972878683709308936) (lf 97318390243469) (lf 97318390243469)) (node (lf 125909316706469) (lf 1071961177267748926) (lf 125909316706469) (lf 125909316706469)) (lf 9060483100)) (node (node (lf 1695883) (lf 126456320278586) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 936833394820726804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2023603) (lf 16644137080)) (node (node (lf 48929945329673) (lf 128658296324168) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115221553312) (lf 936853186164539414) (lf 106115221553312) (lf 106115221553312)) (lf 3244303) (lf 125354526900248)) (node (node (lf 87045020344130017658339344) (lf 1117019159478976608) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1728709) (lf 1044926384021225508) (lf 1728709) (lf 1728709)) (lf 3178841) (lf 100067101638710))) (node (node (node (lf 11074084997) (lf 1053947878135300150) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 8781650052977196253192) (lf 12819243183) (lf 12819243183)) (node (lf 131407277777095) (lf 127558248497246) (lf 131407277777095) (lf 131407277777095)) (lf 9060401204)) (node (node (lf 11879456909) (lf 12885491776) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629402) (lf 7305658332095684329492) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 17114800375) (lf 139646433181707)) (node (node (lf 119309428007061) (lf 15436906598) (lf 119309428007061) (lf 119309428007061)) (node (lf 47834058006599) (lf 6051252716781923729434) (lf 47834058006599) (lf 47834058006599)) (lf 3244315) (lf 100061598367772)) (node (node (lf 12013838499) (lf 6493920521460625080328) (lf 12013838499) (lf 12013838499)) (node (lf 53332287348809) (lf 7305703377987562766374) (lf 53332287348809) (lf 53332287348809)) (lf 3506545) (lf 1867948))) (node (node (node (lf 1630343) (lf 125356540084278) (lf 1630343) (lf 1630343)) (node (lf 105564995944592) (lf 6125039685380314759180) (lf 105564995944592) (lf 105564995944592)) (node (lf 15638249700) (lf 1071971073677705284) (lf 15638249700) (lf 15638249700)) (lf 1116992772206690358)) (node (node (lf 14161207443) (lf 1035933474257322048) (lf 14161207443) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 8191246162823429537812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136905708339416) (lf 1116976278524887064)) (node (node (lf 837756402512576650) (lf 15301607510) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1477229061188648968) (lf 1044925284241145888) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 3375413) (lf 737308)) (node (node (lf 125355869642884) (lf 8191029983444245594120) (lf 125355869642884) (lf 125355869642884)) (node (lf 1558297154224209946) (lf 8191246172719034187814) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3441023) (lf 864791188308672564))) (node (node (node (lf 1400971) (lf 9371981917422762115126) (lf 1400971) (lf 1400971)) (node (lf 30239992635415) (lf 127557308612620) (lf 30239992635415) (lf 30239992635415)) (node (lf 140203773452495) (lf 130857454665838) (lf 140203773452495) (lf 140203773452495)) (lf 1144019867529101376)) (node (node (lf 87421443301523) (lf 15435874376) (lf 87421443301523) (lf 87421443301523)) (node (lf 9371810785588483047582) (lf 6493992586751244533782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203706269886) (lf 83568655663128)) (node (node (lf 10805829787) (lf 136347495694426) (lf 10805829787) (lf 10805829787)) (node (lf 16040714439) (lf 936853186835628064) (lf 16040714439) (lf 16040714439)) (lf 3375425) (lf 136347495645212)) (node (node (lf 162730942447652) (lf 1044925282630533128) (lf 162730942447652) (lf 162730942447652)) (node (lf 1585320401457315872) (lf 1071957878195994672) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 83569326358539) (lf 136347495497780)))) (node (node (node (node (lf 1335435) (lf 139646433230900) (lf 1335435) (lf 1335435)) (node (lf 95119165653132) (lf 7969849198544423469064) (lf 95119165653132) (lf 95119165653132)) (node (lf 1044961022799544484) (lf 127556503666756) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 136347495137291)) (node (node (lf 1433759) (lf 102260621885498) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 828750302298767380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135255098540210) (lf 126452897726550)) (node (node (lf 10330573015638421454856) (lf 15435874390) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14161584323) (lf 936857584211116054) (lf 14161584323) (lf 14161584323)) (lf 3227925) (lf 9371981900930087698456)) (node (node (lf 864779649745617040) (lf 1144050653250650208) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1777813) (lf 7969786163542802956324) (lf 1777813) (lf 1777813)) (lf 3539291) (lf 12483657786))) (node (node (node (lf 13221601413) (lf 1035927976699035702) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 828743704692031500) (lf 16040452267) (lf 16040452267)) (node (lf 131407143526567) (lf 7969885257028256448574) (lf 131407143526567) (lf 131407143526567)) (lf 136348502523956)) (node (node (lf 11879587985) (lf 1116998268757803072) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276699) (lf 1044926382947483668) (lf 105015911276699) (lf 105015911276699)) (lf 17114783927) (lf 15704580192)) (node (node (lf 119309428007049) (lf 15705358438) (lf 119309428007049) (lf 119309428007049)) (node (lf 98531217821735768226848774) (lf 7305631313796454940698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3490077) (lf 125356808290332)) (node (node (lf 15235080355) (lf 7969660047360073564168) (lf 15235080355) (lf 15235080355)) (node (lf 48934106505241) (lf 1044931881713664038) (lf 48934106505241) (lf 48934106505241)) (lf 3408249) (lf 17047060606))) (node (node (node (lf 79791760533807327459983364) (lf 1144014369366655030) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959873587) (lf 936836692818788364) (lf 3959873587) (lf 3959873587)) (node (lf 130857656139978) (lf 127557309087814) (lf 130857656139978) (lf 130857656139978)) (lf 12482723851)) (node (node (lf 29139004465171) (lf 125357211254848) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200686117047) (lf 1071971070456479764) (lf 140200686117047) (lf 140200686117047)) (lf 136904768684216) (lf 125355869536280)) (node (node (lf 18143888187405) (lf 139646433230934) (lf 18143888187405) (lf 18143888187405)) (node (lf 128656485138570) (lf 1044926383752790048) (lf 128656485138570) (lf 128656485138570)) (lf 3522869) (lf 1916956)) (node (node (lf 88859811120685952352403462) (lf 6125039683181291503624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69825498701915) (lf 8191327237512327004198) (lf 69825498701915) (lf 69825498701915)) (lf 83564762955787) (lf 125356539822132))) (node (node (node (lf 1206973497100812292) (lf 864793389479493690) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015777091763) (lf 6124994653782087483412) (lf 105015777091763) (lf 105015777091763)) (lf 1076488969238724782) (lf 9060483144)) (node (node (lf 819738705199775878) (lf 6040502344) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 175926223028272) (lf 8191102048734865047574) (lf 175926223028272) (lf 175926223028272)) (lf 3514795) (lf 10201333784)) (node (node (lf 10671579287) (lf 136354743648346) (lf 10671579287) (lf 10671579287)) (node (lf 14027440272) (lf 8191246169420499304480) (lf 14027440272) (lf 14027440272)) (lf 3506497) (lf 139646433230876)) (node (node (lf 10994520702000933650442) (lf 936839991085285384) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1859683) (lf 936856486444302384) (lf 1859683) (lf 1859683)) (lf 11542953995) (lf 786484)))) (node (node (node (node (lf 1597603) (lf 837769592020877366) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 7969885227341442498568) (lf 7449485359) (lf 7449485359)) (node (lf 61029808365639) (lf 127556637884486) (lf 61029808365639) (lf 61029808365639)) (lf 11543461899)) (node (node (lf 1187857) (lf 1144016568389910586) (lf 1187857) (lf 1187857)) (node (lf 136902151184537) (lf 7969714097152671875092) (lf 136902151184537) (lf 136902151184537)) (lf 8121147479) (lf 139646433148939)) (node (node (lf 88520954929289) (lf 1867866) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235342531) (lf 999913476552638486) (lf 15235342531) (lf 15235342531)) (lf 3277079) (lf 15302230044)) (node (node (lf 864779649745617040) (lf 5682227753418909384712) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 52232775721031) (lf 936857585150640164) (lf 52232775721031) (lf 52232775721031)) (lf 3440993) (lf 105564659728448))) (node (node (node (lf 1105927) (lf 12214599734) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 6051225687487578062860) (lf 1450033) (lf 1450033)) (node (lf 9076870068535266394310) (lf 999913479236993086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 100064618528822)) (node (node (lf 1543675923) (lf 15302393920) (lf 1543675923) (lf 1543675923)) (node (lf 104466155454618) (lf 1044931880505704468) (lf 104466155454618) (lf 104466155454618)) (lf 206716307161176) (lf 136355146424440)) (node (node (lf 7969822186296669536392) (lf 17047568510) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 126457193447558) (lf 127555698114586) (lf 126457193447558) (lf 126457193447558)) (lf 3244321) (lf 125357210992668)) (node (node (lf 1351717) (lf 6051207670890045292552) (lf 1351717) (lf 1351717)) (node (lf 66526963769369) (lf 127555698212902) (lf 66526963769369) (lf 66526963769369)) (lf 3506553) (lf 15302230106))) (node (node (node (lf 83572548509830) (lf 1116992771199811638) (lf 83572548509830) (lf 83572548509830)) (node (lf 12550824099) (lf 7305703363693911605260) (lf 12550824099) (lf 12550824099)) (node (lf 1071985919098699946) (lf 8781623065464292442182) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1116994971229945914)) (node (node (lf 10268876947) (lf 1035953271506518080) (lf 10268876947) (lf 10268876947)) (node (lf 105015911309471) (lf 6125039690877872898070) (lf 105015911309471) (lf 105015911309471)) (lf 1720444884563640382) (lf 819738700836945944)) (node (node (lf 2214846491) (lf 128658296324182) (lf 2214846491) (lf 2214846491)) (node (lf 14027448523) (lf 936845490254118944) (lf 14027448523) (lf 14027448523)) (lf 3359035) (lf 15301525532)) (node (node (lf 1035923583015338118) (lf 936836692550352904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 17047478478) (lf 999900283755282474) (lf 17047478478) (lf 17047478478)) (lf 837753102634795032) (lf 125356808290356))) (node (node (node (lf 81605370723245044590002182) (lf 102260621770810) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 7969669061156398088212) (lf 135802505339063) (lf 135802505339063)) (lf 909361) (lf 136348502523976)) (node (node (lf 18143619768341) (lf 139646433149000) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 7969786155846221561878) (lf 106115691389105) (lf 106115691389105)) (lf 3260681) (lf 83569326866456)) (node (node (lf 14966579351) (lf 1144040757645852762) (lf 14966579351) (lf 14966579351)) (node (lf 1728595) (lf 127557308776480) (lf 1728595) (lf 1728595)) (lf 3227975) (lf 105564659515444)) (node (node (lf 129204227498147) (lf 828759097586614280) (lf 129204227498147) (lf 129204227498147)) (node (lf 15369789603) (lf 972891880533196848) (lf 15369789603) (lf 15369789603)) (lf 102258473926667) (lf 16643981364))))) (node (node (node (node (node (lf 1204357) (lf 139646433148980) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 882806691161735176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772442787) (lf 972881985465417790) (lf 15772442787) (lf 15772442787)) (lf 5771591691)) (node (node (lf 1695889) (lf 12482986042) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 828747003763834900) (lf 105015642841239) (lf 105015642841239)) (lf 1666396739890462770) (lf 1916939)) (node (node (lf 48929945346057) (lf 126450683084872) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624272032) (lf 999900282413105174) (lf 106115624272032) (lf 106115624272032)) (lf 3293453) (lf 1143997876692238360)) (node (node (lf 53330676293661) (lf 15705342048) (lf 53330676293661) (lf 53330676293661)) (node (lf 1777875) (lf 828753601907441700) (lf 1777875) (lf 1777875)) (lf 3359063) (lf 12215222326))) (node (node (node (lf 2483200005) (lf 864791190053584950) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 1071971069651173384) (lf 7449600047) (lf 7449600047)) (node (lf 128108608643271) (lf 999917876880851032) (lf 128108608643271) (lf 128108608643271)) (lf 105557411659787)) (node (node (lf 10035244966473436856328) (lf 9371981919621785370682) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1531963) (lf 936838892378947604) (lf 1531963) (lf 1531963)) (lf 7986798679) (lf 136347495645195)) (node (node (lf 101715631349909) (lf 15435874400) (lf 101715631349909) (lf 101715631349909)) (node (lf 15369543813) (lf 1044957169407737878) (lf 15369543813) (lf 15369543813)) (lf 3490073) (lf 15301247004)) (node (node (lf 6644097059) (lf 5903624711100845686792) (lf 6644097059) (lf 6644097059)) (node (lf 103367511432038939215151174) (lf 8191327236412815376420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3285391) (lf 1409110))) (node (node (node (lf 1122439) (lf 139650191573046) (lf 1122439) (lf 1122439)) (node (lf 105564995961004) (lf 936833394283855884) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076870067985174806694) (lf 972891881875374148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100062001020939)) (node (node (lf 14161191059) (lf 1144019866924793920) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 7969849205141493235732) (lf 69823350956091) (lf 69823350956091)) (lf 136905775456441) (lf 83568923738136)) (node (node (lf 85231410240267290920763402) (lf 15704211542) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964745) (lf 6125057710773940551712) (lf 48933166964745) (lf 48933166964745)) (lf 3457321) (lf 136347495497756)) (node (node (lf 125355869642914) (lf 7305586267904576503816) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232909840411) (lf 7969876236634862157862) (lf 52232909840411) (lf 52232909840411)) (lf 3359103) (lf 126455380754528))) (node (node (node (lf 614411) (lf 1116992771199860790) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 8781541968785162420236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 131407411994831) (lf 1071975472529522776) (lf 131407411994831) (lf 131407411994831)) (lf 105559156588555)) (node (node (lf 84022336846697872777953286) (lf 737352) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9371810785588751548590) (lf 8191075027137100775446) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 140204243271902) (lf 9150449835259330035736)) (node (node (lf 6375596059) (lf 15301607514) (lf 6375596059) (lf 6375596059)) (node (lf 14966972619) (lf 972878685319921696) (lf 14966972619) (lf 14966972619)) (lf 3277119) (lf 15301558300)) (node (node (lf 2617548809) (lf 7305649318299359805448) (lf 2617548809) (lf 2617548809)) (node (lf 139652943691934) (lf 891813893100847152) (lf 139652943691934) (lf 139652943691934)) (lf 83571944144920) (lf 5771952180)))) (node (node (node (node (lf 1335431) (lf 136347495645236) (lf 1335431) (lf 1335431)) (node (lf 96768634470564) (lf 999900281473581064) (lf 96768634470564) (lf 96768634470564)) (node (lf 128108474179749) (lf 891820490707484740) (lf 128108474179749) (lf 128108474179749)) (lf 15301050375)) (node (node (lf 1302663) (lf 15704997946) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 7969687075554907602964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1859795) (lf 6040502283)) (node (node (lf 48930482233353) (lf 1144040757645852744) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 7969849206241004863510) (lf 4765294659) (lf 4765294659)) (lf 3260687) (lf 1035911484024815640)) (node (node (lf 87046201075363972919787536) (lf 1144040757645852768) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1728661) (lf 828759099465662500) (lf 1728661) (lf 1728661)) (lf 3359067) (lf 125356540788790))) (node (node (node (lf 13221568645) (lf 12214403126) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 1071984263790706696) (lf 16040468655) (lf 16040468655)) (node (lf 131407277777063) (lf 130857454469230) (lf 131407277777063) (lf 131407277777063)) (lf 5771788299)) (node (node (lf 10805715081) (lf 105558888218688) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371814563866) (lf 936839991890591764) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 16712130791) (lf 139647305891930)) (node (node (lf 101715631349897) (lf 1917156) (lf 101715631349897) (lf 101715631349897)) (node (lf 56630687899719) (lf 6125039693076896153626) (lf 56630687899719) (lf 56630687899719)) (lf 3293467) (lf 128655074705436)) (node (node (lf 15235063971) (lf 828743704423596040) (lf 15235063971) (lf 15235063971)) (node (lf 66526963769431) (lf 936845490656772134) (lf 66526963769431) (lf 66526963769431)) (lf 3359091) (lf 15436447846))) (node (node (node (lf 1122313) (lf 1035927976699150390) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 828750301761896460) (lf 1466419) (lf 1466419)) (node (lf 16644907238) (lf 1044953873959813188) (lf 16644907238) (lf 16644907238)) (lf 1144014369970962486)) (node (node (lf 12013756563) (lf 128655746089024) (lf 12013756563) (lf 12013756563)) (node (lf 96114251522628260181950494) (lf 8781541973183208931348) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136905708339384) (lf 1143997876691763224)) (node (node (lf 18143888236565) (lf 126450683084886) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 6494001599448057430048) (lf 1663051) (lf 1663051)) (lf 3391797) (lf 786460)) (node (node (lf 1368103) (lf 1044917586049024008) (lf 1368103) (lf 1368103)) (node (lf 1558295504352788506) (lf 972891879862108198) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506559) (lf 12214255668))) (node (node (node (lf 1663115) (lf 864793387868880954) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 1071971069919608844) (lf 34638307581975) (lf 34638307581975)) (node (lf 140203773452463) (lf 1044957173836922968) (lf 140203773452463) (lf 140203773452463)) (lf 1144019866924613643)) (node (node (lf 100615582834835) (lf 1917000) (lf 100615582834835) (lf 100615582834835)) (node (lf 9371806279240076607646) (lf 7969732112650693017622) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1148553160883421374) (lf 83569326751768)) (node (node (lf 10805829783) (lf 139646433230938) (lf 10805829783) (lf 10805829783)) (node (lf 16040845519) (lf 936856485370560544) (lf 16040845519) (lf 16040845519)) (lf 3408193) (lf 139646433181724)) (node (node (lf 162730271342600) (lf 828753600028393480) (lf 162730271342600) (lf 162730271342600)) (node (lf 193520556818464) (lf 7305766433879904206896) (lf 193520556818464) (lf 193520556818464)) (lf 1035911486239457304) (lf 139646433034292)))) (node (node (node (node (lf 1597579) (lf 126459138850868) (lf 1597579) (lf 1597579)) (node (lf 96768634421388) (lf 8191210127429340741640) (lf 96768634421388) (lf 96768634421388)) (node (lf 125909249589412) (lf 114362498351174) (lf 125909249589412) (lf 125909249589412)) (lf 139647037456412)) (node (node (lf 1695903) (lf 125356808519738) (lf 1695903) (lf 1695903)) (node (lf 106115288719513) (lf 7231844334202947633172) (lf 106115288719513) (lf 106115288719513)) (lf 2023543) (lf 136348502523990)) (node (node (lf 10330573015638421438472) (lf 1917014) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235326147) (lf 8191246163922941165590) (lf 15235326147) (lf 15235326147)) (lf 3277077) (lf 11543150620)) (node (node (lf 88521290481808) (lf 139653682069630) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564237461) (lf 1044931881579446308) (lf 14564237461) (lf 14564237461)) (lf 3318163) (lf 105564659580992))) (node (node (node (lf 11074183301) (lf 1144014369366540342) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 7305577262904345001996) (lf 12819226791) (lf 12819226791)) (node (lf 135805726941383) (lf 8191246185913173721150) (lf 135805726941383) (lf 135805726941383)) (lf 139647037456436)) (node (node (lf 14027071633) (lf 1144019866924679232) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 7010555462912068419604) (lf 105015911211163) (lf 105015911211163)) (lf 16577781943) (lf 136348502524000)) (node (node (lf 6789122479188201341064) (lf 136354877866086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127007486173379) (lf 936836693758312474) (lf 127007486173379) (lf 127007486173379)) (lf 3522845) (lf 105557948629020)) (node (node (lf 12013887651) (lf 8191020976244990836744) (lf 12013887651) (lf 12013887651)) (node (lf 66526426882073) (lf 114361558679590) (lf 66526426882073) (lf 66526426882073)) (lf 3424633) (lf 11543461974))) (node (node (node (lf 684626317392527492) (lf 100062001315894) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550856883) (lf 7969714092754625363980) (lf 12550856883) (lf 12550856883)) (node (lf 130857656139946) (lf 1071971073811923014) (lf 130857656139946) (lf 130857656139946)) (lf 102263641784378)) (node (node (lf 29139004497941) (lf 1035933474257371200) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117039) (lf 8191327227616722354196) (lf 140200686117039) (lf 140200686117039)) (lf 2089087) (lf 83567715975192)) (node (node (lf 1279039888305635348) (lf 126459138850902) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6375989319) (lf 7305676353091263610912) (lf 6375989319) (lf 6375989319)) (lf 3359031) (lf 16643981340)) (node (node (lf 127005875298467) (lf 6493974564656153624584) (lf 127005875298467) (lf 127005875298467)) (node (lf 69825498701911) (lf 1044953871946547238) (lf 69825498701911) (lf 69825498701911)) (lf 94568201642008) (lf 12482723892))) (node (node (node (lf 79174300680324) (lf 1026926280639512634) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957927) (lf 828744804740546580) (lf 101717107957927) (lf 101717107957927)) (lf 1144045712696787118) (lf 15301926984)) (node (node (lf 819742003801809030) (lf 6443155528) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 175926223028256) (lf 828759098526138390) (lf 175926223028256) (lf 175926223028256)) (lf 3547567) (lf 15302066200)) (node (node (lf 12819095707) (lf 139653278580826) (lf 12819095707) (lf 12819095707)) (node (lf 14027440272) (lf 8781541979780278698016) (lf 14027440272) (lf 14027440272)) (lf 3522881) (lf 15705341980)) (node (node (lf 1342097980609806346) (lf 7969741112153366380552) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 15504023779) (lf 936857585955946544) (lf 15504023779) (lf 15504023779)) (lf 9060122652) (lf 1867828)))) (node (node (node (node (lf 7158066364012550996100) (lf 837769592691966006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 8191246156226359771144) (lf 3154468903) (lf 3154468903)) (node (lf 61029808136231) (lf 114362766786634) (lf 61029808136231) (lf 61029808136231)) (lf 11543511051)) (node (node (lf 1140957193) (lf 1116994970223067194) (lf 1140957193) (lf 1140957193)) (node (lf 105565532897432) (lf 8191075026037589147668) (lf 105565532897432) (lf 105565532897432)) (lf 8121147447) (lf 6443188235)) (node (node (lf 119307817394327) (lf 15435874394) (lf 119307817394327) (lf 119307817394327)) (node (lf 14161633475) (lf 127557308694550) (lf 14161633475) (lf 14161633475)) (lf 3293463) (lf 100059182432284)) (node (node (lf 105563922038928) (lf 5903588682303826657288) (lf 105563922038928) (lf 105563922038928)) (node (lf 52232775720983) (lf 1044943976207532068) (lf 52232775720983) (lf 52232775720983)) (lf 3490145) (lf 125357211877440))) (node (node (node (lf 73735) (lf 15302311990) (lf 73735) (lf 73735)) (node (lf 532529) (lf 6125012663782550487052) (lf 532529) (lf 532529)) (node (lf 9076870068535266394278) (lf 8191327250706466537534) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 100061329932299)) (node (node (lf 1812127763) (lf 15705047104) (lf 1812127763) (lf 1812127763)) (node (lf 104466155389082) (lf 114361558532116) (lf 104466155389082) (lf 104466155389082)) (lf 25233924214) (lf 1144050653854679160)) (node (node (lf 7969822190145161576584) (lf 139654620758136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 126457663250566) (lf 936857584479551514) (lf 126457663250566) (lf 126457663250566)) (lf 3277089) (lf 1116998268757737500)) (node (node (lf 3557072931) (lf 6124994647185017716744) (lf 3557072931) (lf 3557072931)) (node (lf 66526426767385) (lf 8191210143922015158310) (lf 66526426767385) (lf 66526426767385)) (lf 3539321) (lf 126455380754522))) (node (node (node (lf 1138699) (lf 1144014369366687798) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 114361558466572) (lf 12550824083) (lf 12550824083)) (node (lf 1957999) (lf 1044957172628963398) (lf 1957999) (lf 1957999)) (lf 105562176553024)) (node (node (lf 10268876933) (lf 128658162843712) (lf 10268876933) (lf 10268876933)) (node (lf 140200551866551) (lf 828750302432985110) (lf 140200551866551) (lf 140200551866551)) (lf 1720444884563509310) (lf 819738701508034584)) (node (node (lf 2214846487) (lf 1144040757645852758) (lf 2214846487) (lf 2214846487)) (node (lf 14027448519) (lf 7969786161343779700768) (lf 14027448519) (lf 14027448519)) (lf 3391803) (lf 126450683002908)) (node (node (lf 1035927981061849222) (lf 7969714090555602108424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966964382) (lf 127555698245674) (lf 14966964382) (lf 14966964382)) (lf 864774700399067160) (lf 105559156588596))) (node (node (node (lf 1187979) (lf 1035930175722291258) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 8191029990041315360788) (lf 101717107859607) (lf 101717107859607)) (lf 24696963120) (lf 139647037456456)) (node (node (lf 13745439023113) (lf 6443188296) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389089) (lf 8191147084731138834454) (lf 106115691389089) (lf 106115691389089)) (lf 3178765) (lf 125354526818328)) (node (node (lf 14966841503) (lf 136355146301530) (lf 14966841503) (lf 14966841503)) (node (lf 6107619411) (lf 1071971071261786144) (lf 6107619411) (lf 6107619411)) (lf 3260743) (lf 11543314484)) (node (node (lf 129205167038635) (lf 7305703361494888349704) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772475619) (lf 999913478297468976) (lf 15772475619) (lf 15772475619)) (lf 105562176487452) (lf 17046683700))))) (node (node (node (node (node (lf 1335429) (lf 6443188276) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 891813890416492552) (lf 97318390292645) (lf 97318390292645)) (node (lf 128108474425541) (lf 999903583229689918) (lf 128108474425541) (lf 128108474425541)) (lf 6040027147)) (node (node (lf 1302667) (lf 12483035194) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 7231817312605183361044) (lf 105015642742935) (lf 105015642742935)) (lf 2023651) (lf 1917067)) (node (node (lf 18143619751945) (lf 136347495694408) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624206496) (lf 127555698081814) (lf 106115624206496) (lf 106115624206496)) (lf 3162383) (lf 83569326899224)) (node (node (lf 53330676293657) (lf 139653278580832) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564352197) (lf 7305658340891777351716) (lf 14564352197) (lf 14564352197)) (lf 3424599) (lf 100067101556790))) (node (node (node (lf 9463472261) (lf 864791190456238134) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 8191327221019652587528) (lf 11879702699) (lf 11879702699)) (node (lf 128108608643239) (lf 127557845844056) (lf 128108608643239) (lf 128108608643239)) (lf 9060286516)) (node (node (lf 9731940489) (lf 1117021362931564602) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 7969732111551181389844) (lf 34638576050203) (lf 34638576050203)) (lf 7986798647) (lf 136348770959450)) (node (node (lf 101715094446217) (lf 1917024) (lf 101715094446217) (lf 101715094446217)) (node (lf 125357547602052) (lf 8781650060673777647638) (lf 125357547602052) (lf 125357547602052)) (lf 3522841) (lf 12214255644)) (node (node (lf 11208532131) (lf 6051198663690790535176) (lf 11208532131) (lf 11208532131)) (node (lf 103367511432038939215151126) (lf 1071984265669754916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457393) (lf 1409114))) (node (node (node (lf 1237127) (lf 100061598629942) (lf 1237127) (lf 1237127)) (node (lf 97318457409680) (lf 7969687071156861091852) (lf 97318457409680) (lf 97318457409680)) (node (lf 136904835916005) (lf 999913479639646276) (lf 136904835916005) (lf 136904835916005)) (lf 1035927978913873974)) (node (node (lf 10403111059) (lf 105559559454784) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 936856484565254164) (lf 69823350956087) (lf 69823350956087)) (lf 136905775325369) (lf 125354526343192)) (node (node (lf 86871821664394) (lf 136347495645270) (lf 86871821664394) (lf 86871821664394)) (node (lf 48933166948361) (lf 6493992592248802672672) (lf 48933166948361) (lf 48933166948361)) (lf 3195179) (lf 139646433034268)) (node (node (lf 125355399856260) (lf 936831194992132104) (lf 125355399856260) (lf 125355399856260)) (node (lf 1558297154224275530) (lf 936857585284857894) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3383707) (lf 136354744074360))) (node (node (node (lf 1155211) (lf 1144014369366736950) (lf 1155211) (lf 1155211)) (node (lf 169328347742228) (lf 972891878117277708) (lf 169328347742228) (lf 169328347742228)) (node (lf 140203773485263) (lf 127558248693854) (lf 140203773485263) (lf 140203773485263)) (lf 1116998269764829248)) (node (node (lf 84023517438318590189256710) (lf 786504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9371810785588751548574) (lf 1044923084546768918) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 140204243271870) (lf 9371810764144247308312)) (node (node (lf 4228112407) (lf 126450683084890) (lf 4228112407) (lf 4228112407)) (node (lf 16040714443) (lf 127555698163744) (lf 16040714443) (lf 16040714443)) (lf 3309887) (lf 126450683035676)) (node (node (lf 3288653833) (lf 936838891573641224) (lf 3288653833) (lf 3288653833)) (node (lf 53332690018337) (lf 114361558761520) (lf 53332690018337) (lf 53332690018337)) (lf 83568923705355) (lf 6443040820)))) (node (node (node (node (lf 1597575) (lf 139646433181748) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 127555697967112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 127558718603460) (lf 114362364133444) (lf 127558718603460) (lf 127558718603460)) (lf 15703703563)) (node (node (lf 1433735) (lf 136351925076026) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 6051252713483388846100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859763) (lf 9060483158)) (node (node (lf 10330573015638421454868) (lf 139653681233992) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13356277955) (lf 8191210135125922136086) (lf 13356277955) (lf 13356277955)) (lf 3457297) (lf 1116976278525444120)) (node (node (lf 106113677910169) (lf 136355146301536) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584277) (lf 7305703376888051138596) (lf 14161584277) (lf 14161584277)) (lf 3391835) (lf 128655075672118))) (node (node (node (lf 10000375941) (lf 100061330079798) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 6051198665889813790732) (lf 11745452199) (lf 11745452199)) (node (lf 135805324288199) (lf 936856487383826494) (lf 135805324288199) (lf 135805324288199)) (lf 9060433972)) (node (node (lf 11879456905) (lf 105559559307328) (lf 11879456905) (lf 11879456905)) (node (lf 1414162721943142426) (lf 7969741118750436147220) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16712130743) (lf 15301927008)) (node (node (lf 119307817394313) (lf 16644866168) (lf 119307817394313) (lf 119307817394313)) (node (lf 98530627489893313900199942) (lf 828750302701420570) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3375389) (lf 12482723868)) (node (node (lf 11476983971) (lf 7010429355525432049672) (lf 11476983971) (lf 11476983971)) (node (lf 53332287348761) (lf 7969786164642314584102) (lf 53332287348761) (lf 53332287348761)) (lf 3252619) (lf 1917100))) (node (node (node (lf 4899086345) (lf 128655074967606) (lf 4899086345) (lf 4899086345)) (node (lf 3691421747) (lf 7231844329804901122060) (lf 3691421747) (lf 3691421747)) (node (lf 16644907236) (lf 972891882009591878) (lf 16644907236) (lf 16644907236)) (lf 864793392096739386)) (node (node (lf 14161240211) (lf 1116998268757950528) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405495) (lf 972891878654148628) (lf 106115691405495) (lf 106115691405495)) (lf 136905708208312) (lf 864785696656195608)) (node (node (lf 18143888236557) (lf 15704260694) (lf 18143888236557) (lf 18143888236557)) (node (lf 129206509461699) (lf 7305658338692754096160) (lf 129206509461699) (lf 129206509461699)) (lf 3424565) (lf 1867804)) (node (node (lf 6912598055) (lf 5903651732698609958920) (lf 6912598055) (lf 6912598055)) (node (lf 1826911) (lf 999913477626380326) (lf 1826911) (lf 1826911)) (lf 3539327) (lf 100061329932340))) (node (node (node (lf 1155085) (lf 105565599039546) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 1044953870201716748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144045712696983758) (lf 8781650096957661364312) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 9060401224)) (node (node (lf 6715326495144419672198) (lf 16643981384) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 6494001593950499291158) (lf 1581121) (lf 1581121)) (lf 3449251) (lf 1116976278525247512)) (node (node (lf 12819112095) (lf 126459138850906) (lf 12819112095) (lf 12819112095)) (node (lf 1712334) (lf 936857584882204704) (lf 1712334) (lf 1712334)) (lf 3440961) (lf 15301607452)) (node (node (lf 162730942431240) (lf 7231871349203642138632) (lf 162730942431240) (lf 162730942431240)) (node (lf 1585320401457315872) (lf 936853187909369904) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 1116976279532273688) (lf 704564)))) (node (node (node (node (lf 1335443) (lf 837769591081353270) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 936856483759947784) (lf 3288719399) (lf 3288719399)) (node (lf 127558718357668) (lf 972886383511928902) (lf 127558718357668) (lf 127558718357668)) (lf 139646432673803)) (node (node (lf 1695919) (lf 1035930175722405946) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 7305631310497920057364) (lf 136902151184567) (lf 136902151184567)) (lf 8523817079) (lf 136347495612427)) (node (node (lf 84122774184073) (lf 16643981398) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624729795) (lf 8781541974282720559126) (lf 13624729795) (lf 13624729795)) (lf 3162391) (lf 1409052)) (node (node (lf 105563922088088) (lf 1144050660498456696) (lf 105563922088088) (lf 105563922088088)) (node (lf 1613973) (lf 114361558663204) (lf 1613973) (lf 1613973)) (lf 3375457) (lf 12886310976))) (node (node (node (lf 13221666949) (lf 12214517814) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 936830095748923404) (lf 16040452263) (lf 16040452263)) (node (lf 135805726941351) (lf 1044943977952362558) (lf 135805726941351) (lf 135805726941351)) (lf 837769595309211702)) (node (node (lf 14027202705) (lf 12885606464) (lf 14027202705) (lf 14027202705)) (node (lf 102816351084699) (lf 7305703368091958116372) (lf 102816351084699) (lf 102816351084699)) (lf 1144050661371723958) (lf 136347495694347)) (node (node (lf 7969714099905612644488) (lf 139653412798566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 113263053914246) (lf 7969714100451206758426) (lf 113263053914246) (lf 113263053914246)) (lf 3178785) (lf 105558888153116)) (node (node (lf 15235113123) (lf 1044916486537379848) (lf 15235113123) (lf 15235113123)) (node (lf 66526963769417) (lf 972878685722574886) (lf 66526963769417) (lf 66526963769417)) (lf 3449251) (lf 126455380754518))) (node (node (node (lf 79174032212100) (lf 125356540117046) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388643) (lf 936839991353720844) (lf 12282388643) (lf 12282388643)) (node (lf 130857655943338) (lf 8191327255104513048646) (lf 130857655943338) (lf 130857655943338)) (lf 102260621656075)) (node (node (lf 83417800140907063963435012) (lf 1116998268757999680) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200686117023) (lf 1044953870738587668) (lf 140200686117023) (lf 140200686117023)) (lf 69826438225983) (lf 10200973336)) (node (node (lf 1279039888305635340) (lf 15705342038) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 7449731143) (lf 7010555469509138186272) (lf 7449731143) (lf 7449731143)) (lf 3424567) (lf 6040502300)) (node (node (lf 127005875364007) (lf 828750301493461000) (lf 127005875364007) (lf 127005875364007)) (node (lf 69825498701903) (lf 1044957170481479718) (lf 69825498701903) (lf 69825498701903)) (lf 83571943833624) (lf 102260353220660))) (node (node (node (lf 385055) (lf 8486367067296275890234) (lf 385055) (lf 385055)) (node (lf 101717107957911) (lf 7010438369321756573716) (lf 101717107957911) (lf 101717107957911)) (lf 1144045712428351662) (lf 126452897726536)) (node (node (lf 819742003734659206) (lf 15704178760) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047604256) (lf 7305703369191469744150) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 3383707) (lf 136349643374616)) (node (node (lf 14966579355) (lf 128658296324186) (lf 14966579355) (lf 14966579355)) (node (lf 14027440272) (lf 972891879459455008) (lf 14027440272) (lf 14027440272)) (lf 3547567) (lf 139653278580764)) (node (node (lf 102816082665643) (lf 8191102041038283653128) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772459235) (lf 7969885249331675054128) (lf 15772459235) (lf 15772459235)) (lf 100064618266652) (lf 15435874356)))) (node (node (node (node (lf 872488965) (lf 8486340043499488362550) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 972891877848842248) (lf 4228243499) (lf 4228243499)) (node (lf 13208400242012121219142) (lf 118761215950936) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 100064618266676)) (node (node (lf 2214731789) (lf 1144016568389943354) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 1044923084412551188) (lf 136352328261814) (lf 136352328261814)) (lf 8523800679) (lf 9328918618)) (node (node (lf 101715094462601) (lf 1917018) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235375299) (lf 1071971070590697494) (lf 15235375299) (lf 15235375299)) (lf 3326231) (lf 426012)) (node (node (lf 2617548835) (lf 936825697433911304) (lf 2617548835) (lf 2617548835)) (node (lf 48934106488855) (lf 972891879727890468) (lf 48934106488855) (lf 48934106488855)) (lf 3514795) (lf 128655746760768))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (node (lf 106114751783085) (lf 828747003226963980) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781695141208057757862) (lf 1044953873557159998) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 100064618561590)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (node (lf 102816283967642) (lf 972878684514615316) (lf 102816283967642) (lf 102816283967642)) (lf 206716307161176) (lf 819738698689249304)) (node (node (lf 7969822190145161560200) (lf 6443188310) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1035941177349128326) (lf 127557308727322) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3162407) (lf 1144019866924613660)) (node (node (lf 125905692565667) (lf 6493929528659879837704) (lf 125905692565667) (lf 125905692565667)) (node (lf 12691792317210438467608) (lf 1044939578295173158) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3187075) (lf 136350985551962))) (node (node (node (lf 106507) (lf 125356540166198) (lf 106507) (lf 106507)) (node (lf 837769598262853778) (lf 127555697999884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8523735143) (lf 127557309120586) (lf 8523735143) (lf 8523735143)) (lf 105562444988480)) (node (node (lf 83572884127876) (lf 1144039662563606592) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551866543) (lf 7305631311597431685142) (lf 140200551866543) (lf 140200551866543)) (lf 140204310388959) (lf 102264782405656)) (node (node (lf 4228128799) (lf 136355146301526) (lf 4228128799) (lf 4228128799)) (node (lf 14966989007) (lf 1044931881311010848) (lf 14966989007) (lf 14966989007)) (lf 3506491) (lf 136347495612444)) (node (node (lf 1035927981531652230) (lf 8191075019440519381000) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17047478430) (lf 936857585553293354) (lf 17047478430) (lf 17047478430)) (lf 83571943997464) (lf 125357210992692))) (node (node (node (lf 1187975) (lf 1116994970222919738) (lf 1187975) (lf 1187975)) (node (lf 135802102669479) (lf 1044917586854330388) (lf 135802102669479) (lf 135802102669479)) (lf 974899) (lf 737291)) (node (node (lf 48929945346069) (lf 15704211528) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691323553) (lf 8781442895090918227990) (lf 106115691323553) (lf 106115691323553)) (lf 3195149) (lf 1035911484024733720)) (node (node (lf 1318945) (lf 139653681234010) (lf 1318945) (lf 1318945)) (node (lf 5839151123) (lf 8191327234213792120864) (lf 5839151123) (lf 5839151123)) (lf 3342663) (lf 1409076)) (node (node (lf 6862972516324592599178) (lf 936845488643506184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15504007363) (lf 127557308907568) (lf 15504007363) (lf 15504007363)) (lf 105557411463179) (lf 6040502324))))))
set_option maxRecDepth 524288 in
private def p19333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152285c5af0a1522b60be83dc8b8f00c403a433986d60ce22dfc02b00a916de17e819a89c7138c1f1450f8256351a281c17901e909ee2cf8cb501be1024062849304f61314150415b817a056c28084fd0a061464294850f01ca05140c58269054a0bbc17145af8a26036218ac57505e90c4e18a8313092516b613785550a9516a62ce83e88b4b00d406f45a3824e0a46014805885130a2424582908b3f00d465945878166324a199c8ad1165014e0ae8d42803f017c00f403d807a014a0a2c061028901c602f8070865f010c19741d380860cca020c04103a5039e01f80e681d300fc07440e5807e03922bbc5b70b0d155e2db85568a4716dc29145138b5e144a283c5bf0a0d15d62bb85748ac315dc2b045538aee154a29ac5770a69149e2bb85268b3b167c2ce45898b3e16222c1c59f0b0514ce2cf8532814b16a405245818b52168a29ec5a90b0112162e384848a1f169429e44858b5a1212052c50f0149029e01a8c9e804f029c01380549a2701246894cc580d63312660c06b198132d601a8cb4990b012c642435180da0d420ecc04903b10d4e036835283c301240f041dd809207720edc04903b5077e02481de840b01ac10241ff80d607fa100c06b0401080e0358202990701ac64140ef808e03ba07bc04701ed016e022805a81e3011c0784c7980d231e20a3c069028d0cee025833a867b012c19e4d4b8056015a688c0b119f131ce0248c72823304646884d2988060072690c16d01eb011c07a416382c634a4690818a9a53058c020826d1a51352601380a700eb019c03a433f80960cfa6a3c4c9078535160b883e28b2b03e40cb4567816a0dca2b1c5950acd15062a085af0ac514a62df85289a8702ec07d80e487cb020404283e49a8308cc23c450d86d2111203dc50d00f534fe015812c9a6301046984d3d816e0d7c04c45158b4a145269dc5770aea0be269cc97f12d20f544a24d378166065267ac07b19ea039a039c085012e091a00fc01f00e534d604282489a67020404982468a0f141c03d45658b4a15922a1c07b0a860632698c0bd02c2018c153826d028a34a428c852a8a9316542a44cf180d633c2079c04701e534be023817b01e114b60b180610a5915fe0d482108ad315a42bf452d859605142b385950a5934b60d481c29a57345c17c453f834e14fa694c0bd01c9349e1be83d1079134961e889869a3f024c68f41f380c607ca691c1eb0a8a16e22e1c2c505e515762e1855c9a43146429d4d1f8102092268ac0ab1a29347605982489a3715242ca85049a33125c1e985589a2f16d42b74d158416091a689c22903b115162d485449a23011c05f80f29a1f0de41f54d0d892e12f2685c5c90b1f170c2c74d09888e1042683c23d05e516d62db85b49a0b09441314d0389420f5426e4d0184a209822e2c5c70b8a339a67fc3610131151e0d381c28a13021423a4193815a064a0fac1f500f614242a34cfd805601622adc5c70ab5339613085c199ca12f227fc5c109fd142e285807a866301ec198850b0af716bc2bd4cfb817a33ca67cc02b191933de67a807a99e733cc03d45198b5e146267ac5190b5e142a679c50d1952039228bc5bf0a2d14fe11a804904f207620e5c1cb0a7d0156022805499e306a41024cef86ca0f922bcc5bf0af114262e085088a8733bc29b414980d2052228dc51b0b4a150a27cc517039716fc27c41c5838a001c0e54cef8b7e141a2d3c08101060bb2278c4f10b4d31f663e84ba99db012c187833a98ff002400d81c2829701a40a542e7892e31fa172c2e701260b922acc3b7197d13d627a855899ab33542ad41b3836206cc2494ceb83060faa674c14302a9339e24b84dc999f333c2ad4ce58b6615362e1854c89df16d4277856f05e5161605a819889ef161427b859707d1338e252832d074933862578297099d337e25184dc99bb061c17a4cdb8ad615562e3855499b3061417a454f8a9e0bd4277856e99af171466ac5c70a95334e12781d104dd16362c685c70a5d149625584e689e713cc2924cd18b8e1632667c5c70b6133362e3858499970aec15e825b040133262988cc78b6e153a662c1b704660802661c4a9075e038c1d34cc1845e080265fc4bb0b370fa41bcc5b50b6e166a1b7c36f010a0de265ec4a3058e09ba65dc1ab03520afa65cc2d1057501660228058996f065c0ca816f060532d606180de99130c5c6444cb381be005c0e34cb1810202141ee4caf82f60f72656c085012a065219bc04b066d32ae2be8ca98b4a146a653c425085e124a652c08b01220072651c1ab035a124a650c4ab07b5327e09280de993b0d7c64c4c9b95aa29f41cf8aca993305c41ee412d815a01140968054833b01fc0468198832f06740408196992f12ac2674c9586be0dda649c24901260662648c44f0896323e25684ce80af01140578056991b011402b4c8b845a11da644c06d06c60d421efc17103290d6e036831106b50ce6025830f06710f6e1ef809507b5321e02280b100ad0d6e1ad8350990b0d7419b4c83835e07fa640c491091205cc0ba828c98ff12f426d8c7d8b6231ee2e385c498f3033c0a34c77876e130225fc49d097d31d61c08383003931ce0d7822f03c1230e1e888c186fa0f1a456c8ad075a0ec445748ad915a0edc460482f918620bc1db884891870eb41d888309167230c46b83ab1165) (ReplayFast.packedGroup 6 0x289c4e5839f143909ae2cb8c07011e0234022868f17062ec41358a27177a198c5fe85e305320bac2f6863a97fb023403f804501f2061c0cd89de977b011c02289cb05360a5c2f1863b020617b417e89de84d7301c135829b0bc60144337426b808e2e0c34c868f180e023c046866304d62ef42f1829905d618ec1638b0e977b023403f804701f2061c0cd8ae484d7165c3318c0717062ec4347808d00fe09ac0cd85e3030e04145bf426b853218ec31581e703ca09b41358cb29763011c34c808f011a01240228bd313ee2bcc08285e305360a6433182eb0c760b1c5de4b83808e165c6038049008a12ac2748b8317a62f3c4fb8af31ade04145d885e3053608f43314b838b2e301c25584e917063174047807f03ce09247068bfc98bb011c14d82fb0bc6079c600810515f92e0e0228b82980f165c6038c5c98e3011c025809100fe0ddc6308b1b18a20d141cf866e98bb011c0258049184a30645828bb9073e133c25684af0d271a4c0e8863a980f024404684cf09560f8a5ebca0b020627022cbc091011a38641f18596964b271c07d89b08b2f165c07c808d00fe383c26484c7164a066c14b8e0d1c352c962cb8e0f099201145928b839c1a2882592cb2502022e0a50ac047008a272c50a89de964b011c5924a1581f626d22f6c047008a272c1368a148bab2f5c62e841d18e1165e2cb84c91c32024404683e31c1d165e1e08e19075217a42f885970baa17642f68c07058216a466f4c07811a01fc0ca83048bdb176470c85f10122023c04685dd05d60b1c1f18c068bab12bc26645978bd238642f883a90002003426385d50b2e176414b85dd038e38a470a85ed093e38d62d484dc8b2f17c42518001001a071c70a85ed07d2165c63d8e3388be13622eace190be217a426383a90baa38cc2ee82970bb2128c71a85a909b138d6025804908ba110c22f85ec8b5316a42e64e3385de388a714c049008e38a2718c2c719be38be1798e2d8aea173a501c1e31405175603f80010baa01d410a4e2985820b1414982550bb5389633985df030e197253cc101020e29e270cce190782132471282970956024403f8e2906ee386e0228001001a386c0e38e151446012402886390cee07445e84e2989560124000800d0bb2383470d81c71c2a2f440e885ec9c4b38947148e2d0bd206142e84e2d808a061c33980511c5738345114e29812201fc32e85dd00a20ddc713c04514453896046807f033602441bb8b7a9c47023c03f82489c430b441834e1f87ba13a270ec049008e0b7412a82929c3701240228ba394462f440f28ba29c330244046807f06ee0f746104b8d83ce07945c64e178c72074433b4e1580960124709c3f508813846000800d038d383e6108e0d812201fc1bb4e0b8092011c16982889c13001c0ec4e07861a0d041974e05805a0162701c009001e005400d8c75073138061b5833e9bff0ff422d4dfd86220d426fdc4b309cd37e60d981d89bef0c7c2494d91819603da2c6cd910981055e2c681569beb12c42724df389660b4c2744df1858e0bd26f7c4ab089613326f6c4ad099937ae1e084ce9bd30f3c1f64a93999a0e9a542c3dd09d528ce5498a85029e28ca6f3c5b30a9a34126f2c2631bc7154c2de84ba9bc3019c03582109bbf093c06a82629bbb093c1314ce5849e3392517ca8f029e28ba6edc5b30a9a34026ecc0030026070a6ebc06700d6084a211c42309253756108808900fa0922343c0030026071a341c06d00d61a1c6aa868289eb13d42de4a4582a605345224dd3811201f41234a5582a229526e8c22f035e076a0dbc1b5036e124a6e7c1a703b50dd61f1808106e9373605e8cf49b970f9c5104dc982ea0ad40a54dc7893e136a6e2c0b31b8705c404c4dc186d60cf26dfc227040e36f60d481fe845705bc11582ff05c536ee05685be8b8b17142d84db99a160f2268dc1a100e2346c0f9414582c202f40a24db7846a07626dac0cd029533d601f8cf49b6700e46d8c40d038d36be01c801c87ff0ffc6d6c4b5092533de04b808503b6001c646431786c60c5a125c15d19ee03a2122c24b010609126d5ccc70add36a616782550571369e2ce85cc862f0c5c19f4da58996121c20842ad858a0ab26d1c3d5075a0faa138c24f058e09c26d0c1fd057d367e1fb84529b3b0b0415d4d9b8b320fa26ccc3d30795365e2dd84ba9b2b125c25d4d9387f60fe400e4d919a2e0bd26c7c1fd08a936360fe82b89b1709441574201835208026c4c06100be361e0c281569b0b349c2c885b50975360e03380a90131360600281c289ff062c27f80709aff00cc03a4d7d806a071a52cc21b044a296227ec023007e027c6bd80530a2e13f26bdc15300e135e61fe84529aef02bc6bac02d191935ce0b3826d01c935c6057805a9a531014694431b812a0dda140c27705020c6618d8319092535be11582fb1adb02dc1244d6b99b60bca6b4c00500a9359e1fb840e916700a44594d65845a091a6b1c09701260f726b0c0b706e5357e01780749abb0bac6adc255057d34f6115817d1a7914e605f80f689ff13fc29c4d5986d20cfa6abc369067935561fb84589aa70ff42204d5186d20cda13dc03504f5353e12882a89a9b340466a82a89a8f0c9c00d81c69a87144429b80d7031632ce130854d0ada0bca28dc51b0081327e18783369927006c19348b3824e)) (q (ReplayFast.packedGroup 6 0xddc00f8145068a0244046816307460f746304163801e051407e801f068a034402380450d1e178c26081370b7605fc0adc59d07e1051600f8049008a39341cf8e0d189a27cc34783b701ae2e0c34a829b0532190a09ac2f907e216742b940d7808a035c7068a0881af281c70683910d6901c60b483a301cd007e00f804b1c1a305200fc01f012201fc025807101ae0dc45fa40d78a1e38340f389b4813b023403f85b680e30c04711401f8a1e003c02580d7026a2d645cf804b0042294404e801f028a14040384145803e012c0238adf0176034471b80210b5d007e0258a51008e2b7c05d8049169e034471b808f011a01fc0058a4302960a940a28b6902ce088c1368d730a3a07942b18b4905960bbc1218207003d0516005808d02960a940258dc9003f2d54024804b169e068410e809d03e61524282801e826b012c06b8049169e079c28740d79c1a035c287804b00922f1c0f38bf481af08ec5638e0d0a1e003c08380a101a2012c0248047008a00ec2e8813518e22f1c5898b3d01ae0514152815b05de0bec0b18c3082b7041c010804700962c4c0248bc70142023c046807f03ca2e6c121820b1b7e298c5ef80711a62056c61840d782ba02ec08380a1004214ac29485130a32079406b8d7300a6093c6a14c718a1e003c005808d02960a940258049178e31c4111821d186237245ef4c71809601245e380a10042000400681e51736070c105820714c6346c5ef4ac7801e2b1c025807f000201d45214589874a16246cb4c0d83ca2e3a5cfc07f000201d2563c08d0016051a287c09100fe0ddc022804b1431003e048807f06ee003c0228a09001e143c71349c5808a276a287cc710a1e27124d8c047008a271a007ce0d001e271402583931591165e1fa840e86e70e8c2f1400f8686003c2cb809100fe011c4d880510bc60e8c1b98b10936327140078343136204ac0078a07812201fc0258e3a9363024403f8373158d003e4e2809100fe0e5472089c5001e00041ca8327012201fc022840d06e226c40248e3d1559160e17d8e228693160c1a44a05940a281c1a38c0c940b0d141a08a04954b126c25d49c59c1a165c02586b51b96373455289c5189e012c1a3839718852a960228aa5068a0d041cb8a16954b3134024800d154a0d0c5cf4dcd811a01fc09281949b97012c6388ac9068a2b3a638c04513611ad602586b5182a0d1460f4c4d808a288c599c34518c52a960228a1e938b0f3c0258047008a276450d8dcb138a0e7434749a38b8a343235ac04514111ace25584ca831b040c0ae818c8d63023c03f82468d5f12cc70e45e99bc634122cbcc4d0b2e1abc2f4809100fe011472886af04d6268c2cb45e9872a17a2357c6b5189a0244046804b00922ccc1a28aa51b9a1ac472186af18e20f8c258844508c61aca599cb331c993736196868e954b0d0c048807f06ee311235acdcd0b2e2a9435a8c4d0bd3024403f804b0bd204ac71d4dcd8b2e2a94135804b008a268c5034aa5812201fc0258b331c8d1ad6626826b0d6a2a942cb4b33989a09ac59986b4954b2a94599c3b10d1d2a96048807f06e20e544da804b008a003450d8c531c9207945cd49b5809601245e345978096165c7068ac88b2f024403f8e410b2e38341a189b5158d17a602885e8936b26d45998aa4936b01240f28aac834b06940d184848b2f01142cb89b48d5f101c3574c4d812201fc0228c4d1b9a0ddc4d84dcd84d63734727826b189a024403f804506ee0f0c50f4e4f989a024403f80451c9e39461bb8a089c9f04ac6268e4d808a024403f8377143d392e1fa84109407280c4fc45838b0616ea722c611030a199a71fc44f089a38e61fa8414989b38fc626826b134638e2626ce45068a0d0c6268e3f012201fc024800d06ee2e7e5e68c451c9207945cf4e49881a35f2722c26b1b9a3912721c09100fe0d147214e45812201fc0258e46989b38fc71c8c4d1c89391e1bb8c4e9c8b09ac6e6804b04d6268c62c4c4d9c7e38e41358343068a39144d18c4c9c8b0d1471f809100fe0e54721c37718c538fe048807f1c7e39061bb8ad088871534133443f8886121c21f4e3f812201fc0258e3f06ee2b2271fc3431c1a2b1c71f826b089d38fe0248aad081a38f60f28aa49c73024403f8e3906ee2af271cce39012201fc71e826b1b9938e602583951c1a38e271ec377183d38ee1bb8e39982a38461a18c0e966710347084a4394862ccc0a88a509487054c0a68a429c6f012c0238adf01fa2a5a714c2b304bd386e24b84d89c3309b4111824a9b9b0edc1d58694939f0b1467349a382560f0a4cec1611b99266e2d9854d04c126664cd89a51332053c4d1499b933626740a889ce9337054c0a6899a9c2f153c6824e0f89561332659c1bb082e19d262ec4af052e13325c8c299099d2e1e1278cb295d308f417c49e7873e2ba2349cb8703d22eaa321cb910c86111c4f346438c860eac3494b9198ba279e000800d038e023c03f824913ce07940f38e0d172131762238e1693cf01fc0478249008a000400681c718ba38344f34c5d808a078c70689fe980f078c0f28a0097fb0b041494bbd83ce042c5514bb1937e03fc4d54b8397062ec434783b90cdd2ec61d783b30ce52e0e2f485df0756178a135c26b0b2f024404683dc84d7165c1358c710bd9190e32181d10d6117b60258047008a) (q (ReplayFast.packedGroup 6 0x12f46868e18936326c470d4e9b893619ba74cc08301020baa254c37d095136e625083d906fa36e426c4e5585be395415c414187b2050274bc483079105062d985b10b1e31ec0a083c88b8b125c2e24a93952616c26c2c3ad1b0915de0c389dd01fa2b8a254c4a901c615da74ac3c1053915de2bb83c89d2712841be83d91b721372748c6431d060f72747c29d1c1d3a3614c84cc99af160c66b8dbe9d170f4c1ea86f89d13149c2d0415b830e056a743ccdd1b56098a742c54d0a413a0e292836d0c8515de2bb83a69d030c6419f4e7f881e00e40e14d8589363612209c3f5082539f622e83cf1b9139ee04b8233150939e61b683dc9cef032c0794e75847a1e52739c577118539c61ea8b328b5716742d54e6f879e09aa736c2c10c85330e1be83d11985134614c84d09cd707cc13cc2790571332e1688cca9cd308dc0ec4e67879e13a2732c18705f136b61fa8dac9cc7003c2ef47e5875a1f92638cd2707a231c2730c36506ce372236ac6d90daa0ebc3f246d987720eac36c4e5f9cbe203c1e888049cbf0f541e987fe9cbb1fc41e887ee9cb701a403582bc8ddb0db464c46eb87760eb41db86ea876b1bb41da83bd11e91bb637683b10df530ee61d83e716d5396612d825d0039332e15e82bb00d6122c6654e5785a20c12665c2d119960af472ac23309cd114615c84510925394e16884e884cb06ec1324e51875a0edc47d4e4f87a231c44614cfb807e33ea726c24d04c1392624483870995391e1ec8e1a9c87110421e8e4186d60cda71ec25505ba0aea71dc25505ba0ae22c8c3d519d515de2bb85909c6f311c6288343144138ce16084ee9c57340c4a2415583060552677c3d319dd2d3e06a8181169d389e1ec83d312a1045602881149c472ed40f38a089c3b125c24d89489c33126424d895c9c1b123c15c4dfb806e0c9a6cec3b11295339e0c28df08283339c0a08d9c9bef0954257849289df13bc25e459b8b3636526f5c2c7170d378e1ec894a9b9b06145a74d5d828e357415e4dcb87aa1362291c56f0a4604524cdc99b097d372625584e49b8f126425e4dbf849e09826cdc31d1bed365e12a82cf0575361e0078638969f0b1c5a742f78a6a15d40c282bf057205041608d8705ee01bc11d82109b170b7425984e887ff09541ff4315862a173a6aec1471ab914e629c84e89af705ac0b782bc9ae70afc6a7c2b902ea051a4cdc24f1335350e25684449a6306140c0870a9a5706145bf4443888612ea349c6930e75346e04a82ea86f30fac1bc84ba99df0f544a04cd5876e0ec44a74ccf801e19f2662c00f0cf51976007865c9983003c33c4c839c7e105a63ec227040931c62c78d9a84cb093c1324c4d9a5612ea26dc4a3058e136a606c4b107ea11125efc2c51a1a333c6a74b9f8962111218fc31f0622103a4d8c9b10b952e6e1468b6982e6031c0a34b55933613025a7c54f1bb9298611e8a6096930b0466c443b888e0fd421d4597888e165a59bc4c913ad2cce24f8e32887712b421d4443888616ca563c3d9129929866ee8a559b560be2528c009038d291e0b58306944b0dcc09e4a0787e227fe1bc84c0938f362c66a8d008b8b171425d49c5865a107a4dac1c1082926c62da8d0c933f117c6e3490f8376099a125c03f04951ad614a82888d63003c313469383061b8a300c00f0c011a3e0d7822f0409190e25584e88c230f542ac437586be0dd2285c16b028d008e0118d7a836306c4285460b825e035a2e8c17719dd16de0bb81468b5f0a6c6f54583858e337a029c03f00a506860bb81a08ac705dc63c445188a233122a4c22f1905151e03080631b1514ee1b68233013114e624582b88827111c266843d087608d413c8369193e104c295c1a703b114a616884e68a3b0b4c6fd45138452077a287c017000a071a285c27503b914160d381dc89ff0d446aa44f987ee1042271c491051d11c627c803c88df00ac2a3437381ea14e409f437186da05f4271416382c6295459b432b921e117c48542cb896a0fd421d4243815e092210bca231666314a0c5c4970315082e2158e0083e706bc66041a1819e052a0a2c69303ce303206bc0ad00b500ee237809708e1007e02d8059010a002419b400f808e007c007803b01ae0d147068b1881af011c0228e0d138d00ee007801f1c1a0e4402389b106862c42007c03b001e035c07e81a081af00ec0a280d7078601142648e2a8343007c0d0803b078605120d0c37304d5062e63e84d8807705141c88e0d0342011401d8b9f133d00ee00f81a103e6011410589ff042e051406b8131138a028c0ae80f9001e02ec01d805f0046054c121818b05e228442858045012202341ab8355144a138c51042438a7614dc28c85070656039a105c1a1028a035c09880f9001e011470689c51c4e057426486b11c4638fc177820b133e008c0a9809f09fd07ce024804513e50686706801f01ae05141a1813101f206841c88b6c834305141c8814501ae007c1a18c49099201245e180a10752003c03f803b000201d4530805f02a6182c30884c10b7616741f48355074638640f38c2f0b062fca0b1c153029a291a0a2c00f028a03f400f80d701a2023403f8047008a058c0d083a30bc61a5409b829b0331068600f8163028a0d1400780fd01ae0344023804504d617bc09b8e0d033a01245e6830103ce2fea0b1c09100fe) (ReplayFast.packedGroup 6 0x17641d6849b154a37cc35785b30b6216ec0cd85dd0bb61534666859d031217a46808ec706fe009406c85110a2a145c27d803d13be014c4e540e784d60394339808d00fe0124022812b024a192c6f986af0cce066c073865b030e034452a89df03ce2d42092c12b0ce60ebc552849b0b76167467585f70b661534339808d00fe01146f986af0336049406885e90c9e061c1338c4d03d2277a095c673075e09ac319861f154a37cc2dd86230b3a061c1f740e58d623b8c07283f31de619cc007812b0cfa0ea400783d5031611742be412b87423b8c07283f31de612e41e1851b0752024404683e30ce603e40958131199e0f54776800f0092011c02283d5031611c45798b5113ee106c55844718096011c20e8a1d16e62c54565841b8142014c010847087433b8c07283f31de60ea43398aa50b6231ec007849b012202341f1804b008e093c66783d51a06062c22e857d074209b420e8b148743012c024804717962bcc20d83a1090915f602580490cee11141fe86788a370ea43398aa50b6231ec0078091011a0f8c2be851b0cf915f61d48673001e024404683e30cfa2a942d88c7b0096012402383d51a06062c60c8bb90582117477582890c8e11141fe86488a3701241ea85c11a05110e1fe8d8e824b011c50a8125153a040453e412581fa041c57240e781f219cc046807f008e066c3338a15030e2a7407e8ae481cb0494048808d07c619cc0258049008e333c1f98497088636542d88c7b01ce0f5468185ed18ae2f4c5908c9b1dea088c1d08eeb0176059c07e80e5034a146a073c3f3199e110c0928091011a0f8c772800f00960124023804518ae2f4c5908a2715aa062c2e28eeb06ae074c05d816701fa15f465480e688873bdc1f9c673199e0fcc1ea8efa87e71a54772826a824b3b8c005800107e618d422180df0d32049406886730092011c30a85f10d7a126c6f28aa5049a093c2de864d0aea0a541498b490cd517c6339826b0b5e0a643358edd030a2982092c6730096011c1d683af0d7a17c413581250bc70e741cd83e715bd110e1f986991dc619cc023804508860eb41d786bd0be216bc0ce813c88870fcc34c8091011a0f8c1d3862087e73b8c3398ee504d60fcc31584430d2917067748bb88887110c31d849701a217046ee4443892e034402480470886268c160829304aa19542f482c50776198c14a85e28887012402382890582268a1f9cee504d6024404683e30bea110c3518091011a0f8c2f6826b0ce601fc02480470c420fcc2f783af17a62c840808b7f03360c0475a43f3812202341f1862106fa19cc250826b01a218bc325824f1bba152c63d8cd1090a136446183f308ba0d3422986ba8c43012c0238621160918be1358091011a0f8c3398125052a391476f8b7e8c4330941cf8c18888717d42f684a10ce6034402483ad17a6079422145f5894209ac33980490c6618bc1d6837d17a62a4c30f85f50c5e19cc046800b028e2d040a186211b2e067469586229dbf1a543398091011a012c0238edf07c62b941cf8b729dfb38b45c24efb84d633121d3c04b008e305c1d18b02831316ec2ce818907dd0dfe05d837f074d3be61a684529deb01240238bd304da2c8235ac049008e1ad2771cee30ce63bdc77a8ef89a4f050c6934ef9892a32fa50ec04b008a287420e8a2a9def19cc1d68ef29deb19cc779867187a2003c3384ef3801e19ba778c3d101c61792777c25304dd3bb622e818a9dd710740c54a938b8a09b45498aa49dd3011c1368b049dcf0d0c6244ee58ce6003c7704ee38ce6003c662826b09563b8633783d50cf93b7e35e83d50d293b7631d83d50c993b6e07e80fb13c13b660248047091e121c1474ed784a60b0c1374ed5896a110424782929d470fd402580491d4538366c781fd1c1919ce00786728047027c0114cf3807e33ca5dec1e51779104e2568412933b01844ce4a5594aa3412769c241047e0262768c4ab09ca08e43214ecf896211b427343c986fa050c1e44ecd816a33fa674cce919923412765c3031b8b08b46e24ec985ae0b5404c4ec7830a0faa762cabf141603f45814ec3842a084c11f82049d830f4c66f45098106142275fc3f90646103a21bc4370925110625a84409d770fec0df841097fb2ff42774eb384a23aea15fc06900d60afa2e8c06d1d650f861f085d11d7b05f415d4ebb858a0aaa101c22704053ae6113822d08a90c6e040831a82e705cc0784eb78072103a73fc48f035639fa6c0c0171b013ad60f38c009d670c4400e4a7b9d522a6c4d9810114f53ac605d80e69d5330a44e4810715c530a607d80fd13b93016118820497d30c741a8454f8a9e09825dbca0b17d2079c5db4b8d846a076a138c4a304e12e1616282f4958b2dfc61e82f11801135e6028c2509ae30a24f6cea91589278e25a8ba90925205e16288168dd727b44f18b8d17090ed637583b49753095c75842e98092023c17449ed93da2ea2758c25900393abe11b81da9d5b2f8461f82a7168527b60f481e313d93aae16282c710353aa658680fd14253a2e745870707b21bea753c7091d4b0f443824ba997522e344fd45cb84be0c4a062c5570b95030e06180c509253a8e22384ad08810a2e12c828a9d430944127881c9d3f376c6864cbd83a232f274ec23d1c61386e162899e931707444c542e9808e023417482889c33)))) (q (q (ReplayFast.packedGroup 6 0xa6406c4a95847a34ea549c4ab0b5d15e62bc84e89523336c1374a8f85a215e47294a8d875a2a92544c2c51a052a1e0078cc505ce19f2541c42d07dd15e618283030c8e139a155c5c90aba163c74b82aa877f0c6419b432f86aa0f9c1cd832f0af20efa540c4b109d122d616182c9116929f60fe87371ae503060608146821f03540878e851bb929d618c833a90473aac41149d588b20d9c6fe49d193a229d44ea81e5169929d60f481e313a527465a389d103ce2d12538c2b5034128b65ec8ba703ca28b2063cd971b520b3c0638dd1052529560c080d514a90a9e6048bdd054e2cea0f9c1f30d31298600c800901bd293e03683651b85250e4a183d512cd27067628a4f14ea042c4e04a4f820a03fc4d64a4d9d5e1152515cb27145603f456c49d7895e05cc14640b7816e32522eec5dd13ad05061be8140949707f422c4a49807611dc1b384589487020c0ec4a41834e36ca51bc36f146d091e1138246947f10c467b833c947b0fdc20a4a35816a28d251cc0b7146b0d841bb40a1816e028221bc433086d02861168cfe807b0284086803c9467002402a4a31836e08120e9c51f0ad2074a517ccab01d128761d181d2848f081c123417982f203da50ac1a71b61280e63a8492940308dc1b5847288530c4c6d743e382e20da41f144238852108a452cc450686287a2efc5df1465187e30f88a5058621aa40fc61f058e0b1440f49d796ca275c0828adc90e712fc4344827904e0b2443949f7820a042c0868a7093d72e645dd81e5141d231673f81c4903b0b14163881c91372aec4db81e71565205e16388168beb226c42982c3118917be2578e8c82c7058c2f745838bea160a4efc4ad09952766036806b1bfd272e5178a80936b29245958151151d238674a86b290ef054452545e9948617a2034c06b00d2356a414c249041d1cfe00d801904bd19561fa86548e6f0fdc00c81fd1b1e3554373c36706a11b86035806d1aa91af619289b48347084c055c0ab00e9047608e828c833f067c0d182608b17127467245798af2162a35dc1fd1b511a8e7458ea70e211a6625a82928d2b0ff422a467197762c1c1368c0882d705ac69b466b85a23a0c321866b0a490ade15b856308a119ae7658e568ccf0ff423184548cc709446a6465b8506124a32ac1af08891936061801c8367124c22281b30c99193e0038c928c9b08d414181d88c97118c28e4649815a0652209c52508263722323c36d1b8918fe2318dc889eb0b2424e863309ea343231dc36d06ca35e231bc1771d7918d62588463087918ce0e88eee8c5f18bc50189ea8c5f18bc0f381e5172918be5c581e9176518ae0f189f88c47372469e852484a70b2412982a88bc7127425e45b783fa0af415c80cd0b6d177e31185df0bc5188e0a985e28c43054c0a68a3c8c3f238443b82c910510a1e0d382871b6d185601d847306da13a22fec233040917de25381d11dad0d761ae833c8beb38b46f845f18be205440a68a4e8be329040a98b308bd317a451a45e58bca28c223ac4751aa611da2f7ca39151a053c54d45ed950e053c54a45e9952e053c54445e59506053c54845e3949a053451f45df82a22cba2eecbd7021a040458145db8bb604340808afa8bb717744df40538bb6043402945dd820628022edc9e9020626ea13fc1df03b609fc0d945d9802e037a00ac015064d175e06180de8ba3328c6be41ff836e07fa2e5c3651bf9170625c844e8aef00142bb457d82f603d20e4c039003a0c8c0e4457780320c9a28dc01b0032172a28bc0b100b51456015840f038d144661d8c38845f0fd468441af835e08bc0ec40ef8a5600ac04180548197066c0ef80cb012603ba27dc4ad03be024c07a4173818e05ca242c0f501e602046b44471933e08f4717441b8836061c0c286c288371b840c1873687e70fcc46c86e703061cfa1f9c3f30ee6060438843f3830e061436643ef846e077a1d3c3d107d5072601c81c887430d941a84349869212ea1bfc0390ba10cfe1e78e6d05e909ae20e8c1a833706cc0ee418b83620cfc740801b04fe07720c4c169073a3ac2095c3551c0d04961fb845481cf0a5470540d98782325a04ec17f05fe399c1f5400b80163bca029c10115d9002e0728ee30ce6012c023800b01b2014c1358c97079e13a404e85e3001e039c07185de81cf0124023804513922bc458c8d6f03ce2bea029c6730016049407380e300a617ba092c3ad075e17ba073c0d9001609a402382a1160503661e1826b0ce219ca029c00b0ce62a942dd859d1de20fa2012c2c11ccd002e048808d07ba0394339802507a2002c6f9863e8017014c339800b0306061c2fe400b804a01fc046819b00a6012c022800b000203641d189d901fa037c54b40d9804a01fc046819b01ca014c06c804715ba0a8c2648ae681b319cc1d7808d00fe049406c861f1be6188c0cd818701cd049677181251ca637cc31b41258ce60ebc046807f008e011400580010336037c53d40e78096011c09540d98ce60ebc1d38ee3011a01fc0258047008a0364073819b1d520494333818702572b8c1d18b70824b126c2f440e7808e01146f984e90c960bf424d8ea90bd1036600786430582036432e8ce10c7103661288673011a01fc023804505de3a1c0cd857680a719cc01283d10bc9009600780e50ce6023403f8047008a09ac07385ef0bae) (ReplayFast.packedGroup 6 0x294a074c7630eb20f643b940c1936a054c0a68a3a80f3397c409880680ef2dec53584fd15a100fe01581a7191a020c0428dcf007e28fc64f8514807f011401581a71486323403e80831b9e12d401f8433085a071c5018ebf175100fe0d3802b148632340418dcf19fa02c44b08d49008a0b2c2138077142a01e4076803f096a106407c8269013603045708b6d14a62df41cf830d0682017c1ab8a1d022e26745bc8167166a06cc07481a0818303e4134809b010a020407783dd01820e6c1aa88f50d220d041258b1081df09a41f383dd01832c6c6348a69073e0d5c02f824a807f00ac646807901620214040896116de00fc1f380c0807f00ac64680b118aa0214040803f06b203061ee8c50807f00ac64680831b9e33f40d38a43059601e407680b1162625845b7815d1a92298c02f803f00ee109c25a80f904d2026c6a5824b0a0e33cc326853701762cf40c68ac905e2049c06040ed875200ac0d38a4319fa323450a807d01d901e603c80ef0056323467e81a7148609a405889611a92298c6278b6f025213f4564407981de00ac6a481a7148633f464682690162258410c807902662ddc53384fd159d01e60158c8d1a9202c452e802b191a020c6e78cfd034e290c1658961013602c413484b5084e01dc077821901f2017c03c8a9916fa02ec1ab8cf302c205a40b38b3503a62de203cc05f19fa258407c81a70056290c1348c8d0162026c6a4821b06ae01e210dc15d19e602ec55e4219809a049c0948af283a706cc53881a11c760f92077c02b191a33f40e9813301de02c458041d381de00ac64680b1163103be67e804d01de04845794077805633f40d38a4304d2352c4b08d4900ee074c10d8283050e0484619821917ed086e112821b14ca316c5ba84fd02522b32112cbf716b2296c0948ab683a7352c03b802b191a020c6e78045034e290c165842708de12d40588d49075203a458581d318aa089410d8bec85072c5c10d8af683a7069c0158a43191a020c6e784b512c233f4143853f05060c7409c40e980fa09545014077805632340418dcf19fa069c52182cb04d202c44b08d49145e074c03b807998ca2df4536812909fa2b4a03bc07900ee03e4134839f01d2147c2b48e071b62312a0e9ca2f005632340418dcf19fa069c52182cb00ee106407c82690162352c10d8a59073e074c1a08a4117e52966517802b19fa069c52182691a9625846a48a590056323403e81a7008a020c6e78a430596109c25a8afe94b3086c1128a5916ae2fc427e812915692bfe63a81b2945f28bc10d802b191a02c46a58af9043608940158c8d0162352c1438bee945f352c5178aff01de2faa517c219145e0a1c0778c0a945f00ac64680b1163d030606081b283a7074c0744a1d82d20e8c5178a1c82cf05740b38b6a8c9b018467d431d80da124c18e864c968f0d945f44b0b88a62c2a060cc8101812d160a18e92874b126c1d2439d873e0e745fc4b4196820e8c1ce8c32968330d41cf8c3c866312341cc411780860d5c19840ed808a045c0768e0300392c2e34782108a2b00ac0e383f50a292ade27e8ab68597069c16581c685e32c2c1cf82f117e92c2e585839f1861074e1ab81d284fb00ac0e340ef823e09f40774b319ada025c6b0436794960d9c6c74b2f8062071a595c40503f6115258ac1fd042114ee035853a856705d41598db49027204c1ec8800930f378c4c348fb87a60f4447d4b099bb612ea573c2d105712a7e54f8b7a9487290c646464d808a00a43264a9f87ce318a135cc2d04d62eea323c4e70c8e13a2377c3b5120e0ebc377499f83fa049218ac315133d23e61da870311f20ee44a84a9187360e74584443d8916123c21e4a77877e1112518ca9105e917de1618d6b0bed26be0bb81489343060c06a8d05132f3a1408ac3b90229263e6f38c769103205c4404961815a33e200ac0030029257e16288f6929f26bc0828a7691ff040c4d048f785ea345c68640118022037a408c4b9053d1f7e54f8edb15cd1c964088725030a1f7a429c14d17091626245849114611566064817889ef0b2466f425999123904247845304b10e9624e849710a509662ac83c104b20e941d484f711ee253a27bc32909360df427b88ff132113de1be849b07a216221d2c3a90652257c4c7899706fa0f4425084f7074923de47b8d1912c123fe1ec85888ab30cdc1b4833b1c8237d46448e410ab22cac47f4559991239042ac89691b3e25922acc3c1162a32247208b2b12fa38742ac4b2b891e114a58ace411912123c2298d3904b30cdc1b4833b1c8237d206ec0db01ba0072063c259018d28761aa8a1c960b12846e544fb895e13ea315c1e90c5528060498b04887310e4500463587fa18d20c4c0ff031104ae1cd812a87c30d941f04b0585aa39ea47ec0ff185123ce479890307aa23f250cc1c50afe071a50bc0a91afd138e24484e2914b286445283450682285a50ccc4f18860d1c50c4b03890e123c53a4af39416344460f4af1846a077a576c3bb13fe33aa09ac18502692b961ea8e3495c70f540ea4adf87822e42319c4a70c652a966878aa495b32dec2648b6283ab06142c141b983aa06e226ec4a1058a170c71684dc9597117c1734abb888e3172559c1ad081235f2558c4631af12a761fe840104092a6e22c8453046611da0fac06303e9043e071810e952f)) (q (ReplayFast.packedGroup 6 0x4f247cc13d060923d65e28343179123ce04180930329234e19b88a4916b0c6465283be8b07160c47988fb121101160228bc6910330547088a088e0722041dc83ab0e05220638783b312a121de50483451829218e1b788a490a7355c6e08dc8906b20d4608484f845a11ca41aca0b0686305a415cb97141207945da48219d12045240fc9e1166e277240bcad916ed204e44183d1110d1cb675988531a090e9e1d3882b0e5a218c427818504362162408c06b00ce37521d3c8bd093a12f42dd859d0ea6249c48a8185075a0e9c48f48078376162a3f0ca1704291bbe24585fd02a2139a349cd491aee08522acc21318fa085215bc1d10fc10ac63778d310d26234a0a8c2b102a10a161428558856b0ad415b473b93aa1152379c29713ad1bbe39d86c7030e1dba219c48908651ac607e8b2282f30edc1de86f2827b04f435881788ddb0b4454046b58936127442546b1827e02fc09e464799de191a310c4910c6d187e40f861e8bcb17943108877165919e624c86788d5f250c1e98ac68cfb09740a3467b8106065233cc49b093a2132328c651041902a60548210884305dc21046779c0235642724675824a3554233835083b737440ed467387ea384c1878e428cdf0c8c3374229810635fa0edc1db04520832337c3f5064a18e2335cdd11499197604180748b0b0c6c2c246518b8e0842326ccfd1c0a105a0ccc085012a06621ddc3bb075a1bfa012cec7004a3362323c98712c907ce12a82cf1b2e36a45b481f28c7308c4178462b960204045044627841a2cbc1084497892e0f4c65f417d82fa0262311cdf306da1472300c255059e2e6c6cb45db859e0c122e2cd011b56170a149c173052516be236846b0131163614384928b130a8461342ab85923b041e981430555160e47983d307b223d22bcc3d30b0515a62b488210ad222d4436456991020b0c40b88348a7f08646bc453b8422328c597453796d20a4a28fc5c701520c1a10dc3ad0435055e0ab83cc821f060c1d7810e8a2b0b4c25982950745141e30a84e689fb12c40b344e3847a295225fc4b108c613b220fc2ff083d02e605c82ca88f31a0c165446f89d21bb427344518e7e0efa219c48d092229da214c2d11ca639e427344218ac6051c12e84508003000429d41678002059a20fc0010c8d037600080dc87cf000433543a3800215e21bfc001149d0d5e0008428863b00041bf40a180020282178c00113c50bae0008d9285d3000431141c98002072216fc0011da50b2e0008ec8851f0004766428780022ea2141c0011cb109b60008d828133000404c401d80020072118c00118e908960c28ae884370f445524219991211120e9c18101aa385a073c44d082103960c283f0813b0004694408d88c6110a024c1991449011e16f846909cd003e37788f88017118c6fa4001801600040078ee30b5d01161a18bc2801f331410c8ef3000219cc1d68e63001e011431c86b501ce0b0433e8ee10b8901163398a8d0b7616742d9854d001e0eb43588ee301ca01146ee899b01a206ec04683911c7e32ca022c049008a011c4cd81bb13d60e4471f4047800201240238045027a02745db4091974a289c0f28bd2811b0004048808d008e011409b82fd1c3d067655489ab03ca2a8a047c9c904da284a03fc9bd03c626ea029c9d10bb60434081805303c626f2025c1e515dd003623984e48003002c0ce807f0532003c32e804b0092011c33a8001096a0fd4222845d011e0b0434c82550ca20b14006867c811f2a1c006c1d3198100060ce807f05323314000844d001e19d40dd865d0092011c022862b0822392c24784870cee0a4c24c8e328003067403f86b1053233140078001001a089411886771b8e12642d985b90a9a16041308d010902093432886af0506023c0e18287083e086c210428788ba267c33c421b801e1abc33e8677198a0244023841d04362a1c16082b90cde07f46a083a31651023e048808f009601240228b9d171613e420e847914590a0e00786748463003c25a8e150ce9089632e819d00fe1ac414c8cc5001e113411e84b5044a09842a985bd1d3612f2112c049008e093423f8bfc80ff003c112867b0c72023c03f8049008a08c414182490c5d0a0e00786390d62093c32e8001001a06ec0e38dbf1d46152c33b8555094e074465e826f0cfa0b0473786428463003c337819d0992003c32e808f00fe012c0248047049208f433a8ea3046219da125cb41161d08ce1d68aa4846307445778bab073e2eba112c8110339086e20e89b0843303e4005419d8cba1ac40ce821b198a003c33982311c4a2e0c11282190c7108c6007804b008e011409e83a90c0219bc0c28aa515ba0e8c5b042258092011c14482c10b19086625f85bd0aea266c17c81bb0476086210dc2250436011c02484e31db237dc1748c970782398a112c00f0c4e197410d84af008e0124147824d05120b04047807f008a092410c823d037627ec57a81010a9d086e6c3808f011a0894175865d00fe092410d8cce844b325c1e0800a84370b1c11e8be28433012402286ea83a7012c02483fd0367118c5cf41a183d227d20c6cb411619059e1688e5b151d05865118ee718a505762298459046607fa0a8c2310b1105362318412825332246cf4117895e2b7a077c3fb034e1042060c0c1139503b60768151029e2a62076ca37029a) (q (ReplayFast.packedGroup 6 0x188c1708507109e19ec184461584aa0b3c3798d968c23003c1e18c608bb70c9c1cc411d84aa0b3c08e85da8b6f09546c6456384aa14f472a82dd0a0d06de0db81a28a7b095416e8d8c82c316740b04441953a1a3c2204139827204ea29cc36906d613aa284c01b14a108e60e2823889db30dc20e8bbe8943199c0d78634892f0f543ab42f783fa0bda232c04d0e9e248c11c88bb030a244410d891a888b1d6c5448732886f16cc2de854d0aba15d4396440387fa0bc2200c45d0a7d06d60da86ee837310040dc434f88060d3a1d1c4a115c90d2e6f9851d09660b4c35d80691b5209546cb851503ee158c30a8437052508e611c81db83b601341a5892311121d3c48d81431b0a24421a5c2d1125a0d260fe85b70a710ad66f9851d096636a415a8d96847308e402689308473013411c8d0d0b66163c491874f1112246c6938910847308e40ed432994960d9c1a84239809a248c4968cef134608e44d84321852a176a176c08305da0c1a11cc2c108ba38320edc04d0f5501ae11c830680cf1cfc6cd404d80d600940ed806707ea105402686bd06460c82175c32308ca19ba000ccb100010a4e12a8293057503960728768804b1d7c3f2875f0982013417584b300d616f42ba85bb0b3a249c45e80250ea50bae3af87e50ebe24ec4938497123d08a62298b4709d908166f9862305c20f72101c8f3060d07ce6d48d971ba20e8a073ce5106922422035c0e70652013410283f503e6090420a8d7f042601ac1fa8415096a1af4191834b1d860e2c0db41f3840a0fd40738329009a12e40f982030372374c114420581ce0ca402684b903b6090411f8c83089a35fc19284111d76084c243820500d6031c17543a396d20a22073c04d01ce0fd419481db041a085420a8de11afe00cc191834b0d1e0e8c6588df2874712d40428509066e11121a5c1f90c7108a63378c828373095c0dc40e78652013425c81db041a039c11441db86521eba073c0e703b50a2e1458d2f0511039e24380e6845311346418ebb0451076e6d481f9059e09540ed853686930ec44a94329947a0c8c370804d064a0fdc3af832187160bc20d9c2d309660e8a055c0af04290136055882f0156184425c8c83064a068c0d7804d093a12f42d9855d049e12e46418325034607c43f283f709f207f4226809d03660c841db887904a623c2190c3290e9902ae30884b919060c940d181af06420dbc02684c10b6616e42dd854d0a7a16741a4883b105a1c9c42081fd1032263c0558d008693184425c8c83064a068c0d7804d049e13042d9855d0972320c19281a303e20d243a088ed03fa21e4157814311c90d2626085b30a9a36fc2dc853d0972320c190836f069607941c88bcc81570fc41a5815303d2079452b80ab17590ca60f881fd110e0abc0a18918809b1f340b686110972320c19281a3035e0c841b7849d097a16e429e85b30aba1f8c1a4834b065201345d1844d080e07c43fc81fd03661f5412987fc8c231ebc27c87a9097211343d787850f4a1e844f7849d0c221eca3f2ccd511d905b60b683b70fc920060c7819113f91cee0fe873a88cb07ec5958d5508ca0d422b4c5f50ad20cb430f47e79a9235dc107416d90020ec43f3413f827e04ec0b680f6827335d405681388ebf13e425c844c8b230d3422e8d9e8a6f14dc15d42299d8608a410242799ba209e20b0c3af0b2102264b1875f11320aac428407d82c223a2033c06b00ce01f4044882885c312cc04982e10a0d2816231812493fb1b8404c48d391a623a21b0c36106be13aa4f8c14513e2078c4fe453f87fa14fa4fdc3f70962118c29f409988d2119c04c421987fa12c423189fb04322ac2501c2d51d9d27ee2318695835e1a524f9c185076e0fc21b2c4b108c62ac400584e706ca0b5c1ee49ef88c6278c4da8c0c93c7027422749d583ba26d407748d7889a13e205cc0b9060d219e5008dbc8b570fa42d5847c904f3b4423945f189660a3469784e8862319d41888d548bdb17c42f68a36902729e459243a18742139239ec57d09d105d60a4817502ee13a2387c81311090d3e1a786e588ce114a2e5c3510b9627ba006c3dd00190ce6433881d104d061e46b8339030e1dc219cc6e511ae1cf218bc3170672114a22dcb0308b5078604b81e08d971c3c3654101820227544db48a1987230bc1a08c3090e3025c68d48679142236416188669047020c04284768beb17d441182c91d5621c2357c6af13c5012604280950091068e0d1820c91af060c0c088d68e1f1c3c0c286e48dbb0eac36e49ef88ce13aa4f5cd2512e927a60718b268d5f1abc4bd83d112b9278e357898c933f0d9427242ed81020bb23efc99f17991ac656b86b114511b3616486cc8bcb17944cc41018fbe041c0808a7e93c337f454d49a7934e078c4d4427f98c631241a38a22846b08d413f49d786d613924eacedb1399179606081e50bc9272e1ed86a318c121de43b8c1e88b7322422d49c9991237046cf49b5835e2a0c092470380720c9a007c00f076a1c0a41aca05106926ae4f8834113dd116e6e0845a933f27cc1a38bc2933b002419d49879492115204ecc890856367a036c45508ae01b404e49439a2636dc18341a18342301c4f481e7172506865d781a11711150e5d28c0103d2289a04fc09f0a8523ee4f98345178d23d647a89f4808b01144f9413d85fe) (ReplayFast.packedGroup 6 0x1d443a78c8f192e24dc267848901a20e6441b874f090e323c64b87ad126627841b389250252222a41bc74f191e244a3a7c74f0f3f323c6708a1c8e9f323c670883f19c21c9c333c83b106e199c4164727992e338442246e383ce23a2339c3830702216c02641e7876e079a2f8c2950be100062598e3d05ba38ec6c581770002139a0f3cd9d11d106761e8876c820b08f4371407f833a041433980ff00fd06760ce89a703d2079c5504673820a2ec230ac42b1aa237222e6c23d0f3d0ba61748d1f0141064e08581928207040c5ae8afb01f62ae227bc9d100962852155cb4b16a6078c5af40c5849e335c1638e3103c60312152ca1f0522289a129cd01110d04a612986730251094e47483d507560fa42cc858f1a4e246a094c4f70556094c45583ab0b5204a445e425385560a9426a8abb04a513de2cd83d511de0eac1f485990b1e349c49042ab89ee0aac4e244f78ea2199c3a042ab87aa050c6938db90b1e117c2cc89e311d5094e2e683d505561c9c27b85c90aba163c12988c30e9e07c41a68d550ea50aae2e68143055636e422e845f107e21043a784ad0c2917361ea8839110a13dc2e6859d11ca278e1d583e8938b247447286678756199a1b8c3f708aa19ec41183708e9f1d3c48d8931107a0aac44445ad849e16b46ee45b589960a8c269447f998e16d4130847f097926be192844a81bf00dc53080df1bf6101c061462182f604dc6ba8621073103be54180ee9317033471448d58a0a284a2e5c0c913cd108621089ae813f017c04f4229891208a21a9c5cb06a51cde4f1844c84f309d413c415581aa0552376c25514f908de11784471d7e08da339c185137d16be430898d058e235218ec3f714961cdc18e456393162192294c4ab0ac5129625289c483ff118c258852903fd104e1fa8413088e03bc339840e89fb0dfc55840c785a2396c25884e70dda118c66581770b5e13f412a80c71cd60a4a513cabd09922b3a512cd710c160c2a403c8070099277e2238e8f0782277a470c8e11c1d28760e883e1142f144c5788302942339cc66149d786d2275a4fecc9705fa190a4fbc44713bd27c60dd846483670a5c0d945039a42140c18349eb8026000c6f081c293cf09dc07949e59d6e10420a7cb3b029e2d9a29bc2550a6d1cf624d8b088c770fe420a44ff98fe34b427f45918e361f0c0c2879c8a93140c39e41ff88c6280c00584b103fd0f1e1ec837d1c8e16441e3443383a20f820ffca050c76152421981fe91f733f44fe4649858a0b9a0b7c16f0c911f1e3e38827838a119239fc1df096237e239dce010e7e3a0220eca9f18cd06265e88c6b083a314a05dc189195604aa038c0bb00e10f861b78bb481df03bc734412988ba04a21b8ceb90ca10ad61b883e108ad056606a8ddf03060562125cc39056a2842025c04b03410636125818c8b370f542cd45a987aa16a4582417d86be05f235dc33b06ba00640798b188bb30ebc637432183060fc215fc0070bb10ad61a28c3083e723ec5e6414f829e297a063c191064101ce1678d970d76195412a82bf056a051c63c80050032100c063848703e601cc39d41f3859e365c35d8655028e095415f8c79000a006420180c7090e07cc14a82b5060e32b439dc351153519566998a468c2b04946cf8c890ca914ae24d88e2823b12bc30a8297023a338221dc4ad104d09be1fb873b14790316251826f018a337a11bc3f5088e12b4721852b012e08dc19b843a93b70d2428349bf9dfa2a224ddc0d5030633a24dcc29b11e6141a4d2c39d1a0125e611e8dea92b3104c4744129825210ea396c5750aa61584396485b838206fc00e42a3853a12bc15144dd87aa1372121c213042a089c121464792f2074442d439b8736191c4ac45c585a20d2226cc23d0b890abe1e9814309b217242ae858f1d2e0aba228c451066d23fe3278db285c7020c04082e28d9f10ac6e0439d837601321cdc64713d505160a28c0082e308f43674145873a2bf41cd8af68097012c0a2817103c627c41cf89bc82e327941cf89ba828b05140f481e713cd042e0b781710c8504160858bbd020a29ca47eca7b13ee23fc47e8109137123fe4fb88ff1349040e0818af88cef2e9460081e317a5040e0818b5a86330c6433b404b93b60e7c575804b137d092e548824a942b106c37d405380a6068245ac3831169176e0798e77000a00642ed4799847a1e624f6c3bf11492736231853e9387025c69a494f9962325244dc9ed129e042c07f89c28d63226c35880ff02162732509c1af0a26083a505c3990912132a4fec0270156016a4f7c2310731276e4f88b8e93472bc41f7852481fb2a644ed80fd15c1263e19e833b010a28ca4c3cd571b821392493c4b305a60a2c6f94909996e0c2a286c36d0a19209e22384cc837307e40dc45ed904e3722076c0ed166a03b45228a8a8bd32e34757852482c717b40b183410bd1156651e85588fc337445c682b88b0f161c3f0430986120c1224bc3d3092d20a60e08325190501de03b8b1c8e9b0fec0df84148de7123435e82308ddf298470140a9815219422cdc3ad0b3506de65181b68cf70fdc4c3466b869a230231ac3d30c69199e1ea86348c732c0c676840e8c6b0fa46d38b32834f069c335418183021d620acccc902b117c616781f383e612d430043099a6e0c0a12bc01704ae17c2170c51d05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a41ea819c8097024c67082650096014c1548163053605f467683970182176c6d284c507bd030604782650536338403f80e10d461ba408a83ab0e1a0cb40e88bca81273384132804b00a60aa40b1829b02fa12b4265836f07be037c03f86a3174228840f28bce80a7144c68989f70c9d012e154816304ca0a6c0be8ce10342012c0d7818b098a014c4fb80df0c9e076404188f31afe23f410786d280a73384132808f00a60a6c0cd81df15e204241c78083012623cc0c6814911fa35fc35186df028a040c4cc81e90181062e132829b19c2132c72484ad046a080c0ef4053831612b421884ca80970aa4132829b011e338402580528343099414d8ce10a05012e6908cad193e012a029c265055218bc26281a10536023c670831907be012c0298ced13ee1c2a1efce770232172c2ed8367880e124a18cc3ab075e1ba2154c2650536381213dc7c30da6060c38d416382fa023c132829b19c21acc25586431b92394c2a482fb150609ec0258e0504ca0a6c359817d0c860bec0478ce1095615246e48a831ca609ec025802702ea27f410a804b004e0a441cc848d082a23a40b1871a84f7275c215873a82fb099414d8ce119420f6c6b184cb02fa0c644d18a8308621cfc0ec89590716001c4a78059114905f665084cb04ca0a6c65883df1ac60f6c670857d0b7e05f417d85250d063594123827b0b3e23f437a427b899627dc20681bf0382141c4f78a610ce905f6132829b0b7e171c0dd83df19c215f4710830713d60b040be82cb04f60da447e86d70dbe0944680854b0ab60aa40f88211038a103445286e88633099414d8cb107be0f6c6508ce10afa0d9c341805b06310d9e132829b19620f7c341842700360024530836713dd109e650826519620f6c17d85251aca3a4418d8e831ac60a6c21382bf1166357c1cb88d313ee276c2ac442787b6099417d8e9106363a0c14d8cb107be0d9c1cc848d082a016c469436784ca32c41ed82fb1d2205dc14d8ce10afa38146bf807f0bca1b020c5c1df012e062a1aec08f04ca0a6c36b87f3075e0c044fe80790a850c8656a8b2101f62dfa096c08f04ca0a6c36b87f3075e338418088f313fa34fc09680791c1219da07fc71b0da603fc3c64319811e0c1c02589d7059503860478265053633840d0830101221a8c357858311fa0cb402880e10d76286a152c4ab0631092e04782650536338418088f3195a076419b804a822b04541d986dc822b1ba41d7883081ff043c3e140cb87720c82047c08f019612b426588e3088e099414d8ce10dfa1d6c42580d51bbe154427981151295023e04780cb095a132c471826505361b5c02886d711c60dbc3f983b90549023e13287210536034407f8ce104ca0a6c06584ad0996111c06886d70bb6238c02887cf04961bfc47e82fd011e1b64290424b84ca0a6c06584ad099633842168427035e092c73b85cb0925092e068826505361b5c67087cf11fa0bf444d8525100a0b243eb82b9057a35ec33e407f91fa0c0403f41dd83ba077c46a80070cb9042663981b115e20ae2081c6cd0d7d032e132829b19c2238c2e480cb0dae1b6c25381d1021216b4081824b131e33b41ae424b99c20994065829b0db6172425386d703a204242d6810311c6092c1b382910a2e2ab2081c2c105361b6c4d18c7303621c1415c81028497099414d80cb19c21b6c08485c903a21bf412589d50e01092e132829b1c0a238c125839713520d14555424b955e1b9c5ea41098b923384132829b01961b6c0e886c301a203fc08481f3867633b4701410986de3384132829b0db6238c0f989a318e606c457887050572092c081c2c90dbd03fe702802700b6145c1cc8081015a31e407640cb91c61724132829b19c20144065810303a2199c02d84850a2e020c05681df179a042407f8ada8ccf0344132829b19c21bfc0ee81df002e03cc33346ff93ea042407f89d31a4226f2290c7f301aa1d62081c7cf01aa1ca2065c8e300a21724132829b19c2040c0658a6106760afc0ee86ff03a21f3c39488490772060c08a89dd0a420c042a6890f03411bfe471836713f21b9e26280de819701444d989b70772131442481d11352077c065866791e623f2081c8e31ae2016c1488cfd090a145c04180ad03be040c55681d103c621241dc8aa68b93238c132829b19c21d7440186ff109a377c06a855109e6253408ac183022901fe03f81a08b4f0ff42158c8908a509fe10b8ced04fd135e10a802b14310d761ae87de86eb311c1a38a2084cb135c1328ce106ea199a26bc265191e338450e872687470c0c10382b886eb1e7c132436791ea26ac1a383451781078619d833d00360782132c4cf090e323c3a8883704ca0dd41b380ad015e0c2a1bac905106a27244c4436799f21052132c37519c2325c64783670e9e1d4441b86e7099e121c245883311c6099416082c9074621f2132cd030b921534132841486eb338464b8c8f06ce1d4441b86e7099e121c2458375109a135c4ad89c9147a20d46a48cf91a22352c60185a7162a1eda26bc2c10592225c1d1c2b906060c14059824708290dd664b8c8f06ce1d4437383a3075616a4160845d183e0dd426b46e792ba263448683ab183e2afc1ae88350052321a1d1c3ab074511663738458906f323c4954751991e0d9c64b83db0d5e0e5c560474f991e1fda1b3c74f191e) (ReplayFast.packedGroup 6 0x314a038c96d07562522011c0230162308a011cd4914be016c6468d750052304c5618121185604ac60d80710a0202ec613812f00462d9a05dc30d01f20d0405d832f160e046c5b3412b991a00246428c228243308c1bb835f184501c607c857b0a3204ac613812100e22c1a081c0e104f902ce1b78c2280270b5c12080130596026422a8457090e267a04bc4b309622bc425984b10912144c39f83ef060e025c64c84ea81432c2444640938fe63a840494065896212cc50b83e10956019405980a10fe6040c41d84330b1626240dd875e8207260c0e8885e814312cc2588a1700ca0c141818103079e13ac2588683031e0284255844d1845040e25984b109560f84059817f1a4205142598d21095612c4243844d0822103c6dd839707220c8c4e0833b06de040a0a2c4490ce2215c10d884a816724d4323856307a202ca032c4b1096612ac50b83e102aa0c140bf830300ca05140a481d10f210556182817f060612c42598a1700ca0514119830502fe0c0c25884b3142e01940a2814907c207443c54149896212ac49a87c504361ef20a2ca170f6e0f840e88786816710cc4284065816612c411f814502aa01940a4895480cb05fc258849502ae2534032837909d60eec40087e482af0f842598495091612f402685b303760e8c2a6815703a21f3a0abcd010866206a0aac4b3028a05fc258815504662154219896682ab05140bf84b1043605540a4898282ab05fc0a2821b0fe61254245804d03760e8c10388871a022c242a587e519a219ac6aa4145895612c449a844d02aa14e40a24155993230aa0a4c4ab096211240a48c2b0a7232620a4c4ab096211240a2cc2b09be09aa032c17f079e0dfc64c836d1b3e1f941bc4061895e134202ec05d00c216cc25e852b00ba01842d984c1076e12f424d869080c318a4030855d0a8e194a030c58f0a9a05140a481bb04c2120c0308065079a186a0a4c46500b9051602e89f10d0a1534031858f04c2120c0308065079a1a8208cc3f50966025c23681d7077e2e7a031c26f0376393453e405f83fa0dc202ec05d00be1864031805f0c3a362429985730449018e2f9805f8c06018c08c805d00be05140a4869d0cca36240c285310a5e14cc663855b0ae6151c32b80010c8205646ee82f50bce034416083c10c863a0c7488cb1193218820a4c05d0cc2018c08c868100c201946c481850a5e14cc6688573067e0f2a0a2c06100ca017c31886250fe618b40c2837d02ad018e340811900ba0184032806302c617fc30b86071b320f4c0a485930bf215d42b0815504aa183c0fe8d8d056a0b040a28cdd0ba5058e02e806100ca017c0b186ab0cda06140ab837d0d35058e030806502c636242978cd11b3219fa0b1c05d0cc1055602e806100c617ec15685fe8233184c02e86690d4a04646c486b682330184032852f19a204620a4c2c700c201946cc8d0b1d81051614c8bda82330f341be869680bb0174344812d028a17840a4806500c205541e583cf1186366402f869b1be60464302415580c2164c29a856102aa151c3028065142217e408e85fa8293007c1d480651c9e18b20a2c68d025a179c3188061028a195c2a3855f0a66055430341458c6204b42f3811d0c82043c303412d8782007a02ec6b70d3a1a441be801f075201740308065079a1fcc2c985610a8e221c08e812d0c8a12ac1f38e5305360f3c25485ea825b1ae408e86450d22007c1d4806107b212a41e085ea8233056431e4011885a3aba001c003002104562ee810282131d5445f81851251040e43b86e881fb204c07e40138006004a07fc53b041903862bf821481bf099c3fc40c18036037a009c0130dc2030206fc40503f602aa060c1c71bad02ae22c845480ab009c0558054812709843f9409192021ba43f5887f120e26ec3a2408f830e1b2a03fc2530fe5012e13087f880770c0c0b7830a803f099414d801f19fa007c132803b0072012c262840d038e06ac0d6838b0925012e00f803b0072351c01d801f09960e5c67084ad0a0a05f426584ad011e18e424386b304ca0a6c670836f04fe1ba42c1804b01ea140c04a8dfd19162a6c2ea832b0bb22412025c26511fa0c04358403b803e099414d803b0996282c243840f0b3d00ee00f82650536131403f84090076030c2d2403b84ca131403f801f0812338414d804b0dde00ec4fb817d073239dc47e88f3195a27f41a88a9b08ee0cac2c18a2a80ff3384132829b011e007c025817d0b3e0e642ed849111fa32b44fe807f077e160c64d87e301aa1d02025c26505361bbc00f817d0dd200ec2cf8a0b00963724105886280ff32b42b389ec8097099414d86e902fa1a8c1b78375139500ee4fb807e803f099414d804b003e00ec53082910dea27dc374807f8676218a01dc399091a105437a401f8096058c132829b02fa023c670803b0732123473b84150126007c03f88fd035e0c0405480fe803f024c047826505363384013801f01fe0e6c10a8c9b0602035419083af0edd00ee132829b052205f4132829b02c6023c670811914c2012c06080df01c2024451e833b06de00ec4528583065627a441640918182023c0be816301be0242070c9f701230e6c47483b30121037e132829b057e33844a140c184ca0a6c15f8a6119c204641254093811e33843f98079075e2c84071871d03062dfc096835c80a7)) (q (ReplayFast.packedGroup 6 0x6840da84b908de0f74182817b054204dc1cb804308de12e40da806b031e0c1415084e903420f740bd813701a2021c273874d00ce1f9442784c11c7216cc0dd854d01bd019e0c78241008601940da806b07ee0d943af81630186091c00e80671aa9010e03584b9090e12c40d6806b031e12c4026840d00e209041238ced0722025c02180b718c5025e18887e4808701ac0c7804d00e2352c11f8d150482091c04b81b505de2f845378c5917aa0634636821d008603e41aa80a109d6069461f8a39083a2e040af809e81430bec09e4071831e01ac0388211009a147c243807109c211543fc806b090e01c427084550fca019402681bb092a0282038c4b900d606d4032804d140233c40cf806b031e019424384b1009a280467881af08a607c40dd8163081e0c7c1ad835106a602141608391191a09fc4718157075a318a032c1b500d6063c25c82d10b8a1f940dc848b096201c40328ae706c20a8402682071c4204c42268c62837301ac1688e5308de10a4658830702ee0af4123804c836b01ac0da8021040906d60c7806b0c960fdc02682d3096612e42378307040e0c440d6c44d081d063e0c7806b009a219c63f86750f5d063e035804d031e0b442738e531cb612e42108cb9199632ec12e81ff039211346b3418f835a01ac0c784b10ebe31fc4338674835f1384259806b097201941838801054106b6035818f0962122c1688cb90ebe360432a8146831f12cc3f2806b073a063a0d5c9ff07d506961808064834313a41b684e682f311940dd854d0fea0306680888880d701ac28e80bd8dc605e2035c0bd0b8201ac2328a3512c21424700870300f901ae03580bd018211cc311836b06de170447484650342352c10b83a902f10306060823908ce11940d0868705bd0686474830705a6079c0bc40c186de08e403580bd0b82020404a84731b8211940608cf9034a071a035c22d00d505e623281bb0341031e4f8858a817b170405e84a1125902f625885c111d212e417782d31be6147432583cf0356031c0ba81ad08721a6414481b5052a05e405e41ad89621704063817511d206ac0b785bb0b3a37cc1e7864b05a6280c1778ed50d1e06b414a8c1b00460a9c5078887068a0fa2063c34b018d06b64748179079e12c425c8175088202f61e18269187e2c8c5a18ead17c202f444386df043e2bb429641ab9be6188c65741a5807201f20d0c7f5133620f20cfc9b5089a12c44e6419d8e5e1d2439e871e831f1fe44cd878e831b12e42c441699b7e340440c40e9831a244c2768c4080a7014c07484970ec101760b4805c825f063c1e8812e831f244c3eb86330f9d061e0dd822e82330adc3e540418fca318a01ec3230c7500860ce83f5096a0954249802100d2010437940218f5e0dbc25a819d07ea013408c825509260e046ec8021015606a4696866f13ca00ac04e8385114a00f208cc255030e04641008e3a808306fc0dc403d8b060f6c63040218fca1b840ce83f5096a09542498673031e01340dd807306f610640b785bd0aea16e427885450b6615342d88269033e238c73a8795093607bc0f582f91a0e099c0d28021007a088c0e58040833f1f941d8879903d60734200847c833b063c026819d02de16cc2a681bb1a021e4a0cec18f02de16cc2a683f5009a06ec680819d096a06fc3798e4d09250676370865883371fcc72f83e8831f1fcc0b6816f0b7616741f487f31cbe0fd402684b502de16ec2ce87f302da1dfc0df83e9079e1fe434189cd097e1bcc32d418b99fa381420a418788c60fd412a82dd045236b20bec7f90fde1fc41e387fc82df12f424c849b122605bc25e849b122105be26087e502de118c6cf8a0513b20ea425e849b092a01340d488e3139a3224337803f10c505be68680e70981058e0e0804c82b70e4400f405d80ba33d20accc0f081a2e5a0abc7f30cc6221a0aac8c5057105261e983d9109105166a484d6825f1f4440586330fb104860e8823d1755013e14b82d3009d02ee62e864b089501ee2d9854d012501c62458ae7140212c4168847309d618dc542404f895613a412b85e90515009648189750176260403884c10b6615340128145037636fc4074025817626040978025101e217405d898100e213042d9854d0376340444f804f00e625fa027c0bb130201c426085b90a8a06ec027870900a204840f7404f8176260403884c10b66153440781bb1a02227c097897b10ba17c4468823d00ba02ec4c08071098216e42a281eb039e07bc02785b30a9a340424c85b1199a16043548b55189a13bc240848302be0b342b2894900f612941ac8ce2825f2174097880f0e12014425a80bb130201c426085b90a8a16cc2a68145037607bc68081ed113e073411e88d1059e0a4a0a2c0bb009a2602097c85d096a106405d8981028a04bc026414591a2203c11e80bb130201c426085bd0aea16e42a285b30a9a2ba4683815f073a07ac680819f04460b342a08040825f06ec05d898100e213042d9854d052a203c6808601113d02ee0a2812f12ea02ec55d8236828b02ec21d8974825f02ec4ba8447025e1ab43e08ebb053a19bc2cb412f8782007c468823d00e225b409a876c817702ec4ba412b9cca056c2b9411b80ce0d4205dc0bb12f62524196897f13920dbc08d4121847a234208dc071189e132460a40bb929225ec196863906de) (q (ReplayFast.packedGroup 6 0x29f4029404b804a1ee42cd87b48023246404b804b00e6004404f800d00a700942cd89448097012c008809f001a009402989f11d3d014e008809f001a0094027c59b1125012e008809f001a02640124011825a025c08e804b004a004438386df0df204a43624011812e012c1ed8047052e004402980511842145c5064011812e011c0088297003e035402883930141012e14b89270096013a008c097023a317414b87230fb21fcc3ff8129004a1474169892704ae0042050c9ad0a2e2af204fc96b101a027c44e876b012e02840128129128d028635388e50a2a268437b409f8f7e025c16785b712f9025e04b892108ca06ec3f8858b107102662cd87fe812f04b4023801f0752026404b86f1008e027c3e8872b0306035441080ca813f038c00f80470752027c391818300a2044c29385a10195027e087874a8133011c3ff8847127e1d5c37c8ddf030603544cb40978fe61d8c42a870701aa377c071855109e6014408840879176031c24e84bd0b7a15d411e872505f1011e3f18047013e025c04380991162047443e825111c604b437488e70e86013c06a8263121a05842a8409f813223a40438097157608bc22383f50b2e197c01c8ebf1c920bc204cc8e9013e025c04380a10132011c43e85290f45028647480470132028443e80471216017c3d140a191d2027e0438597012e23b434182eb0f41026604c81bb012e011c04388e9045e045c37484e30e85026604b8d010a9a15b44738087047a13641128e650dd20a6406c8746812f23a40438237010e238c04c812d012d026602387e90132011c48688e31066241445883d50189026604388e90956104c04c4097812e1ba204cc04711d5025e02387e9106624140878742808f23b404b804711e1025e3d088e9012e1064023805f013e02640508470813321b404c873481430b1443c409f915e11c41628886812f23a402387a10832017c4738087003e0ea43d088e908be127c023841906e21d0404b88e503e20aba04cc12911c5025e31a887a808f025c4558087008e10643d0852910f21f8c04c86e909c61d0204cc117010d011e04b88ab013208f441685f70fc6021c255841900fa0b044768879008e276a04cc0970f2a1e0c04b80870832268c73a824511c207441f084c9175e1df403e82c101322bbc4718853073e048204cc64302f63a4204bc08711d212ac00f841915261ba40278549012e1324326801f0726002c08040978832021c549804f134610cc41640939c361cb42e7408791da23a43d08087012623bc0b785b30a9a00843af81bb1a021bb443c409391de021c1fb86e10efa02443f68021010e23bc0b785b118f61fa44718e710fe502460b184b3009a00840df844d04623afc2c64087905a23bc40387e280fb129c6838cdb19a501ee3bd82250e2901c62d9854d02d101ae2c7871f0faa1fbc1e487f080cf1fe4680888c808700341d3400b8956002c08584288017007c3058a9300d6019c64e80430956002c17089a30d06107c032406b808612ac00582fd1371019e6e48043001617b41b5864305fa056c00f860b146a220447640438956010c6e48df30c8611ac11582fd08f2383c21d80ad016a10b421588e91102146c38186ea80cb388c5f3404b98ba10b428e40439962042c54981948017010c2588a0307fa002c325846309ce0b4403280850096019c2288d4280cf2ac45a3873e8097010c0328191001a012c37b40658016280c27e404b8086192c00687fb122e210c494810f0ea9010e021804b001a24ba025c043003e12ac085804b023a0b4472d81671346139c20f80990992171405681c50c5d012e02180bb009611a408584ab003e010c34183ef083e026414780ad00ca132431784690216119c13681c50a12143c070870304be0a9403e4065808637ba025c0430a4a0bf46f74043808612ac025851d1b3e149473082d10235012e37080430956107c085801f07ee119c234880104da012c03283e705a2132427c89e51a5a0552032c04302161b84255841f100211a4233826d0096119c1fb84ab003e013c1c2811b02b9012e1fb818b0956007c1b786e1042a06cc0d383911ace13244c38881105a10cc475404386de0fdc0068935089a13e420781a712c233b40c484671002010c2e2800d072209fc048404387ee279427f84f8801b0034035818f009a06fc0218065036a12e46a5896119fa004c1b7830b060e3014099819f18c5010e0da87e5008606ec417858b02d9010e03583650ebd004e6a48d4b042100360358067001a063c12081db048e004c16a8d1503820bfc17d804300ca06d40ba8753029e177c20485d7072623e2006c06b009a01ac00683f7036a063c0388de10086019403d811b1aaa08241b780b8801b063c03581bf0376378403382d705aa010c04386f3001a1f941fa84c1092616cc126854d0095021e0c7806b00ce01940df8c05010a194203dc467069e0e84372407180ca019c0c7806b037e01c460280a880e301ec032817f037606d4038806500ce0b040da83650cf212ec2d985b10a9a1554049812f1a021c3a03dc06705fa01ac0c781bf1bc2010c03281b507521f941fb86f309260a1412f80c302760ed2033c04300ce11bc1834071835601ec260406780ce01ac02683a9098216cc2a681b5008613a411d84e708ba0f3c03281bb0b56024a033c04309d2) (ReplayFast.packedGroup 6 0x13e0008003010e000c0b785b30a9a019c027408784aa05bc0a0891480cf01340dd8066809f010c4ca89850b36255a021c043010e2612021c043009e1eba043c0430f5e021c027c021009a06ec027804302de16cc2a68066809f06fc12a87e1009d021e3ba804302de16f42ba8225001a237203ecef9118101e602383e3193a2202038c00b1a89013e25982dd0a6d0106598801f089d00ae452804680470b9407485f50672187c1e885d48007021c0018cfd009e021c001802b017a01046a581bb097235240e18961191a2c5403e802300f20ea4260819f0b7601c42ce819a80f3021c001802b191a01046a48d4b009e070c58a80bd008e258403e807905c612e4011844d081a02c401f89fb0b4e307c45083b706662074073407d89720a7c00682ec8083013c04380031a9600ac05e83a7038632346f080b100f2049c09989ef081a010203cc9611a960c2a027c087017a06fc3d78087035202f41fd801b0155000e00184b9009e0a841b7807d0786307a001c4b9009e0a8404380bd008e20a40df836f016610342268881000601e424883c3073101e621788b5194d000e0df8003196a1bcc653404f809e1f9405e808700f210341b7839118c5013e05e8087012e01e41b78091001a024c25c840d081606ec023804f062e308c10b83a9072a0e1c09884b70926328c12f88c5019a0dc410480ed0339013e02380bd010e01e41b7840d0646013c04c808b0722085a04cc40d0646102c72140938dc20c8c205828314fa34b4055409186de02f404380790972103414f8c22811b0ce40ab408b866e10d41b18d9e80f30dbc048836f017a021c0dd8047001a022c1fc83a5097a16cc2a6840f00f212e422683a5097a16ec2ce85b30a9a0e0404381bb0e6e329c3f2824d04c2066a045c00d06de02f404b80870376011c1d284bd0b66153404681bf013201e419d833707ea022c20786f313de0964653407987b638dc03c80931b7e211204cc68301b9023605e83a5097a16cc2a6836f010e06ec02383db011a1eca04bc087037602f4023832503820dbc048800d074a0f6c3d984bd0b661534046c7af0126359c0468e368127000403c8dbf0291024605e84b9008e0e9c14f8d671102023604e89c8810f013405e407d808e0ef41db86d080df3654439406990d2217c2cd884a80bb162c42f404f81de1a52025c881008d01161918325050d00961dc8046802334342de85750b6231ec2d9855d1d662f7c4af89cf0b8619240b2822101460d640fa40018002004445c4001808a000439187ff11ca0eac0294001800201140258731004a1d5c11e84dc804b0004022804b0e62094447280250ed60edc4f88b54804b0004022804b008a2394012823d009e1b141dc812a809f1d940008731009e05343b4404f8956182400887670bee1cac14c8757130e0cb45f282e91829012e0c2804b004a2394034804f1241014e11e8134809f0614112823d0ae215cc278859d08fa39f41f6404b830a012c029804f1139014e16288f71241012e0c28885137e094416280930a9e06ec4a0822f123901164b287f30022000444388c70ec6011442a804b004a014c38387b9152e1a7c4b5809107ee25a2029c011118e1fcc3b184e3110d012e0228855058a024c21b81d312ce05bc383896b088e17ba022c2c3100e25ac11e807d170e061c4b3400192320044029805d009623244728025010e000447084471346232c0e8879b119a07f4137801308b60dbc18880448097014c02e80250096021c000801100de1064046844b11c1023648f804b010e014c3f88185012e15346df81bb04de1e9a037c06f1012202c0a687f880df061404b854d1b7e06ec037897712de09bc3d6406f80de25c404687ba80df00444ef405d89aa012c04380530022026402e88c90f3601bc02f88cc80df0044223822f0b2e3aec18e88cc80bb093c2518011030a0b1c5a78dcd15c6339c0ea83151462153c069856f0ae215ac1eb81bb0aae31ec13884db08c211ec02e809b03ca0294037809f042608540fb8248813f1eec11787bc8133135400887dd00f23a7204bc56d0b320bd416082c7004a37a432140878096000400887d1104a2154112856d0a9a2164043885680a7012c0008011012e014c3e8882510aa08942b688570a9a021e031878880a7012c04c8011010e014c40387f280a7178c2de85750022014c11287dc80a700440294099812e004402588cf101a25ac112856d0f7e15340318972812f004400083a712f901a61db8a068097000400887230e56012c3b58053900e021a025c0110e72000439587230ed2012c4bc81bb0e3209bc3b2404b8e46004439c80250eca05343b3807d0e320b041a4400180021da4000871904aa29f43b2400180220954000879b119a29f446440018002259400087b904aa29f44b4400180960004012825500a61e9c53e8097058225f412a82b903f20aec5b48069095e14dc1468279045e36b42cb80cf06ad025e0c282f50ad631ec71540538f7625c40348185004a095400885b71b4207f416082d905b6357418a8c79000a0064201896e8097004402580530a7a026404b88cc8133012c029853d12d1025e3f2816f0b761674072405391ca05bc2dd859d00221e6c3dc89f30e31012e02587bb02de012c3b285bd04aa0044464896505ee25c2025c255009629f44b4804b04aa)))) (q (q (ReplayFast.packedGroup 6 0x122c14181b70996097c20680c90d26161c09b402d800600a408b801313ee0774676836f003e00b43598da500420f6c67c8d3f023e208c74c80e9005e06242d7402f80061acc1ed841c805b000c26283668053000c009801f102200a41b78e0500420a741518407008a124a014c01100261bd4001801f032e0e5c702800d11f9004e1b78399005200bc00184cf095e12b42458c9707b606ec00f802d19f20a4409180130102021474c80db03e2051c19e82bb011a000c64b801f0a2217d42b4809b182d00be001802903760e640008011003e168c0158c8900421b3c2628ab308a6174406185d713ee029c08b8d5710a60cf44e18871005e000c00f891501360f4456288bc805f1fcc42088bd12f22642014c003073200a426984cb095a168c049402980060e640088029090e12b425784c5082a00b402b8144805b000c00f802b06760cf40248a608053000c1cc84cf0b4600ac0148ca714e900a60018399099e168c01586cf1912123c20a8453125900460018009003e00b41cc8029006a00bc008821504260cdc1138d34805b0dbc00180390066084c10a8227005a0e5c1928001000a007c01080371a3e270c68e814707ba03b402680430eed013600186430c7e37d40a884228087248c1e98c6101361d6a01bc02d135e008600184cb095a024a008c037001f0dbc015400d80060c9c2bb80f3095e019c13b84ce8007000c00683c3001e0dbc047819716ed003600684d506de0044000807f07b63184034809b00d500461b7800d09aa0044098800100fe0f6c5bc80030121004600684d5017a0002006c02100b9000e010804d00de0004001808900e5000e0018001001a010c05a8143002100360018001009a021c006805f05922d14031400d801a026c0548e4f08ba0302001c00100de021c443807b009e026c0548e4f08ba000c060c34d1af101be006806f010e110c22e806900d602a402e404d86de000402683db017a0a5430840bd809a022e1ed8c20810f021c045844d0c720dbc629809d00d502e61ee81a107b501e61b780b9003e132409680bd0182056c0258c89001601e4000890902d602b2060c01f0722007c26484ad0172012c1828c89084a10c40008385194e0acc056850d115902f600f84c9025a02f40408308817b021405c801f099212b405e8167023a0f940ad804b19120efc000825b131602b205ec0b9003e13242568391010a020402586cf19120cdc228851d00320f940a580bb815a000205cc01f099204b451240b7820a2f9a03ecb3f18ce0f1462f4017802e096c65d81a91a9d01b63ce87c30f921e342c8857880cf0c4c377403d85622742010c06f001a02dc0fe802103f607c404383f700da01f400086f30d7a019c01e84f911ae100c0cf40678376271c0a18066816f003404381251aaa28142338351089a3afa05ac09b18e102b60568c1c81632c0407d8b62815b30841e28b38815702d418d8585025a0652054c09b0b51013603f804307a20132023c343008d02961a2804681470d1c023405180a2011a050c341008d027e1d98046813b0cb4023409b8756011a04cc40d11fd025e2f78516812709fc02340038006229a044c003011102460018108811f000c047408b800624d2043c003125d01fe0018e2680fb000c345407b80062262039c00312a101be00187b080db000c3fd406b8006245a034c0031251019e001875480c7000c3b8405f8006219202ec0031279013e00188a8809b000c4b140438006264a010c003111d00460018778801b24e4001c0110042010c027800300be16cc2a6806308ca06ec008802100060134006847f0ade01744d285530b7a017e0b7867909790176443886f044a1cba026c465037600840018e190b66153468088871122008423281bb000638642d9854d1a02166c4414011817a05bc2d9854d00860044027853d004211940dd80c080230084008804d018e212a026c011004211940dd804d075a0172026c01100de16cc2a68465037600846df806880230044021816f00e605e42d94011817a05bc2d9854d00420134033801100be21d2008c16f004201ac0088437110d00460b785b30a9a008430687331a0206f4008406b8b6231ec22285bb0b3a10dc0c28da31129019e01088a300bf27c4680404d817a05bc2de85750086013c2db82c1009a341c46f404d808602f402785b7058207f40b785bd0aea000c173845d1656189c11d82f31596236a018cd491a96040a010c7f5004200c40b785b118f616cc2c7817c806300840b785b30a9a010c027853d0fea01340dd806b1cba01fa010c0310ffa000c2328505037612e4006829f07c2046411e87f700421f32018c0030086013c26a803100ce017c3ea406780061fdc27a87cc8063135402184650376013c00188150fa6143c01084f504761f6c58a81fd0b8e00c4411806c809f000c02184b900ce00343e3875f037601ec23f856f009d01ee001878100ce00346e385bd0aea01ec3f940678efe11940dd87b31d3e010c033858b0f2601cc3c24067800638642de8575009f1e5c38b82250f5100860e88d231b8d000e001804f1262000c01086b50002010c1fe891107b212f44d885b308ba163c03e404f80860864010c02104aa05bc2d9800302f1008600188270086000c1fe84b5092605bc2d98381065205e2001c0210005010e02780431275) (ReplayFast.packedGroup 5 0x1c1404d87108033027c0128952802f001c0cb4015802600543f986d500a61fca00ac0070026065c0038003116e1b5c3f983af0306014440f8517102d004e001800b87820032004c0510a462ba2003c003003e0e44001801f0782001c0048d71099200ea004c0030002001c03c801f099200241ed836f0096322419e833b012a00640a380ac8013000c00f800700f21324429836f0095001e0018c5d003e0f040048059000e016c04181d919fa035c6b88027042a105c13d82aa8013000c00f8009098e02ca004c003003e31741e08385000200240558cad11e63484038800b1bf200540098016802b322419b807d0032142a004c36f003a000c010801f072613341e08337077e002475f85cb002a0f740bb808100ea03f407686c6802b000c010801f0782133462e83bf0b9611441c980011ca60052010c003003e0e4c0008c5d0782025407a801d13ae0da400ac0fd001e319a009c475087e062400a80131226038c58e401d9892314c0238a22802f2884623804718a10056386871307aa244a007c00f1d4a1c42007c3d9001d004e489886107aa21aa008c17117fd003e1e986fa801b000c00f800f001a16d2007c003001a134c00086b307b6132c25784ad090e122400f802900da103c1b78da50c7200846c08dd919f2072401f811f1046005c011400d8006007c0088197001a27dc1b78013098a00541c5839719da381420380990052124c2e581b111fa003a00ac6ef067600ac2d183310315004e0018011001a0dbc4fb801f099e122424384af03160054009802b048a078403240158006004400684cf090e062c257836f13ee007c0cb8ced081a04541b984fb1a3e1baa008c0030022045c00f836f005a00a41c0838b071a005400e402d802a324200ec01d1a9200c4121401d8006007c0158337012a06646c88136802b000c008801f1022045c00a801300520e5c20681390d26161c1b980eb027d0056246838307020e2c42d841480231ea4008836f0006007c122823d17f6026c3d240118006007c3cb400f8006007c122802c801b1eac0068003003e065c0098381071a003c00881f3066e10c44e188fb007900461b788fb0055003e0098cfd001e12241c6838103e63904218853f125900361c5864f0022071c001802f099e12bc2568577002a0e2c008864f003a0c3c006801f032e068c02a8c730dd6010408a402f871600a2016c003003e065c27b402980060044009801f005a351c2c3800300260e5c0148117005a00cc6bf8d49010200bc09b40338006004c0148117072e00b400f8243042a04dc68f802f8aee03da016c0030052045c0088013003e20441cb8323005a)) (q (ReplayFast.packedGroup 4 0xac00a801c802302e4011400f801e00bc014818080170dbc005400987a20f640044007800e0042001c097000500c60038d1e805f001c50a402d90a6000a014c007083500966e480028047190c00140218532000a00fc4af00050066003829c802b1324001400f800e22da005c00300160f040018c8f183e005400c800f1411006600a800b003e0f840108019172d008600a833d010a33e200fc003147e01840f04019803202bc0f18be6803300544ce8c8c802b30540018c1f014a28240508c97181e35d40038c23181e35dc5f380830896056420681e307c237443f3867b0b99003e0518ced181d002e00680070006005455e800b003e006460a83910002012c0078027032629745b18153000e285404e86c8803f0e440018007001600040078e0f0876007c0258d71016d007e00184ad0d9e185427284e7066a22b2007c00b001e022a00ac003002a007c6f68018803f000c00a829109860e2400c84470862174441540198006002c6ab88530d46308200ac3950522012a005c007001616545b1400b8016282407c810d020e18ac60f8abd072a02fc0258d2f191205cc05d400b81f2002c148805900b62af4002808101e202c2005c0070b29002600380030ee623640058007002a0fcc00c801f01aa002200fc71107e22a542d040198032) (q (ReplayFast.packedGroup 2 0x62003c0210015001600a800a800700341c8836f0016000c00a8393001600740168023066e006c00f83bf04ea10f41c083ff191209cc55885fd0502008400880170062040475f80ff000d000e0058021002a09a401380d70006016c1488059010200140788076804711ac1b4802480330064005401d8016) (ReplayFast.packedGroup 1 0x98001000e00141b78b7b00060f6c6338009001d000e001800a800f002c0038016800b0014006400b8026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19333 : (runProg 6 (evenMask 217) (s19333,get4 s19333 0) p19333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h52 h54 h56 h64 h84 h90 h100 h106 h107 h110 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s19333 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,Z6835,Z1072,Z1072⟩,⟨(R u121 Z2548 121),Z7727,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R u71 Z320 71),(R Z5531 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,Z7054,Z1377,Z1377⟩,(R u57 Z2946 57),(R (R (R Z4527 u38 38) u102 102) u112 112)⟩,⟨⟨Z551,(R (R Z5685 u100 100) u109 109),Z551,Z551⟩,⟨Z1649,(R (R Z7252 u28 28) u40 40),Z1649,Z1649⟩,Z3375,(R (R Z4872 u53 53) u107 107)⟩,⟨⟨Z770,(R Z5837 u109 109),Z770,Z770⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7484 u52 52),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3656,(R (R Z5203 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5431 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),(R Z6875 u40 40),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2635 u52 52),(R (R Z7760 u28 28) u40 40),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4258 u90 90)⟩,⟨⟨(R u7 Z339 7),(R Z5571 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z7082,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u57 Z3030 57),(R (R Z4627 u50 50) u109 109)⟩,⟨⟨Z581,(R (R (R Z5730 u38 38) u102 102) u109 109),Z581,Z581⟩,⟨Z1712,Z7287,Z1712,Z1712⟩,Z3433,(R (R (R Z4943 u78 78) u90 90) u107 107)⟩,⟨⟨(R u1 Z823 1),Z6731,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2204,(R Z7558 u40 40),Z2204,Z2204⟩,Z3764,(R (R (R (R Z5247 u22 22) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5460 u38 38) u53 53) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1222,Z6924,Z1222,Z1222⟩,⟨Z2663,(R Z7796 u52 52),Z2663,Z2663⟩,(R Z4339 u109 109)⟩,⟨⟨(R u65 Z418 65),(R (R Z5618 u107 107) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z7134 u28 28),Z1553,Z1553⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4740 u38 38) u78 78) u102 102)⟩,⟨⟨Z599,(R (R (R Z5790 u50 50) u107 107) u109 109),Z599,Z599⟩,⟨Z1820,Z7392,Z1820,Z1820⟩,Z3501,(R (R (R (R Z4991 u38 38) u78 78) u100 100) u102 102)⟩,⟨⟨Z909,(R Z6754 u28 28),Z909,Z909⟩,⟨(R u106 Z2284 106),Z7605,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3868,(R (R Z5291 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5489 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7011 u40 40),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2834 56),(R Z7843 u40 40),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z4427 u38 38) u102 102)⟩,⟨⟨Z493,Z5646,Z493,Z493⟩,⟨Z1598,(R Z7197 u40 40),Z1598,Z1598⟩,Z3255,(R Z4829 u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R Z5813 u53 53) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2013 71),(R Z7446 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3596,(R (R Z5028 u78 78) u107 107)⟩,⟨⟨Z969,(R Z6791 u52 52),Z969,Z969⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7683 u52 52),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,(R (R Z4007 u38 38) u102 102),(R Z5347 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5391 u50 50) u90 90) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z6843 u28 28) u40 40),Z1108,Z1108⟩,⟨Z2590,(R (R Z7739 u28 28) u52 52),Z2590,Z2590⟩,(R (R Z4092 u78 78) u109 109)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5536 u38 38) u50 50) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,Z7061,Z1388,Z1388⟩,(R u121 Z2956 121),(R (R Z4547 u38 38) u102 102)⟩,⟨⟨Z559,(R (R Z5692 u100 100) u112 112),Z559,Z559⟩,⟨(R Z1657 u128 128),Z7258,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z3384,(R Z4882 u109 109)⟩,⟨⟨Z778,(R (R Z5843 u53 53) u112 112),Z778,Z778⟩,⟨(R u106 Z2166 106),Z7497,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3722,(R (R Z5214 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5438,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R Z6879 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2644,(R Z7765 u28 28),Z2644,Z2644⟩,(R (R (R Z4271 u38 38) u90 90) u102 102)⟩,⟨⟨(R u71 Z362 71),Z5586,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7096,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z3034 57),(R Z4645 u109 109)⟩,⟨⟨Z587,(R (R (R Z5736 u38 38) u102 102) u112 112),Z587,Z587⟩,⟨Z1765,(R Z7292 u52 52),Z1765,Z1765⟩,Z3441,(R (R Z4957 u78 78) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6735,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2242,(R Z7578 u28 28),Z2242,Z2242⟩,Z3830,(R (R (R (R Z5261 u22 22) u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5474 u107 107) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6932,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7810 u40 40) u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4354 u53 53)⟩,⟨⟨(R u65 Z427 65),(R (R Z5626 u50 50) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1566,(R Z7153 u40 40),Z1566,Z1566⟩,Z3117,(R Z4746 u78 78)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5795 u107 107) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1839 u40 40) u52 52),Z7404,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3524,(R (R (R (R Z5003 u38 38) u78 78) u102 102) u107 107)⟩,⟨⟨(R Z915 u90 90),Z6760,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7614,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3882,(R (R Z5302 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5498 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,(R Z7028 u40 40),Z1341,Z1341⟩,⟨Z2866,(R Z7847 u40 40),Z2866,Z2866⟩,Z4463⟩,⟨⟨Z518,(R (R (R (R Z5657 u38 38) u50 50) u100 100) u102 102),Z518,Z518⟩,⟨Z1603,Z7202,Z1603,Z1603⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4838 u38 38) u100 100) u102 102)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5819 u53 53) u109 109) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2021 71),Z7454,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3613,(R (R (R Z5032 u53 53) u78 78) u109 109)⟩,⟨⟨(R u20 Z982 20),Z6802,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7693 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,(R Z4022 u112 112),(R (R Z5358 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5397 u50 50) u90 90) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6851 u40 40),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7744 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,(R Z4114 u78 78)⟩,⟨⟨(R u71 Z329 71),(R (R Z5541 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,Z7069,Z1392,Z1392⟩,(R u121 Z2963 121),(R (R Z4595 u107 107) u112 112)⟩,⟨⟨(R Z570 u28 28),(R (R (R (R Z5719 u38 38) u50 50) u102 102) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1692 65),(R Z7267 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3412,(R Z4888 u112 112)⟩,⟨⟨Z801,(R (R Z5849 u53 53) u112 112),Z801,Z801⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z7517 u40 40),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3737,(R Z5220 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5447 u100 100) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),Z6888,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2649,(R Z7777 u40 40),Z2649,Z2649⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R u71 Z367 71),(R Z5593 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1484,Z7104,Z1484,Z1484⟩,(R u121 Z3055 121),(R Z4654 u112 112)⟩,⟨⟨Z591,(R (R (R Z5742 u38 38) u50 50) u102 102),Z591,Z591⟩,⟨Z1788,Z7299,Z1788,Z1788⟩,Z3454,(R (R Z4971 u78 78) u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z6743 u40 40),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2250,Z7585,Z2250,Z2250⟩,Z3858,(R (R (R Z5266 u22 22) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5479 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u57 Z1242 57),Z6939,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2758,(R Z7824 u40 40),Z2758,Z2758⟩,(R Z4374 u100 100)⟩,⟨⟨Z440,(R Z5631 u109 109),Z440,Z440⟩,⟨Z1583,(R (R Z7165 u40 40) u52 52),Z1583,Z1583⟩,(R Z3121 u122 122),(R (R Z4777 u22 22) u112 112)⟩,⟨⟨Z657,(R (R Z5800 u107 107) u112 112),Z657,Z657⟩,⟨(R (R Z1919 u102 102) u109 109),Z7420,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3569,(R (R (R Z5007 u38 38) u78 78) u102 102)⟩,⟨⟨(R u20 Z926 20),Z6779,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2402,(R (R Z7625 u40 40) u52 52),Z2402,Z2402⟩,(R Z3974 u78 78),(R (R Z5319 u90 90) u109 109)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5512 u107 107),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1364 u28 28),Z7038,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2873 u120 120),(R Z7852 u52 52),(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R (R Z4482 u100 100) u109 109)⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5662 u38 38) u100 100) u102 102),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1614,Z7223,Z1614,Z1614⟩,Z3335,(R (R (R Z4851 u38 38) u102 102) u109 109)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5824 u50 50) u53 53) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7470,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3617,(R (R Z5040 u78 78) u112 112)⟩,⟨⟨Z1023,Z6811,Z1023,Z1023⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7701,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z4046,(R (R (R (R Z5365 u38 38) u90 90) u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5420 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z6864 u40 40),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2613,(R Z7751 u28 28),Z2613,Z2613⟩,(R Z4203 u22 22)⟩,⟨⟨(R u71 Z333 71),(R Z5557 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1430,(R Z7077 u40 40),Z1430,Z1430⟩,(R u57 Z3020 57),(R Z4618 u107 107)⟩,⟨⟨Z575,(R (R (R (R Z5725 u38 38) u102 102) u109 109) u112 112),Z575,Z575⟩,⟨(R u65 Z1700 65),(R Z7283 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3425,(R (R (R Z4929 u22 22) u78 78) u109 109)⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z6713,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z7529 u28 28) u52 52),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3759,(R (R Z5238 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5456 u38 38) u102 102) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),Z6897,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2658,(R Z7787 u40 40),Z2658,Z2658⟩,(R Z4322 u100 100)⟩,⟨⟨Z386,(R (R (R Z5600 u38 38) u102 102) u109 109),Z386,Z386⟩,⟨(R (R Z1495 u94 94) u125 125),Z7124,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z3071,(R Z4671 u112 112)⟩,⟨⟨Z595,(R (R (R Z5748 u38 38) u53 53) u102 102),Z595,Z595⟩,⟨(R Z1814 u100 100),(R (R Z7357 u28 28) u40 40),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3470,(R (R Z4983 u78 78) u109 109)⟩,⟨⟨Z859,Z6749,Z859,Z859⟩,⟨Z2260,(R Z7594 u28 28),Z2260,Z2260⟩,Z3862,(R (R (R Z5285 u22 22) u109 109) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5484 u53 53) u109 109),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u121 Z1277 121),Z6983,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7828 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4408 u53 53)⟩,⟨⟨(R Z462 u42 42),(R Z5637 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1590,Z7171,Z1590,Z1590⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4790 u90 90) u107 107)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5806 u50 50) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1997 7),Z7437,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3579,(R (R (R Z5022 u78 78) u107 107) u112 112)⟩,⟨⟨(R Z964 u84 84),Z6786,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2413,(R Z7632 u52 52),Z2413,Z2413⟩,Z3990,(R (R Z5332 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z5521 u38 38) u100 100) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,(R Z7048 u40 40),Z1372,Z1372⟩,Z2877,(R (R Z4498 u53 53) u100 100)⟩,⟨⟨Z546,(R (R Z5678 u100 100) u107 107),Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7243 u40 40),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3351,(R (R Z4868 u107 107) u109 109)⟩,⟨⟨(R u71 Z748 71),(R Z5830 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R Z7480 u40 40),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,Z3642,(R Z5056 u78 78)⟩,⟨⟨Z1054,(R Z6816 u52 52),Z1054,Z1054⟩,⟨(R u121 Z2541 121),Z7715,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4063 u78 78),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5385 u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1073,(R Z6837 u52 52),Z1073,Z1073⟩,⟨(R u121 Z2550 121),(R (R Z7736 u28 28) u40 40),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R (R Z4079 u38 38) u78 78) u102 102)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5533 u38 38) u102 102) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,Z7055,Z1378,Z1378⟩,(R u57 Z2947 57),(R (R (R Z4532 u38 38) u50 50) u102 102)⟩,⟨⟨Z553,(R (R Z5686 u100 100) u109 109),Z553,Z553⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7253 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z3376,(R Z4874 u107 107)⟩,⟨⟨Z771,(R (R Z5838 u50 50) u112 112),Z771,Z771⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7486 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3658,(R (R Z5210 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5434 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),(R (R Z6876 u40 40) u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2640,(R (R (R Z7761 u28 28) u40 40) u52 52),Z2640,Z2640⟩,(R Z4262 u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z5576 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z7084,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u57 Z3031 57),(R Z4642 u109 109)⟩,⟨⟨Z583,(R (R (R (R Z5732 u38 38) u50 50) u102 102) u112 112),Z583,Z583⟩,⟨(R u106 Z1746 106),(R Z7288 u52 52),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3434,(R (R (R Z4944 u78 78) u90 90) u109 109)⟩,⟨⟨(R u1 Z825 1),Z6732,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2207,(R (R Z7559 u40 40) u52 52),Z2207,Z2207⟩,Z3789,(R (R Z5253 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5462 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1229 u84 84),Z6925,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2664,(R Z7798 u40 40),Z2664,Z2664⟩,(R Z4342 u112 112)⟩,⟨⟨(R u65 Z421 65),(R Z5623 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1554,(R (R Z7135 u28 28) u52 52),Z1554,Z1554⟩,Z3105,(R (R Z4742 u78 78) u107 107)⟩,⟨⟨Z609,(R (R Z5791 u107 107) u109 109),Z609,Z609⟩,⟨Z1822,(R Z7393 u52 52),Z1822,Z1822⟩,Z3503,(R (R Z4997 u78 78) u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6755,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u112 112),(R Z7607 u40 40),(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R (R Z2293 u100 100) u107 107) u112 112)⟩,Z3875,(R (R (R Z5292 u22 22) u50 50) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5490 u53 53) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7017 u40 40),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2862,(R (R Z7844 u40 40) u52 52),Z2862,Z2862⟩,(R Z4434 u107 107)⟩,⟨⟨Z503,(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),Z503,Z503⟩,⟨Z1600,Z7198,Z1600,Z1600⟩,Z3257,(R Z4832 u50 50)⟩,⟨⟨(R u7 Z719 7),(R Z5816 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2016 71),(R (R Z7448 u28 28) u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3609,(R (R (R Z5029 u78 78) u109 109) u112 112)⟩,⟨⟨(R u20 Z971 20),(R Z6796 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7688 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,(R Z4014 u107 107),(R (R (R (R Z5352 u38 38) u90 90) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5392 u90 90) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z6844 u28 28),Z1114,Z1114⟩,⟨Z2596,(R Z7740 u28 28),Z2596,Z2596⟩,(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R u71 Z326 71),(R (R Z5537 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,(R Z7063 u40 40),Z1389,Z1389⟩,(R u121 Z2957 121),(R (R Z4548 u38 38) u102 102)⟩,⟨⟨Z561,(R (R Z5698 u53 53) u100 100),Z561,Z561⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7260 u40 40),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z3385,(R (R Z4883 u50 50) u112 112)⟩,⟨⟨Z779,(R Z5845 u112 112),Z779,Z779⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z7499 u52 52),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3725,(R (R Z5215 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5439 u53 53),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),Z6882,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2645,(R (R Z7766 u28 28) u52 52),Z2645,Z2645⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7100,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z3045 121),(R Z4647 u109 109)⟩,⟨⟨Z588,(R (R (R Z5738 u38 38) u50 50) u102 102),Z588,Z588⟩,⟨Z1770,Z7293,Z1770,Z1770⟩,Z3445,(R (R Z4958 u78 78) u109 109)⟩,⟨⟨(R u65 Z845 65),Z6737,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2247,Z7581,Z2247,Z2247⟩,Z3831,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5475 u50 50) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6933,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7811 u40 40),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z4362⟩,⟨⟨(R u65 Z428 65),(R Z5627 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1574,Z7155,Z1574,Z1574⟩,(R (R Z3118 u122 122) u128 128),(R Z4749 u78 78)⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5796 u50 50) u107 107) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z7409 u52 52),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,Z3563,(R (R (R (R Z5004 u38 38) u78 78) u102 102) u109 109)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6761,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7615,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3883,(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5502,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1355,(R (R Z7029 u40 40) u52 52),Z1355,Z1355⟩,⟨Z2868,(R (R Z7848 u40 40) u52 52),Z2868,Z2868⟩,Z4466⟩,⟨⟨Z520,(R (R (R Z5658 u38 38) u100 100) u102 102),Z520,Z520⟩,⟨Z1604,Z7204,Z1604,Z1604⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4840 u100 100) u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5821 u109 109) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2022 71),(R Z7456 u40 40),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3614,(R (R Z5034 u78 78) u109 109)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z6804 u52 52),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7696 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z4023 u112 112),(R (R Z5361 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5402 u90 90) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6852,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2610 u122 122),(R (R Z7746 u28 28) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,(R Z4115 u78 78)⟩,⟨⟨(R u71 Z330 71),(R (R Z5551 u107 107) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R Z7072 u28 28),Z1393,Z1393⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4602 u107 107)⟩,⟨⟨(R Z571 u28 28),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1694 65),(R Z7273 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3415,Z4897⟩,⟨⟨(R Z805 u78 78),(R Z5852 u112 112),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z7518,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3741,(R (R (R Z5224 u22 22) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5449 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R Z6891 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2652,Z7778,Z2652,Z2652⟩,(R Z4306 u90 90)⟩,⟨⟨(R u71 Z368 71),(R Z5596 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1485,(R Z7105 u52 52),Z1485,Z1485⟩,(R u121 Z3057 121),(R (R Z4658 u53 53) u112 112)⟩,⟨⟨Z592,(R (R (R Z5743 u38 38) u53 53) u102 102),Z592,Z592⟩,⟨Z1790,Z7300,Z1790,Z1790⟩,Z3456,(R (R Z4973 u50 50) u78 78)⟩,⟨⟨(R u65 Z853 65),Z6744,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2251,(R Z7586 u52 52),Z2251,Z2251⟩,Z3859,(R (R (R Z5267 u22 22) u38 38) u102 102)⟩⟩,⟨⟨⟨Z163,(R Z5480 u107 107),Z163,Z163⟩,⟨(R u57 Z1248 57),(R Z6941 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7825 u40 40) u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4379 u38 38) u102 102)⟩,⟨⟨Z446,(R (R Z5632 u50 50) u112 112),Z446,Z446⟩,⟨Z1586,(R Z7166 u40 40),Z1586,Z1586⟩,(R (R Z3123 u122 122) u128 128),(R (R Z4778 u22 22) u50 50)⟩,⟨⟨Z663,(R (R Z5801 u107 107) u112 112),Z663,Z663⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z7421 u52 52),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,Z3570,(R (R (R (R Z5008 u38 38) u53 53) u78 78) u102 102)⟩,⟨⟨Z943,Z6780,Z943,Z943⟩,⟨Z2404,Z7627,Z2404,Z2404⟩,(R Z3975 u78 78),(R (R Z5321 u50 50) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5514 u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1368,Z7040,Z1368,Z1368⟩,(R Z2874 u120 120),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R Z543 u107 107),(R (R (R Z5672 u100 100) u107 107) u109 109),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7224,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3337,(R (R (R Z4852 u38 38) u102 102) u112 112)⟩,⟨⟨(R u71 Z742 71),(R (R Z5826 u50 50) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7471,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z3618,(R (R Z5041 u78 78) u112 112)⟩,⟨⟨(R Z1044 u22 22),(R Z6813 u40 40),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2507,(R Z7707 u40 40),Z2507,Z2507⟩,(R (R Z4055 u22 22) u78 78),(R (R (R (R Z5366 u38 38) u90 90) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5422 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z6865,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2625,(R (R Z7752 u28 28) u52 52),Z2625,Z2625⟩,(R (R Z4223 u22 22) u109 109)⟩,⟨⟨Z334,(R Z5558 u107 107),Z334,Z334⟩,⟨Z1439,Z7078,Z1439,Z1439⟩,(R u57 Z3021 57),(R Z4619 u107 107)⟩,⟨⟨Z577,(R (R (R (R Z5726 u38 38) u50 50) u102 102) u109 109),Z577,Z577⟩,⟨(R u65 Z1701 65),(R Z7284 u40 40),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3427,(R (R (R Z4931 u22 22) u50 50) u78 78)⟩,⟨⟨(R Z809 u112 112),Z6715,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z2194,(R Z7547 u40 40),Z2194,Z2194⟩,Z3760,(R (R Z5239 u22 22) u109 109)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5457 u38 38) u102 102) u112 112),Z88,Z88⟩,⟨Z1182,Z6918,Z1182,Z1182⟩,⟨Z2660,(R Z7788 u40 40),Z2660,Z2660⟩,(R Z4334 u107 107)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5602 u38 38) u50 50) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7126 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4714 u53 53)⟩,⟨⟨Z596,(R (R (R Z5749 u38 38) u53 53) u102 102),Z596,Z596⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z7360 u28 28) u52 52),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3471,(R (R Z4985 u50 50) u78 78)⟩,⟨⟨Z864,Z6750,Z864,Z864⟩,⟨Z2261,(R (R Z7595 u28 28) u52 52),Z2261,Z2261⟩,Z3863,(R (R (R Z5286 u22 22) u50 50) u109 109)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5486 u109 109),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u121 Z1279 121),Z6985,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2771 u125 125),Z7829,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4414⟩,⟨⟨(R u106 Z470 106),(R Z5638 u50 50),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1591,Z7189,Z1591,Z1591⟩,(R (R Z3233 u61 61) u64 64),(R Z4804 u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R Z5807 u53 53) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2007 71),(R Z7439 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3589,(R (R (R Z5023 u50 50) u78 78) u107 107)⟩,⟨⟨(R Z966 u84 84),(R Z6788 u40 40),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z7649 u28 28),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,Z3994,(R (R Z5334 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5524 u100 100) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1374,Z7049,Z1374,Z1374⟩,(R u56 (R u54 Z2882 54) 56),(R Z4506 u100 100)⟩,⟨⟨Z547,(R (R Z5679 u100 100) u107 107),Z547,Z547⟩,⟨Z1637,Z7244,Z1637,Z1637⟩,Z3355,(R (R Z4869 u107 107) u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z5831 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2083,(R (R Z7481 u40 40) u52 52),Z2083,Z2083⟩,Z3645,(R (R Z5195 u22 22) u90 90)⟩,⟨⟨Z1056,(R Z6829 u28 28),Z1056,Z1056⟩,⟨(R u121 Z2542 121),(R Z7723 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4067 u78 78),(R (R (R Z5371 u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5389 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,(R Z6840 u28 28),Z1075,Z1075⟩,⟨(R u121 Z2551 121),(R Z7737 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4087 u78 78) u107 107)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5534 u38 38) u102 102) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z7058 u28 28),Z1379,Z1379⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4539 u38 38) u53 53) u102 102)⟩,⟨⟨Z555,(R (R Z5688 u100 100) u112 112),Z555,Z555⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7254 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z3378,(R Z4875 u107 107)⟩,⟨⟨Z774,(R (R (R Z5839 u50 50) u53 53) u112 112),Z774,Z774⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z7491 u28 28),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3716,(R (R (R Z5211 u22 22) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5435 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R Z6877 u40 40),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2642,(R Z7763 u28 28),Z2642,Z2642⟩,(R Z4263 u90 90)⟩,⟨⟨(R Z360 u40 40),Z5580,(R Z360 u40 40),(R Z360 u40 40)⟩,⟨Z1447,(R Z7090 u40 40),Z1447,Z1447⟩,(R u57 Z3032 57),(R Z4643 u109 109)⟩,⟨⟨Z584,(R (R (R Z5733 u38 38) u102 102) u112 112),Z584,Z584⟩,⟨(R u106 Z1758 106),(R Z7290 u52 52),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3437,(R (R (R Z4946 u50 50) u78 78) u90 90)⟩,⟨⟨(R u1 Z827 1),Z6733,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2210,Z7561,Z2210,Z2210⟩,Z3823,(R (R (R (R Z5259 u22 22) u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5463 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6927 u40 40),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2665,(R Z7808 u40 40),Z2665,Z2665⟩,(R Z4343 u112 112)⟩,⟨⟨(R u65 Z422 65),(R Z5624 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,Z7141,Z1557,Z1557⟩,Z3106,(R (R Z4743 u78 78) u109 109)⟩,⟨⟨Z620,(R (R (R Z5792 u53 53) u107 107) u109 109),Z620,Z620⟩,⟨Z1827,Z7398,Z1827,Z1827⟩,Z3512,(R (R Z5000 u78 78) u100 100)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6757,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2310,Z7608,Z2310,Z2310⟩,Z3880,(R (R Z5293 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5492 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7021,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2863,(R Z7845 u40 40),Z2863,Z2863⟩,(R Z4439 u109 109)⟩,⟨⟨Z514,(R (R (R (R Z5655 u38 38) u100 100) u102 102) u109 109),Z514,Z514⟩,⟨Z1601,Z7199,Z1601,Z1601⟩,(R (R Z3258 u125 125) u128 128),Z4836⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5817 u50 50) u109 109) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2018 71),(R Z7449 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3610,(R (R (R Z5030 u50 50) u78 78) u109 109)⟩,⟨⟨(R u20 Z973 20),Z6799,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z7690 u28 28),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,(R Z4018 u109 109),(R (R (R Z5354 u90 90) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5395 u90 90) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6845 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2602,(R Z7741 u28 28),Z2602,Z2602⟩,(R (R Z4097 u50 50) u78 78)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5538 u38 38) u53 53) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,Z7064,Z1390,Z1390⟩,(R u121 Z2961 121),(R (R Z4591 u107 107) u109 109)⟩,⟨⟨Z564,(R Z5701 u100 100),Z564,Z564⟩,⟨(R u1 Z1663 1),Z7261,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3386,(R Z4884 u112 112)⟩,⟨⟨Z783,(R Z5846 u112 112),Z783,Z783⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z7512 u28 28),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3733,(R (R Z5216 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5443 u38 38) u100 100) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z6883 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2646,(R (R Z7768 u28 28) u52 52),Z2646,Z2646⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u71 Z365 71),(R (R Z5589 u100 100) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7102 u40 40),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z3046 121),(R Z4648 u109 109)⟩,⟨⟨Z589,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u102 102),Z589,Z589⟩,⟨Z1773,Z7294,Z1773,Z1773⟩,Z3447,(R (R Z4962 u53 53) u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z6738 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2248,(R Z7583 u40 40),Z2248,Z2248⟩,Z3833,(R (R (R Z5263 u22 22) u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5476 u107 107),Z141,Z141⟩,⟨Z1235,(R Z6936 u28 28),Z1235,Z1235⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7813 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z4366⟩,⟨⟨(R u65 Z430 65),(R (R Z5628 u53 53) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1579,Z7157,Z1579,Z1579⟩,(R (R Z3119 u122 122) u128 128),(R Z4750 u78 78)⟩,⟨⟨Z653,(R (R Z5797 u107 107) u112 112),Z653,Z653⟩,⟨Z1871,Z7412,Z1871,Z1871⟩,Z3564,(R (R (R (R Z5005 u38 38) u78 78) u102 102) u112 112)⟩,⟨⟨Z917,(R Z6762 u52 52),Z917,Z917⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7623 u40 40),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3885,(R (R (R Z5316 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5509 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,(R Z7030 u40 40),Z1358,Z1358⟩,⟨Z2869,(R Z7849 u52 52),Z2869,Z2869⟩,Z4467⟩,⟨⟨Z522,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u102 102),Z522,Z522⟩,⟨Z1605,Z7211,Z1605,Z1605⟩,(R Z3263 u125 125),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨(R u71 Z736 71),(R (R Z5822 u109 109) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2023 71),(R Z7463 u40 40),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3615,(R (R Z5035 u78 78) u109 109)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z6808 u28 28),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7698,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z4030,(R (R Z5362 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5403 u50 50) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6853,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7749 u28 28) u40 40),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4118 u78 78)⟩,⟨⟨(R u71 Z331 71),(R (R Z5553 u50 50) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1426,Z7074,Z1426,Z1426⟩,Z3018,(R Z4614 u107 107)⟩,⟨⟨(R Z572 u28 28),(R (R (R (R Z5721 u38 38) u53 53) u102 102) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1695 65),Z7275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3417,(R (R (R Z4921 u22 22) u78 78) u90 90)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5859 u50 50) u53 53),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u106 Z2177 106),(R Z7520 u52 52),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3756,(R (R Z5235 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5453 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),Z6894,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2656,Z7779,Z2656,Z2656⟩,(R Z4310 u90 90)⟩,⟨⟨(R u71 Z369 71),(R Z5597 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1487,Z7119,Z1487,Z1487⟩,(R u121 Z3059 121),(R Z4666 u112 112)⟩,⟨⟨Z593,(R (R Z5745 u38 38) u102 102),Z593,Z593⟩,⟨Z1803,(R Z7302 u40 40),Z1803,Z1803⟩,Z3458,(R (R Z4979 u78 78) u100 100)⟩,⟨⟨(R u65 Z854 65),Z6745,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2252,(R (R Z7592 u28 28) u40 40),Z2252,Z2252⟩,Z3860,(R (R (R Z5277 u22 22) u107 107) u109 109)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5481 u109 109) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u121 Z1274 121),Z6942,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7826 u40 40),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4386 u107 107)⟩,⟨⟨Z452,(R Z5633 u112 112),Z452,Z452⟩,⟨Z1588,Z7167,Z1588,Z1588⟩,Z3211,(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5802 u50 50) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1995 7),Z7427,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3572,(R (R (R Z5010 u38 38) u78 78) u102 102)⟩,⟨⟨Z958,Z6782,Z958,Z958⟩,⟨Z2407,(R Z7628 u52 52),Z2407,Z2407⟩,(R Z3982 u22 22),(R (R (R Z5329 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z5515 u50 50),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1369,(R Z7043 u28 28),Z1369,Z1369⟩,(R Z2875 u120 120),(R (R Z4490 u50 50) u100 100)⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5673 u100 100) u107 107) u112 112),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7238 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3339,(R (R (R Z4853 u38 38) u50 50) u102 102)⟩,⟨⟨(R u71 Z745 71),(R (R Z5827 u50 50) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z7473,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,Z3619,(R (R (R Z5043 u50 50) u53 53) u78 78)⟩,⟨⟨(R (R Z1046 u22 22) u53 53),Z6814,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2535 121),(R Z7713 u40 40),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4058 u78 78) u90 90),(R (R (R (R Z5367 u38 38) u50 50) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5424 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),Z6866,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2632,(R (R Z7754 u28 28) u40 40),Z2632,Z2632⟩,(R (R Z4227 u22 22) u112 112)⟩,⟨⟨(R u7 Z335 7),(R Z5564 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z7079,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u57 Z3022 57),(R (R Z4623 u109 109) u112 112)⟩,⟨⟨Z579,(R (R (R Z5727 u38 38) u102 102) u109 109),Z579,Z579⟩,⟨(R u65 Z1703 65),(R (R Z7285 u40 40) u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3428,(R (R Z4937 u78 78) u90 90)⟩,⟨⟨(R (R Z810 u78 78) u112 112),Z6716,(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z2196,(R Z7550 u52 52),Z2196,Z2196⟩,Z3762,(R (R Z5241 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5458 u38 38) u50 50) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6919,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2661,Z7791,Z2661,Z2661⟩,(R Z4335 u107 107)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5604 u38 38) u53 53) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7132 u28 28) u40 40),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4730⟩,⟨⟨Z597,(R (R Z5752 u38 38) u102 102),Z597,Z597⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7378 u40 40),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3472,(R Z4989 u78 78)⟩,⟨⟨(R u20 Z866 20),Z6751,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z2262,Z7602,Z2262,Z2262⟩,Z3864,(R (R Z5287 u22 22) u109 109)⟩⟩,⟨⟨⟨Z194,(R Z5487 u109 109),Z194,Z194⟩,⟨(R u121 Z1280 121),(R (R Z6996 u28 28) u40 40),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2825,(R Z7830 u52 52),Z2825,Z2825⟩,(R Z4422 u100 100)⟩,⟨⟨(R u106 Z481 106),(R (R Z5639 u50 50) u53 53),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1592,(R Z7192 u28 28),Z1592,Z1592⟩,(R (R Z3234 u61 61) u64 64),(R Z4806 u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z5810 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2010 71),Z7440,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3591,(R (R Z5024 u78 78) u107 107)⟩,⟨⟨(R Z967 u84 84),Z6789,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R Z7650 u28 28) u52 52),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,Z3998,(R (R Z5344 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5527 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,Z7050,Z1375,Z1375⟩,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z4510 u100 100)⟩,⟨⟨Z548,(R (R (R Z5680 u100 100) u109 109) u112 112),Z548,Z548⟩,⟨Z1638,Z7245,Z1638,Z1638⟩,Z3372,(R (R Z4870 u50 50) u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R Z5833 u53 53) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2095 57),(R Z7482 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3647,(R (R (R Z5196 u22 22) u90 90) u100 100)⟩,⟨⟨Z1058,Z6832,Z1058,Z1058⟩,⟨(R u121 Z2544 121),(R Z7724 u40 40),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4070 u78 78),(R (R (R Z5372 u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R Z6841 u28 28),Z1103,Z1103⟩,⟨Z2589,(R Z7738 u28 28),Z2589,Z2589⟩,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5535 u38 38) u102 102) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z7060,Z1384,Z1384⟩,(R u121 Z2955 121),(R (R (R Z4540 u38 38) u53 53) u102 102)⟩,⟨⟨Z557,(R (R Z5691 u100 100) u112 112),Z557,Z557⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7255 u28 28) u52 52),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z3382,(R (R Z4876 u109 109) u112 112)⟩,⟨⟨Z777,(R (R Z5842 u50 50) u112 112),Z777,Z777⟩,⟨(R u106 Z2164 106),Z7494,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3719,(R (R Z5213 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5436 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),Z6878,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2643,(R (R Z7764 u28 28) u52 52),Z2643,Z2643⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u71 Z361 71),(R Z5582 u53 53),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,Z7091,Z1461,Z1461⟩,(R u57 Z3033 57),(R Z4644 u109 109)⟩,⟨⟨Z586,(R (R (R (R Z5734 u38 38) u53 53) u102 102) u112 112),Z586,Z586⟩,⟨(R (R Z1761 u100 100) u102 102),Z7291,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3439,(R (R (R Z4955 u38 38) u78 78) u102 102)⟩,⟨⟨(R u65 Z840 65),Z6734,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2212,(R Z7566 u52 52),Z2212,Z2212⟩,Z3829,(R (R (R (R Z5260 u22 22) u38 38) u102 102) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5473 u107 107) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6928,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2694,(R Z7809 u40 40),Z2694,Z2694⟩,Z4350⟩,⟨⟨(R u65 Z424 65),(R (R Z5625 u109 109) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,(R Z7147 u40 40),Z1560,Z1560⟩,Z3107,(R (R Z4745 u50 50) u78 78)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5794 u107 107) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1833,Z7400,Z1833,Z1833⟩,Z3519,(R (R Z5001 u78 78) u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6759 u40 40),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7613 u40 40),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3881,(R (R Z5301 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5493 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7027 u40 40),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2865,(R (R Z7846 u40 40) u52 52),Z2865,Z2865⟩,Z4462⟩,⟨⟨Z515,(R (R (R (R Z5656 u38 38) u100 100) u102 102) u112 112),Z515,Z515⟩,⟨Z1602,(R Z7200 u52 52),Z1602,Z1602⟩,(R (R Z3259 u125 125) u128 128),Z4837⟩,⟨⟨(R u7 Z722 7),(R (R Z5818 u109 109) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2019 71),(R (R Z7451 u28 28) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3611,(R (R Z5031 u78 78) u109 109)⟩,⟨⟨(R u20 Z976 20),(R Z6801 u40 40),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2461,(R (R Z7692 u28 28) u40 40),Z2461,Z2461⟩,(R Z4019 u109 109),(R (R (R Z5356 u90 90) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5396 u90 90) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1125 u118 118),(R (R Z6846 u28 28) u52 52),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z7743 u28 28) u40 40),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,(R (R Z4107 u53 53) u78 78)⟩,⟨⟨(R u71 Z328 71),(R (R Z5540 u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,Z7068,Z1391,Z1391⟩,(R u121 Z2962 121),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R Z569 u28 28),(R (R Z5704 u53 53) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1689 65),Z7262,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3395,(R Z4887 u112 112)⟩,⟨⟨Z790,(R (R Z5848 u53 53) u112 112),Z790,Z790⟩,⟨(R u106 Z2171 106),Z7515,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3735,(R (R Z5218 u22 22) u53 53)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5445 u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),Z6887,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2647,(R Z7771 u40 40),Z2647,Z2647⟩,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨(R u71 Z366 71),(R (R Z5591 u100 100) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7103,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z3048 121),(R (R Z4650 u50 50) u112 112)⟩,⟨⟨Z590,(R (R (R Z5741 u38 38) u50 50) u102 102),Z590,Z590⟩,⟨Z1787,(R Z7297 u28 28),Z1787,Z1787⟩,Z3451,(R (R (R Z4968 u38 38) u78 78) u102 102)⟩,⟨⟨(R u65 Z849 65),Z6739,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2249,Z7584,Z2249,Z2249⟩,Z3854,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5477 u53 53) u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u57 Z1239 57),Z6938,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7823 u40 40),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z4370⟩,⟨⟨(R u65 Z431 65),(R Z5630 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1580,(R Z7163 u40 40),Z1580,Z1580⟩,(R (R Z3120 u122 122) u128 128),(R Z4771 u22 22)⟩,⟨⟨Z654,(R (R (R Z5798 u53 53) u107 107) u112 112),Z654,Z654⟩,⟨Z1909,Z7416,Z1909,Z1909⟩,Z3566,(R (R (R (R Z5006 u38 38) u50 50) u78 78) u102 102)⟩,⟨⟨(R u20 Z924 20),Z6764,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2401,(R Z7624 u40 40),Z2401,Z2401⟩,Z3886,(R (R Z5318 u90 90) u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z5510 u38 38) u102 102),Z247,Z247⟩,⟨(R Z1363 u28 28),(R Z7032 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2872 u120 120),Z7850,(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z540,(R (R (R Z5661 u38 38) u100 100) u102 102),Z540,Z540⟩,⟨Z1606,Z7216,Z1606,Z1606⟩,Z3333,(R Z4847 u100 100)⟩,⟨⟨(R u71 Z739 71),(R (R Z5823 u50 50) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R Z7469 u40 40),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,Z3616,(R (R (R Z5036 u50 50) u78 78) u112 112)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z6810,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7700 u40 40),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z4042,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5419 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z6858 u40 40),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7750 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,(R Z4119 u78 78)⟩,⟨⟨(R u71 Z332 71),(R Z5554 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,Z7075,Z1427,Z1427⟩,(R u57 Z3019 57),(R Z4615 u107 107)⟩,⟨⟨Z574,(R (R (R Z5723 u38 38) u102 102) u107 107),Z574,Z574⟩,⟨(R u65 Z1698 65),Z7277,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3422,(R (R (R (R Z4926 u22 22) u38 38) u78 78) u102 102)⟩,⟨⟨(R (R Z807 u78 78) u112 112),(R Z5871 u53 53),(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z7526 u28 28) u40 40),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3758,(R (R (R Z5236 u22 22) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R Z6896 u40 40),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2657,(R Z7780 u52 52),Z2657,Z2657⟩,Z4314⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1490,Z7121,Z1490,Z1490⟩,(R Z3069 u107 107),(R Z4667 u112 112)⟩,⟨⟨Z594,(R (R Z5746 u38 38) u102 102),Z594,Z594⟩,⟨(R (R Z1813 u100 100) u107 107),Z7303,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3469,(R (R Z4982 u78 78) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z6746 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2259,(R Z7593 u28 28),Z2259,Z2259⟩,Z3861,(R (R Z5280 u22 22) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5482 u50 50) u109 109),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u121 Z1276 121),(R Z6966 u40 40),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7827,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4391 u109 109)⟩,⟨⟨Z461,(R Z5636 u112 112),Z461,Z461⟩,⟨Z1589,(R Z7168 u52 52),Z1589,Z1589⟩,Z3231,(R (R (R Z4788 u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5803 u50 50) u53 53) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u7 Z1996 7),Z7435,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3575,(R (R (R Z5021 u78 78) u107 107) u109 109)⟩,⟨⟨Z961,(R Z6783 u28 28),Z961,Z961⟩,⟨Z2409,(R Z7630 u52 52),Z2409,Z2409⟩,(R Z3986 u90 90),(R (R Z5331 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5516,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1370,Z7044,Z1370,Z1370⟩,(R Z2876 u120 120),(R Z4494 u100 100)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5676 u53 53) u100 100) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7241,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z3341,(R (R Z4857 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),(R (R Z5828 u53 53) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7479 u40 40),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3620,(R (R Z5046 u50 50) u78 78)⟩,⟨⟨Z1051,Z6815,Z1051,Z1051⟩,⟨(R u121 Z2538 121),Z7714,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4062 u78 78),(R (R (R Z5368 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5426,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R Z6874 u40 40),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2634 u52 52),(R (R Z7759 u28 28) u40 40),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u7 Z336 7),(R Z5565 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7080 u52 52),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u57 Z3029 57),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z580,(R (R (R (R Z5728 u38 38) u53 53) u102 102) u109 109),Z580,Z580⟩,⟨(R u65 Z1704 65),(R Z7286 u40 40),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3430,(R (R (R (R Z4941 u38 38) u78 78) u90 90) u102 102)⟩,⟨⟨(R u1 Z814 1),(R Z6726 u40 40),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2198,(R Z7557 u40 40),Z2198,Z2198⟩,Z3763,(R (R Z5243 u22 22) u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5459 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1210,(R Z6922 u28 28),Z1210,Z1210⟩,⟨Z2662,(R Z7792 u52 52),Z2662,Z2662⟩,(R Z4338 u109 109)⟩,⟨⟨(R u65 Z415 65),(R (R Z5606 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7133 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4736 u78 78)⟩,⟨⟨Z598,(R (R (R Z5789 u107 107) u109 109) u112 112),Z598,Z598⟩,⟨(R Z1817 u107 107),(R (R Z7390 u40 40) u52 52),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3498,(R Z4990 u78 78)⟩,⟨⟨Z897,Z6753,Z897,Z897⟩,⟨(R Z2264 u42 42),(R Z7603 u52 52),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3866,(R (R Z5290 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5488 u50 50) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1282 u90 90),(R (R Z6999 u28 28) u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2830 56),(R (R Z7835 u40 40) u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4424 u100 100)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5642 u50 50),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1594,Z7195,Z1594,Z1594⟩,Z3254,(R (R Z4815 u38 38) u102 102)⟩,⟨⟨(R u7 Z713 7),(R (R Z5812 u53 53) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2012 71),(R Z7442 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3595,(R (R Z5027 u78 78) u107 107)⟩,⟨⟨(R Z968 u84 84),Z6790,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z7668 u40 40),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,(R Z4002 u100 100),(R (R Z5346 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5530 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1376,(R Z7051 u52 52),Z1376,Z1376⟩,(R u57 Z2941 57),(R (R (R Z4523 u38 38) u102 102) u109 109)⟩,⟨⟨Z550,(R (R (R Z5683 u53 53) u100 100) u109 109),Z550,Z550⟩,⟨Z1640,Z7247,Z1640,Z1640⟩,Z3373,(R Z4871 u107 107)⟩,⟨⟨Z758,(R (R Z5834 u53 53) u109 109),Z758,Z758⟩,⟨(R u57 Z2099 57),Z7483,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3651,(R (R (R (R Z5197 u22 22) u38 38) u90 90) u102 102)⟩,⟨⟨Z1070,(R Z6834 u40 40),Z1070,Z1070⟩,⟨(R u121 Z2547 121),(R (R Z7725 u40 40) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4071 u78 78),(R (R (R Z5382 u90 90) u107 107) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19333 ok19333)
