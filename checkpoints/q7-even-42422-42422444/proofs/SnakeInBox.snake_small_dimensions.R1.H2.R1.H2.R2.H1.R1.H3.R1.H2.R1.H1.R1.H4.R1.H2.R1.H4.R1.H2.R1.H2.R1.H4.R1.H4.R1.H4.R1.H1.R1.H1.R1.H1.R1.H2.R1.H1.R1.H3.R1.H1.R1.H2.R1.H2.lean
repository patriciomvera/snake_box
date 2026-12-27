import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s20239 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8412724216084984234060) (lf 286739) (lf 286739)) (node (lf 7010591510958326464662) (lf 936856480001851400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69825498701855) (lf 3359031)) (node (node (lf 10403111059) (lf 134706147213320) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 7674566195271317061658) (lf 14161600707) (lf 14161600707)) (lf 131407277777095) (lf 3539321)) (node (node (lf 4228112411) (lf 1130507970812559392) (lf 4228112411) (lf 4228112411)) (lf 120410282221763) (lf 679987) (lf 9371954881531346681884)) (node (node (lf 24741897609229) (lf 1130514569895690302) (lf 24741897609229) (lf 24741897609229)) (lf 1531274456545771588) (lf 2089087) (lf 139651399532616))) (node (node (node (lf 1409392645) (lf 9371981933915436531796) (lf 1409392645) (lf 1409392645)) (node (lf 1564735) (lf 7305577262904345001996) (lf 1564735) (lf 1564735)) (lf 15101321425) (lf 3293511)) (node (node (lf 116558232961156) (lf 1130512367516958732) (lf 116558232961156) (lf 116558232961156)) (node (lf 125907840344261) (lf 8781397866791225835556) (lf 125907840344261) (lf 125907840344261)) (lf 9076870067985174806694) (lf 8412490002516081475612)) (node (node (lf 15033958561) (lf 1103478676869480486) (lf 15033958561) (lf 15033958561)) (lf 114912724082829) (lf 2040053) (lf 112161729380396)) (node (node (lf 8707709976289488437388) (lf 1130517868967493702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 2023623) (lf 3195139) (lf 136354475212896))) (node (node (node (lf 9887652997286160605188) (lf 126459138850916) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106115691421873) (lf 936849886958714892) (lf 106115691421873) (lf 106115691421873)) (lf 15504007363) (lf 3359067)) (node (node (lf 120407060603027) (lf 1103509461987557396) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736546106405347394) (lf 936849888703545382) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 136355080093924) (lf 125354795368476)) (node (node (lf 6778363941) (lf 1130534359494672422) (lf 6778363941) (lf 6778363941)) (lf 6376005711) (lf 17114783927) (lf 1490998)) (node (node (lf 1369129474381414416) (lf 765688905285599240) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 51133398278219) (lf 3260687) (lf 9371927879724791709760))) (node (node (node (lf 2214731785) (lf 138000118136840) (lf 2214731785) (lf 2214731785)) (node (lf 9445602264933595545776) (lf 8560036929110215540756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 130307497435301) (lf 3457383)) (node (node (lf 86322065875085) (lf 1130534358420930582) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874249) (lf 936857586492899398) (lf 57729796874249) (lf 57729796874249)) (lf 7315497005) (lf 112160655638556)) (node (node (lf 2617548809) (lf 1103492971191943216) (lf 2617548809) (lf 2617548809)) (lf 14027423944) (lf 25502253148) (lf 125356540198966)) (node (node (lf 65425170161703) (lf 1071946878649925640) (lf 65425170161703) (lf 65425170161703)) (lf 6510321693) (lf 3490077) (lf 9371954905720602493000)))) (node (node (node (node (lf 1204357) (lf 9150611993433217990732) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651826838) (lf 1044949469739221000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321435) (lf 3350935)) (node (node (lf 14161240211) (lf 1103464381473275916) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 828752502127362080) (lf 1613893) (lf 1613893)) (lf 128108608413863) (lf 3391869)) (node (node (lf 6375858207) (lf 1130534359092019232) (lf 6375858207) (lf 6375858207)) (lf 119860459299010) (lf 2007219) (lf 9371981903129110954012)) (node (node (lf 95119232770189) (lf 1130534361105285182) (lf 95119232770189) (lf 95119232770189)) (lf 1531274456545656852) (lf 1720444884563640382) (lf 119860995244116))) (node (node (node (lf 10000375941) (lf 123159932829786) (lf 10000375941) (lf 10000375941)) (node (lf 1432213955031851038) (lf 8559955859918876213260) (lf 1432213955031851038) (lf 1432213955031851038)) (lf 15101304993) (lf 3342667)) (node (node (lf 12215050386) (lf 1130534357749841932) (lf 12215050386) (lf 12215050386)) (node (lf 125908377247941) (lf 8781442902787499622436) (lf 125908377247941) (lf 125908377247941)) (lf 7047274597) (lf 100066027552796)) (node (node (lf 11476967587) (lf 1103486373450989606) (lf 11476967587) (lf 11476967587)) (lf 130306155323589) (lf 8523817079) (lf 116559775957036)) (node (node (lf 1958065) (lf 1130517869235929162) (lf 1958065) (lf 1958065)) (lf 14161600663) (lf 3293443) (lf 1884262))) (node (node (node (lf 112711552835717) (lf 139654620758136) (lf 112711552835717) (lf 112711552835717)) (node (lf 141300197744825) (lf 828747003763834900) (lf 141300197744825) (lf 141300197744825)) (lf 57731139018789) (lf 3318163)) (node (node (lf 119857237680274) (lf 1103472078725873686) (lf 119857237680274) (lf 119857237680274)) (node (lf 15503777987) (lf 8560226090190170095654) (lf 15503777987) (lf 15503777987)) (lf 7449976875) (lf 139648446742556)) (node (node (lf 125355869642914) (lf 1130511270018580522) (lf 125355869642914) (lf 125355869642914)) (lf 7449731147) (lf 2039929) (lf 8043699250522946633782)) (node (node (lf 450611) (lf 747678904554258440) (lf 450611) (lf 450611)) (lf 122610379350171) (lf 3227927) (lf 125357211287616))) (node (node (node (lf 5436219409) (lf 16845832200) (lf 5436219409) (lf 5436219409)) (node (lf 9445602263833815416992) (lf 891813891221798932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9003074083391570215076) (lf 3285391)) (node (node (lf 121506840682637) (lf 1130500273828397082) (lf 121506840682637) (lf 121506840682637)) (node (lf 128107132035271) (lf 1044946176573243466) (lf 128107132035271) (lf 128107132035271)) (lf 130307430383788) (lf 8265096193911231774748)) (node (node (lf 7046750217) (lf 1130525564072607792) (lf 7046750217) (lf 7046750217)) (lf 5704933395) (lf 2056381) (lf 109964048269376)) (node (node (lf 105015777091763) (lf 1044926379994693640) (lf 105015777091763) (lf 105015777091763)) (lf 15101305051) (lf 3260711) (lf 126457259802696)))) (node (node (node (node (lf 1597587) (lf 8265123246295321624660) (lf 1597587) (lf 1597587)) (node (lf 136352328261814) (lf 5903624713299868942348) (lf 136352328261814) (lf 136352328261814)) (lf 1843297) (lf 3522881)) (node (node (lf 237589) (lf 1103473177566429196) (lf 237589) (lf 237589)) (node (lf 55531042086981) (lf 909828290536620064) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941383) (lf 3506557)) (node (node (lf 4362346525) (lf 134702523777060) (lf 4362346525) (lf 4362346525)) (lf 44535388921869) (lf 2023603) (lf 125355869110316)) (node (node (lf 130304007577741) (lf 1103496271069052996) (lf 130304007577741) (lf 130304007577741)) (lf 14832803989) (lf 9445881521099733975230) (lf 139652204838996))) (node (node (node (lf 13221666949) (lf 126458467762266) (lf 13221666949) (lf 13221666949)) (node (lf 17114341567) (lf 828750301761896460) (lf 17114341567) (lf 17114341567)) (lf 141302345375905) (lf 3244369)) (node (node (lf 2214764553) (lf 1103473178103300116) (lf 2214764553) (lf 2214764553)) (node (lf 8412670172896167502018) (lf 8781695104366632828964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66527500738633) (lf 8264961085922410414108)) (node (node (lf 15235080355) (lf 1103490771497566246) (lf 15235080355) (lf 15235080355)) (lf 8707854109071898132676) (lf 8523800631) (lf 9150611975841031946284)) (node (node (lf 1564839) (lf 1103509466014089296) (lf 1564839) (lf 1564839)) (lf 1745097) (lf 3514795) (lf 139654620758136))) (node (node (node (lf 112161729912964) (lf 137998775795720) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115557171377) (lf 828750302298767380) (lf 106115557171377) (lf 106115557171377)) (lf 13134568224772871192612) (lf 3514795)) (node (node (lf 18143888236557) (lf 1130500273559961622) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259987013) (lf 8781695110963702595632) (lf 57729259987013) (lf 57729259987013)) (lf 6644391979) (lf 105563585773596)) (node (node (lf 125355869642884) (lf 1130525563669954602) (lf 125355869642884) (lf 125355869642884)) (lf 1712209) (lf 25233924200) (lf 8043735279319965663286)) (node (node (lf 100067571941522) (lf 1044917583901540360) (lf 100067571941522) (lf 100067571941522)) (lf 9224362949183415074970) (lf 3490073) (lf 9150503904843137646664))) (node (node (node (lf 5570207763) (lf 134703462531080) (lf 5570207763) (lf 5570207763)) (node (lf 5570601027) (lf 828750302432985110) (lf 5570601027) (lf 5570601027)) (lf 61029942616103) (lf 3391859)) (node (node (lf 8117414157133615939724) (lf 1130514567479771162) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15638012101) (lf 1071984267011932264) (lf 15638012101) (lf 15638012101)) (lf 1648386740300070990) (lf 8265123215508996046876)) (node (node (lf 7046832137) (lf 1130534360165761072) (lf 7046832137) (lf 7046832137)) (lf 14295916739) (lf 2105533) (lf 125357211287616)) (node (node (lf 105015777091735) (lf 1044931877552914440) (lf 105015777091735) (lf 105015777091735)) (lf 15101305045) (lf 3309867) (lf 8265096220299510841420)))) (node (node (node (node (lf 872488965) (lf 9371954912317672259668) (lf 872488965) (lf 872488965)) (node (lf 16644571321) (lf 6493920523659648335884) (lf 16644571321) (lf 16644571321)) (lf 1585320401457348640) (lf 3227973)) (node (node (lf 117108525670547) (lf 1130500272888872972) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571876035) (lf 8560226086891635212320) (lf 125907571876035) (lf 125907571876035)) (lf 9076870068535266394278) (lf 7527046286976412385308)) (node (node (lf 53330676293649) (lf 1130525563267301412) (lf 53330676293649) (lf 53330676293649)) (lf 59928820162573) (lf 1859795) (lf 109962706092076)) (node (node (lf 8707709976289488486564) (lf 1103512763743715396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728663) (lf 17249018081) (lf 136354072559706))) (node (node (node (lf 4899086345) (lf 9150612004428334268512) (lf 4899086345) (lf 4899086345)) (node (lf 35738356162593) (lf 8560054939110678544396) (lf 35738356162593) (lf 35738356162593)) (lf 843875) (lf 3391829)) (node (node (lf 1270031589472165906) (lf 134702523645972) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8412670172895966150788) (lf 855785095410728998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835916005) (lf 112160655638556)) (node (node (lf 1351717) (lf 1130517866820010022) (lf 1351717) (lf 1351717)) (lf 8707854107422429315212) (lf 2040055) (lf 116560447045686)) (node (node (lf 1450033) (lf 1130534363252768862) (lf 1450033) (lf 1450033)) (lf 2040009) (lf 3326221) (lf 116561118134336))) (node (node (node (lf 148439304486928) (lf 137999715434504) (lf 148439304486928) (lf 148439304486928)) (node (lf 141300197695665) (lf 6125057704176870785044) (lf 141300197695665) (lf 141300197695665)) (lf 130307497681093) (lf 3424613)) (node (node (lf 10478164980977407000588) (lf 1130514567211335702) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259986953) (lf 891820490707484740) (lf 57729259986953) (lf 57729259986953)) (lf 893005) (lf 7822338307344378200092)) (node (node (lf 127005875298467) (lf 1103489672657010736) (lf 127005875298467) (lf 127005875298467)) (lf 12396644407632502259728) (lf 9445854497302812360888) (lf 8412724203990356328502)) (node (node (lf 20669825044) (lf 765702099425329160) (lf 20669825044) (lf 20669825044)) (lf 6241869901) (lf 3293467) (lf 8412697192288196706376))) (node (node (node (lf 10134659219) (lf 138002668584968) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 1044936278686892054) (lf 13624713411) (lf 13624713411)) (lf 131407277777123) (lf 3424633)) (node (node (lf 2214846487) (lf 1103473178908606496) (lf 2214846487) (lf 2214846487)) (node (lf 6107537483) (lf 8560226107782356140102) (lf 6107537483) (lf 6107537483)) (lf 974931) (lf 9371927859933582409756)) (node (node (lf 11544125602) (lf 134705745166440) (lf 11544125602) (lf 11544125602)) (lf 1728659) (lf 1941725) (lf 119860189937736)) (node (node (lf 105015642841239) (lf 108863999754248) (lf 105015642841239) (lf 105015642841239)) (lf 14832803997) (lf 3424565) (lf 9371900864724097204300))))) (node (node (node (node (node (lf 548883) (lf 123158993305676) (lf 548883) (lf 548883)) (node (lf 9076653869361651925158) (lf 1044942872669356040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825364451407) (lf 3211583)) (node (node (lf 12013723795) (lf 138004682096648) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 828753601236353050) (lf 15235342531) (lf 15235342531)) (lf 131407277777063) (lf 3187075)) (node (node (lf 6375596059) (lf 1130512368859136032) (lf 6375596059) (lf 6375596059)) (lf 119860459299010) (lf 1666396739890462770) (lf 125354795368476)) (node (node (lf 26941055082509) (lf 1103496270666399806) (lf 26941055082509) (lf 26941055082509)) (lf 1531274456545771540) (lf 69826975096895) (lf 119860458373196))) (node (node (node (lf 2483134469) (lf 136353669906516) (lf 2483134469) (lf 2483134469)) (node (lf 69823350956087) (lf 7453151215494289850380) (lf 69823350956087) (lf 69823350956087)) (lf 15101321377) (lf 3342663)) (node (node (lf 116558702747780) (lf 1130517865075179532) (lf 116558702747780) (lf 116558702747780)) (node (lf 125908377215173) (lf 8560054952304818077732) (lf 125908377215173) (lf 125908377215173)) (lf 1908841) (lf 8486276978811053899804)) (node (node (lf 123158188531868) (lf 1130500274633703462) (lf 123158188531868) (lf 123158188531868)) (lf 112713566560397) (lf 2007269) (lf 9371864818334892130348)) (node (node (lf 1450155) (lf 1130525565549002822) (lf 1450155) (lf 1450155)) (lf 1630359) (lf 3219847) (lf 139653010145376))) (node (node (node (lf 9887797112474236461060) (lf 136354743648356) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 106115691421857) (lf 1044936278015803404) (lf 106115691421857) (lf 106115691421857)) (lf 15504007331) (lf 3391835)) (node (node (lf 10470252690) (lf 1130531059751780372) (lf 10470252690) (lf 10470252690)) (node (lf 1468229558850879559) (lf 999900283486847014) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1117020816129425608) (lf 126454307012636)) (node (node (lf 125905692565667) (lf 1103478677137915946) (lf 125905692565667) (lf 125905692565667)) (lf 7449747535) (lf 2023655) (lf 136351656640566)) (node (node (lf 12953460909) (lf 792710503452475400) (lf 12953460909) (lf 12953460909)) (lf 52232909905947) (lf 3293455) (lf 123158187999296))) (node (node (node (lf 3288473609) (lf 134701985955848) (lf 3288473609) (lf 3288473609)) (node (lf 9445602264933595545760) (lf 8560081965106489327636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9003074085041039229124) (lf 3391851)) (node (node (lf 88521223348365) (lf 1130493676758532122) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 1044943977549987910) (lf 13490512069) (lf 13490512069)) (lf 15906676941) (lf 9150503880653881835548)) (node (node (lf 7046750245) (lf 1130514568956166192) (lf 7046750245) (lf 7046750245)) (lf 15034097864) (lf 2105595) (lf 126456051843126)) (node (node (lf 65425170161687) (lf 792724797103849480) (lf 65425170161687) (lf 65425170161687)) (lf 6241820749) (lf 3522845) (lf 8486529204579442917448)))) (node (node (node (node (lf 1335429) (lf 126457528238156) (lf 1335429) (lf 1335429)) (node (lf 9076653868811560468630) (lf 1071984262045827080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114603743) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 1130488178260787212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 828753601639006240) (lf 46734412161093) (lf 46734412161093)) (lf 131407143526599) (lf 3416479)) (node (node (lf 1318945) (lf 1103473179177041956) (lf 1318945) (lf 1318945)) (lf 14631395522) (lf 2056439) (lf 136349911810076)) (node (node (lf 103915728511141) (lf 1103490773510832196) (lf 103915728511141) (lf 103915728511141)) (lf 14295916741) (lf 1720444884563509310) (lf 123159530176596))) (node (node (node (lf 11074117765) (lf 9150593986731289870426) (lf 11074117765) (lf 11074117765)) (node (lf 1432213954964668446) (lf 8781316788803793485836) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 123709890896033) (lf 3457357)) (node (node (lf 2214780949) (lf 1103464382010146836) (lf 2214780949) (lf 2214780949)) (node (lf 117111747289221) (lf 936849888569327652) (lf 117111747289221) (lf 117111747289221)) (lf 66527500755017) (lf 7527091322972686172188)) (node (node (lf 12013838499) (lf 1130507971215212582) (lf 12013838499) (lf 12013838499)) (lf 114912724033677) (lf 8121147495) (lf 8412724198492798189612)) (node (node (lf 1400999) (lf 1130525565817438282) (lf 1400999) (lf 1400999)) (lf 14966907031) (lf 3318163) (lf 139653412798566))) (node (node (node (lf 112711552966797) (lf 134699569741832) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691323553) (lf 7674539170375017906196) (lf 106115691323553) (lf 106115691323553)) (lf 13134568226422340206660) (lf 3408225)) (node (node (lf 14631002258) (lf 1103473178237517846) (lf 14631002258) (lf 14631002258)) (node (lf 126457260597442) (lf 8781695105466144456742) (lf 126457260597442) (lf 126457260597442)) (lf 7315480619) (lf 7379562406379015110684)) (node (node (lf 1026915284114751620) (lf 1130512369530224682) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6375989319) (lf 206716307161192) (lf 8265060179407863906358)) (node (node (lf 417811) (lf 101165002031112) (lf 417811) (lf 417811)) (lf 122610245001371) (lf 3277079) (lf 9150611986836148224064))) (node (node (node (lf 1204243) (lf 138001460477960) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 936849887495585812) (lf 1597507) (lf 1597507)) (lf 9003074085041038983332) (lf 3309935)) (node (node (lf 6936696433977169445004) (lf 1130507970409906202) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638012103) (lf 999913478834339920) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 8412670146501176623132)) (node (node (lf 3288637449) (lf 1103509463866605616) (lf 3288637449) (lf 3288637449)) (lf 12470404363979179180050) (lf 2105589) (lf 116561118134336)) (node (node (lf 101717107957927) (lf 1071947978161569800) (lf 101717107957927) (lf 101717107957927)) (lf 14832853205) (lf 3309863) (lf 136352864600136)))) (node (node (node (node (lf 1597603) (lf 8412697198885266473044) (lf 1597603) (lf 1597603)) (node (lf 136352328261814) (lf 6051198665889813790732) (lf 136352328261814) (lf 136352328261814)) (lf 53332690051105) (lf 3547567)) (node (node (lf 5704491029) (lf 1130494775330652172) (lf 5704491029) (lf 5704491029)) (node (lf 97926090784102505085681668) (lf 936849888300892192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407143297191) (lf 3539325)) (node (node (lf 6509830173) (lf 1103486373316771876) (lf 6509830173) (lf 6509830173)) (lf 42336231399437) (lf 2056419) (lf 1409068)) (node (node (lf 103915460010125) (lf 1130517868833275972) (lf 103915460010125) (lf 103915460010125)) (lf 14295802005) (lf 9445881521099197104318) (lf 123159932829786))) (node (node (node (lf 13221798021) (lf 9371981937213971415130) (lf 13221798021) (lf 13221798021)) (node (lf 17114325175) (lf 7674566187574735667212) (lf 17114325175) (lf 17114325175)) (lf 9445746397716005126304) (lf 3342673)) (node (node (lf 153933775552532) (lf 1130494775867523092) (lf 153933775552532) (lf 153933775552532)) (node (lf 7822338331541218279556) (lf 828755801064947750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121032805) (lf 100066027552796)) (node (node (lf 12013887651) (lf 1130512369261789222) (lf 12013887651) (lf 12013887651)) (lf 8117504253868195217548) (lf 7986798647) (lf 136350985551916)) (node (node (lf 1958055) (lf 1103512764549021776) (lf 1958055) (lf 1958055)) (lf 2040021) (lf 3178765) (lf 112163071557696))) (node (node (node (lf 112161730035853) (lf 137999044263944) (lf 112161730035853) (lf 112161730035853)) (node (lf 106115557171361) (lf 7010483405318030360596) (lf 106115557171361) (lf 106115557171361)) (lf 13134568226422339960868) (lf 3539297)) (node (node (lf 15944730714125) (lf 1130507970141470742) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 882809992917844030) (lf 40136939708425) (lf 40136939708425)) (lf 1630362445313294378) (lf 9150449837458353291292)) (node (node (lf 6912663591) (lf 1130534359763107882) (lf 6912663591) (lf 6912663591)) (lf 53331750395977) (lf 141303956300009) (lf 116560447045686)) (node (node (lf 20669939748) (lf 101165807435784) (lf 20669939748) (lf 20669939748)) (lf 1810525) (lf 3522841) (lf 8043735289215570313288))) (node (node (node (lf 1812127763) (lf 138001997414408) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 8560009908611962896406) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3252619)) (node (node (lf 8117414155484147122316) (lf 1130517866014703642) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638077641) (lf 7674737355146901635140) (lf 15638077641) (lf 15638077641)) (lf 17114718439) (lf 8412697168098940895260)) (node (node (lf 1400875) (lf 134702926594110) (lf 1400875) (lf 1400875)) (lf 14295916691) (lf 2007277) (lf 1572928)) (node (node (lf 135802505339063) (lf 1071953475719790600) (lf 135802505339063) (lf 135802505339063)) (lf 15101305037) (lf 3244337) (lf 8412670172889455689804)))) (node (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (node (lf 12953559213) (lf 828743704692031500) (lf 12953559213) (lf 12953559213)) (lf 1585320401457250336) (lf 3162439)) (node (node (lf 117108525670533) (lf 134702523580428) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 6494001601647080685604) (lf 117111747289283) (lf 117111747289283)) (lf 8781695141208057757862) (lf 7822194192156302082076)) (node (node (lf 123708011454621) (lf 1103509463061299236) (lf 123708011454621) (lf 123708011454621)) (lf 100344827939109294114897932) (lf 1859763) (lf 7822338316140471222316)) (node (node (lf 8707655931444491223180) (lf 1130534361507938372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1827015) (lf 17249018049) (lf 139652607492186))) (node (node (node (lf 598025) (lf 9371972933313251541088) (lf 598025) (lf 598025)) (node (lf 175926223028256) (lf 8560081960708442816524) (lf 175926223028256) (lf 175926223028256)) (lf 15504023779) (lf 3424597)) (node (node (lf 10404368998033204142098) (lf 138001058529300) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8412670172896167501956) (lf 882806693175001126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 128108608659657) (lf 116558702215196)) (node (node (lf 6778298403) (lf 1103503965637296166) (lf 6778298403) (lf 6778298403)) (lf 8707854109071898083468) (lf 16712130743) (lf 119858981978166)) (node (node (lf 4362477613) (lf 1103512766159634536) (lf 4362477613) (lf 4362477613)) (lf 136354475966664) (lf 3162383) (lf 9371900858127027437632))) (node (node (node (lf 1140957193) (lf 134701314785288) (lf 1140957193) (lf 1140957193)) (node (lf 141300197695649) (lf 6493992585651732906004) (lf 141300197695649) (lf 141300197695649)) (lf 125909316706469) (lf 3457381)) (node (node (lf 10478164982626875768844) (lf 1103496267982045206) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57729796874309) (lf 909834889216999492) (lf 57729796874309) (lf 57729796874309)) (lf 892973) (lf 8043699236229295472668)) (node (node (lf 15503646887) (lf 1130511270421233712) (lf 15503646887) (lf 15503646887)) (lf 123709085556937) (lf 2089211) (lf 123157516910646)) (node (node (lf 1499191) (lf 792723697592205320) (lf 1499191) (lf 1499191)) (lf 6241869853) (lf 3326235) (lf 119860189937736))) (node (node (node (lf 10403094675) (lf 138003608223752) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 8560172038198548529174) (lf 14161584323) (lf 14161584323)) (lf 128108608643271) (lf 3449251)) (node (node (lf 4228128799) (lf 1130494776672829472) (lf 4228128799) (lf 4228128799)) (node (lf 6107553867) (lf 8781695128555888640080) (lf 6107553867) (lf 6107553867)) (lf 974899) (lf 8412724189696705167388)) (node (node (lf 1417261) (lf 1103489673596534846) (lf 1417261) (lf 1417261)) (lf 14698569923) (lf 1941693) (lf 123158724870216)) (node (node (lf 100617327796375) (lf 114361557975048) (lf 100617327796375) (lf 100617327796375)) (lf 14832738461) (lf 3473717) (lf 8265123241897275113548))))) (node (node (node (node (node (lf 548899) (lf 9371954907919625748556) (lf 548899) (lf 548899)) (node (lf 9076653869361651925142) (lf 936857579513495560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12913288357932668928030) (lf 3277119)) (node (node (lf 14161207443) (lf 1103463281961631756) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 936849887898239002) (lf 15235375299) (lf 15235375299)) (lf 135805324288199) (lf 3219847)) (node (node (lf 4228112407) (lf 1130514567882424352) (lf 4228112407) (lf 4228112407)) (lf 13691871426) (lf 2023669) (lf 9371972895929856196636)) (node (node (lf 97318390292645) (lf 1130517868430622782) (lf 97318390292645) (lf 97318390292645)) (lf 1531270608053633044) (lf 69826438225983) (lf 123158993305676))) (node (node (node (lf 4630618117) (lf 139652204838996) (lf 4630618117) (lf 4630618117)) (node (lf 69823350956063) (lf 7674512144379207122956) (lf 69823350956063) (lf 69823350956063)) (lf 123710025113761) (lf 3162443)) (node (node (lf 1252030385236402194) (lf 1130525561656688652) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 117111478853765) (lf 828759099465662500) (lf 117111478853765) (lf 117111478853765)) (lf 66527500755045) (lf 94568469331996)) (node (node (lf 2886000675) (lf 134702523793446) (lf 2886000675) (lf 2886000675)) (lf 121509793849485) (lf 2007253) (lf 8043735273822407524396)) (node (node (lf 1450151) (lf 1103509465343000646) (lf 1450151) (lf 1450151)) (lf 2023575) (lf 3252619) (lf 1867876))) (node (node (node (lf 9887797121270329483268) (lf 139653278580836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106115691389105) (lf 828744804740546580) (lf 106115691389105) (lf 106115691389105)) (lf 1035953273856082082) (lf 3440987)) (node (node (lf 119857237680274) (lf 1130534358286712852) (lf 119857237680274) (lf 119857237680274)) (node (lf 1468229558850871362) (lf 1044936279760633894) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 136355080093896) (lf 1277980)) (node (node (lf 125905692565637) (lf 1130500274902138922) (lf 125905692565637) (lf 125905692565637)) (lf 5302214727) (lf 16577781943) (lf 139650191573046)) (node (node (lf 12886352044) (lf 720657306387382280) (lf 12886352044) (lf 12886352044)) (lf 52232909840411) (lf 3326223) (lf 9150593972437638709312))) (node (node (node (lf 5435957257) (lf 138000520839176) (lf 5435957257) (lf 5435957257)) (node (lf 9445602264933595480224) (lf 855785094202769428) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9003074085041039229092) (lf 3162479)) (node (node (lf 121506840682645) (lf 1130494776270176282) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595147973) (lf 1071965575314260038) (lf 128106595147973) (lf 128106595147973)) (lf 15906676909) (lf 9371864809538799108124)) (node (node (lf 3288653833) (lf 1103496269726875696) (lf 3288653833) (lf 3288653833)) (lf 1728595) (lf 2056429) (lf 9371981917422762115126)) (node (node (lf 11437512784544503578662) (lf 101166210138120) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6241820701) (lf 3211559) (lf 125357748158536)))) (node (node (node (node (lf 1597573) (lf 136353133035596) (lf 1597573) (lf 1597573)) (node (lf 136902151184567) (lf 5534689831825006821388) (lf 136902151184567) (lf 136902151184567)) (lf 17114587355) (lf 3440961)) (node (node (lf 1220629) (lf 1130491476795719692) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 882806692772347936) (lf 55530505183301) (lf 55530505183301)) (lf 131407143526567) (lf 3441021)) (node (node (lf 6509830175) (lf 1130496975964553252) (lf 6509830175) (lf 6509830175)) (lf 1679437) (lf 2023651) (lf 8412535047308448284716)) (node (node (lf 97318390243469) (lf 1130512371275055172) (lf 97318390243469) (lf 97318390243469)) (lf 14295916693) (lf 9445881521099734106334) (lf 1736788))) (node (node (node (lf 13221601413) (lf 9371954915616207143002) (lf 13221601413) (lf 13221601413)) (node (lf 12953575607) (lf 828747003226963980) (lf 12953575607) (lf 12953575607)) (lf 15101206689) (lf 3178833)) (node (node (lf 1543675913) (lf 1130485979774369812) (lf 1543675913) (lf 1543675913)) (node (lf 125907840311429) (lf 1044936279626416164) (lf 125907840311429) (lf 125907840311429)) (lf 8121032807) (lf 7822239228152575868956)) (node (node (lf 15235063971) (lf 1103489671985922086) (lf 15235063971) (lf 15235063971)) (lf 130306155323533) (lf 8121147447) (lf 123156845821996)) (node (node (lf 1564843) (lf 1130534361910591562) (lf 1564843) (lf 1564843)) (lf 1108007568218308758) (lf 3350935) (lf 2031736))) (node (node (node (lf 94568470126724) (lf 137998104625160) (lf 94568470126724) (lf 94568470126724)) (node (lf 141300197744817) (lf 6051252713483388846100) (lf 141300197744817) (lf 141300197744817)) (lf 13134568226422340206628) (lf 3440993)) (node (node (lf 1286173) (lf 1130494776001740822) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 8560081977201117233194) (lf 1646665) (lf 1646665)) (lf 7449894955) (lf 7822284264148849655836)) (node (node (lf 125355399856260) (lf 1130514568553513002) (lf 125355399856260) (lf 125355399856260)) (lf 7449731143) (lf 206716307161192) (lf 8412634131997808754742)) (node (node (lf 12282388643) (lf 1044916484389896200) (lf 12282388643) (lf 12282388643)) (lf 9224371956933029675210) (lf 3293463) (lf 136352327729216))) (node (node (node (lf 1543675923) (lf 134703328296968) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 1044936278552674324) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 3482023)) (node (node (lf 8117288054694580748428) (lf 1130511268944838682) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14027399365) (lf 1044949475108126800) (lf 14027399365) (lf 14027399365)) (lf 8523735143) (lf 116558702215196)) (node (node (lf 7046832165) (lf 1130531061630828592) (lf 7046832165) (lf 7046832165)) (lf 1745107) (lf 2105581) (lf 119859653066816)) (node (node (lf 101717107957911) (lf 792726996127137800) (lf 101717107957911) (lf 101717107957911)) (lf 14832853197) (lf 3195179) (lf 139651399532616)))) (node (node (node (node (lf 106663500726404) (lf 119860995244116) (lf 106663500726404) (lf 106663500726404)) (node (lf 16644513974) (lf 6124985642184786214924) (lf 16644513974) (lf 16644513974)) (lf 53332689952801) (lf 3178821)) (node (node (lf 696341) (lf 1130496974353940492) (lf 696341) (lf 696341)) (node (lf 97926681079912863791333380) (lf 1044936279357980704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805189808295) (lf 3359103)) (node (node (lf 53330676293661) (lf 1103489671851704356) (lf 53330676293661) (lf 53330676293661)) (lf 51132727140421) (lf 2056403) (lf 139649520484396)) (node (node (lf 130303739076749) (lf 1130525565414785092) (lf 130303739076749) (lf 130303739076749)) (lf 9003002017000365523092) (lf 17249067233) (lf 126458467762266))) (node (node (node (lf 882795696851353733) (lf 139652607492186) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 139650863194294) (lf 8560027917512914272268) (lf 139650863194294) (lf 139650863194294)) (lf 1859683) (lf 3277139)) (node (node (lf 153933775536136) (lf 1130496974890811412) (lf 153933775536136) (lf 153933775536136)) (node (lf 8412634141899923931268) (lf 828759099599880230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258185) (lf 105563585773596)) (node (node (lf 15235113123) (lf 1130514568285077542) (lf 15235113123) (lf 15235113123)) (lf 8707800064226900869260) (lf 17114800375) (lf 139649520484396)) (node (node (lf 1958079) (lf 1130534362313244752) (lf 1958079) (lf 1958079)) (lf 1843401) (lf 3195149) (lf 9150503900445091135552))) (node (node (node (lf 918828892453707908) (lf 137999446966280) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106115557105825) (lf 7674566191972782178324) (lf 106115557105825) (lf 106115557105825)) (lf 128108474425541) (lf 3375461)) (node (node (lf 18143888187405) (lf 1103489670912180246) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 891817192172601406) (lf 57729796874311) (lf 57729796874311)) (lf 1941613) (lf 9371810766343270563868)) (node (node (lf 1324114369164140578) (lf 134702523875376) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 101553310987325458780586000) (lf 17249018041) (lf 8265123229802647207990)) (node (node (lf 20669939732) (lf 1044923081459761160) (lf 20669939732) (lf 20669939732)) (lf 6510321755) (lf 3195163) (lf 116561655005256))) (node (node (node (lf 3422773267) (lf 138002265882632) (lf 3422773267) (lf 3422773267)) (node (lf 5570617411) (lf 828753600967917590) (lf 5570617411) (lf 5570617411)) (lf 61029808136231) (lf 3375481)) (node (node (lf 8117414157133615890572) (lf 1130525562596212762) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044949476249747652) (lf 8560181070686570725444) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17047609574) (lf 119857237147676)) (node (node (lf 163830185680930) (lf 134703329247300) (lf 163830185680930) (lf 163830185680930)) (lf 1794259) (lf 2007261) (lf 136352327729216)) (node (node (lf 101717107859607) (lf 104465953177608) (lf 101717107859607) (lf 101717107859607)) (lf 15101304989) (lf 3309873) (lf 116561923440716)))) (node (node (node (node (lf 2483101701) (lf 9150611997831264501844) (lf 2483101701) (lf 2483101701)) (node (lf 12953559197) (lf 7010429357724455305228) (lf 12953559197) (lf 12953559197)) (lf 1585320401323032608) (lf 3211591)) (node (node (lf 85771907383428) (lf 1103486371706159116) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311491) (lf 828753601907441700) (lf 125907840311491) (lf 125907840311491)) (lf 9076843046387410583718) (lf 8043555121041219354652)) (node (node (lf 12886220956) (lf 1103512761596231716) (lf 12886220956) (lf 12886220956)) (lf 114912724082885) (lf 1728691) (lf 8043699245025388494892)) (node (node (lf 8707709976289488486540) (lf 1130514570432561222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 2023647) (lf 17248821441) (lf 125359358771296))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (node (lf 175926222913568) (lf 882806691430170636) (lf 175926222913568) (lf 175926222913568)) (lf 15369789635) (lf 3490133)) (node (node (lf 1270064574955225115) (lf 1130507970007253012) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1630279) (lf 891813892429758502) (lf 1630279) (lf 1630279)) (lf 136904835915977) (lf 119857237147676)) (node (node (lf 368677) (lf 1130525563401519142) (lf 368677) (lf 368677)) (lf 5436465227) (lf 17114783975) (lf 123157516910646)) (node (node (lf 3288702993) (lf 666609712007053320) (lf 3288702993) (lf 3288702993)) (lf 1794139) (lf 3211535) (lf 119859653066816))) (node (node (node (lf 3288473613) (lf 137999849668616) (lf 3288473613) (lf 3288473613)) (node (lf 141300197630113) (lf 8560027921910960783380) (lf 141300197630113) (lf 141300197630113)) (lf 130307766132933) (lf 3506533)) (node (node (lf 88521223397525) (lf 1130525562327777302) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535120437257) (lf 936856486981271620) (lf 44535120437257) (lf 44535120437257)) (lf 7315693645) (lf 8265060165114212745244)) (node (node (lf 126456052375714) (lf 1103490772168654896) (lf 126456052375714) (lf 126456052375714)) (lf 123159329734856) (lf 2056411) (lf 9150593966940080570422)) (node (node (lf 34638307680295) (lf 101166075904008) (lf 34638307680295) (lf 34638307680295)) (lf 6510321749) (lf 3391773) (lf 9150566955237920948296))) (node (node (node (lf 12013707411) (lf 134705744510984) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 8560226081394077073430) (lf 15235326147) (lf 15235326147)) (lf 128108608643239) (lf 3473785)) (node (node (lf 6375612447) (lf 1130496975696117792) (lf 6375612447) (lf 6375612447)) (lf 6107521091) (lf 811091) (lf 123155772080156)) (node (node (lf 26941055131685) (lf 1130511271360757822) (lf 26941055131685) (lf 26941055131685)) (lf 14698569875) (lf 1810621) (lf 1638472)) (node (node (lf 105015642742935) (lf 127555697704968) (lf 105015642742935) (lf 105015642742935)) (lf 1826911) (lf 3506485) (lf 8412697194487219961932))))) (node (node (node (node (node (lf 1161964990027153412) (lf 125358016593996) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 9076626847213796245654) (lf 1044943972181000200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12913288357382577569822) (lf 3309887)) (node (node (lf 12013756563) (lf 1130484879725854732) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 1044936278955327514) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805324288167) (lf 3375485)) (node (node (lf 6375596055) (lf 1130517866417356832) (lf 6375596055) (lf 6375596055)) (lf 14631403723) (lf 2007267) (lf 126454307012636)) (node (node (lf 97318390292621) (lf 1130525565012131902) (lf 97318390292621) (lf 97318390292621)) (lf 12544200348022960848916) (lf 1720444884563640414) (lf 1671244))) (node (node (node (lf 4630814725) (lf 8412724223781565628506) (lf 4630814725) (lf 4630814725)) (node (lf 1432179870104207390) (lf 8191020978444014092300) (lf 1432179870104207390) (lf 1432179870104207390)) (lf 141302345490593) (lf 3195211)) (node (node (lf 12282159251) (lf 1103512759985618956) (lf 12282159251) (lf 12282159251)) (node (lf 125907571875973) (lf 8560081973902582349860) (lf 125907571875973) (lf 125907571875973)) (lf 57731273498697) (lf 9371720694350722990108)) (node (node (lf 11208532131) (lf 138001058676774) (lf 11208532131) (lf 11208532131)) (lf 130305886871693) (lf 2023543) (lf 8412670155297269645356)) (node (node (lf 1564849) (lf 1130534361642156102) (lf 1564849) (lf 1564849)) (lf 14967005383) (lf 3260675) (lf 139653278580836))) (node (node (node (lf 95118293049477) (lf 136354877866086) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115691389089) (lf 8559964871516177481748) (lf 106115691389089) (lf 106115691389089)) (lf 1876069) (lf 3277151)) (node (node (lf 14631010459) (lf 1130491477466808342) (lf 14631010459) (lf 14631010459)) (node (lf 15503794375) (lf 1071957877524906022) (lf 15503794375) (lf 15503794375)) (lf 136355080077512) (lf 136349911810076)) (node (node (lf 94569074278532) (lf 1130507971483648042) (lf 94569074278532) (lf 94569074278532)) (lf 6375989323) (lf 2023607) (lf 109963377180726)) (node (node (lf 1466419) (lf 738671705165299720) (lf 1466419) (lf 1466419)) (lf 12765570287955625001034) (lf 3162391) (lf 9371954901322555981888))) (node (node (node (lf 3288604689) (lf 16443179016) (lf 3288604689) (lf 3288604689)) (node (lf 9445602264933327044768) (lf 882806691967041556) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9003056068993060733092) (lf 3244399)) (node (node (lf 103914654638221) (lf 1130496975293464602) (lf 103914654638221) (lf 103914654638221)) (node (lf 14027399367) (lf 936859785516154954) (lf 14027399367) (lf 14027399367)) (lf 15906480301) (lf 8043735265026314502172)) (node (node (lf 7046832167) (lf 1130517867491098672) (lf 7046832167) (lf 7046832167)) (lf 6107603027) (lf 2056413) (lf 139650191573046)) (node (node (lf 11437512784544503578646) (lf 936839987327189000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6241755165) (lf 3227943) (lf 9150611991234194735176)))) (node (node (node (node (lf 1335443) (lf 139651667968076) (lf 1335443) (lf 1335443)) (node (lf 12886417590) (lf 5682263784414951669772) (lf 12886417590) (lf 12886417590)) (lf 139653010940122) (lf 3506497)) (node (node (lf 1946329107) (lf 1130493675819008012) (lf 1946329107) (lf 1946329107)) (node (lf 55531042054213) (lf 891813892027105312) (lf 55531042054213) (lf 55531042054213)) (lf 127008828350631) (lf 3473789)) (node (node (lf 53330676293663) (lf 1103478676735262756) (lf 53330676293663) (lf 53330676293663)) (lf 44535388921925) (lf 2023635) (lf 100067101294636)) (node (node (lf 130304007577765) (lf 1103492972534120516) (lf 130304007577765) (lf 130304007577765)) (lf 14832804037) (lf 9445881521099734106302) (lf 136353669906516))) (node (node (node (lf 11074183301) (lf 125358956118106) (lf 11074183301) (lf 11074183301)) (node (lf 140200686117047) (lf 7674539165976971395084) (lf 140200686117047) (lf 140200686117047)) (lf 17248821409) (lf 3211601)) (node (node (lf 2214780937) (lf 1130491477332590612) (lf 2214780937) (lf 2214780937)) (node (lf 125908377182341) (lf 8560226089090658467876) (lf 125908377182341) (lf 125908377182341)) (lf 7047274569) (lf 8043600157037493141532)) (node (node (lf 12013854883) (lf 1130511269750145062) (lf 12013854883) (lf 12013854883)) (lf 130305886822541) (lf 8523800679) (lf 125355869110316)) (node (node (lf 1958059) (lf 1130525566220091472) (lf 1958059) (lf 1958059)) (lf 1843413) (lf 3449251) (lf 2080894))) (node (node (node (lf 112160656171140) (lf 137998641561608) (lf 112160656171140) (lf 112160656171140)) (node (lf 141300197744801) (lf 6493974571253223391252) (lf 141300197744801) (lf 141300197744801)) (lf 13134550210374361710628) (lf 3490145)) (node (node (lf 18143888236565) (lf 1130496975025029142) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 1044936280431722544) (lf 44535120453701) (lf 44535120453701)) (lf 7449698347) (lf 8043645193033766928412)) (node (node (lf 1026915284114751620) (lf 1130517867088445482) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7449862223) (lf 25233924214) (lf 112162400469046)) (node (node (lf 12282388627) (lf 101165136265224) (lf 12282388627) (lf 12282388627)) (lf 9224371956933029675162) (lf 3408153) (lf 112163608428616))) (node (node (node (lf 1812111379) (lf 138001863180296) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 8560226080294565445652) (lf 5033730115) (lf 5033730115)) (lf 61029942616135) (lf 3359091)) (node (node (lf 8117414157133615939732) (lf 1130512368456482842) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128107132035269) (lf 1044957171689521246) (lf 128107132035269) (lf 128107132035269)) (lf 8523735119) (lf 9371900838335818137628)) (node (node (lf 7046733833) (lf 1103512762401538096) (lf 7046733833) (lf 7046733833)) (lf 14698586323) (lf 2105565) (lf 123158187999296)) (node (node (lf 105015777091751) (lf 101166881308680) (lf 105015777091751) (lf 105015777091751)) (lf 14832853149) (lf 3260715) (lf 8043735291414593568844)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (node (lf 136352328261814) (lf 6272559594774731063308) (lf 136352328261814) (lf 136352328261814)) (lf 1585320401457348688) (lf 3195205)) (node (node (lf 5704491029) (lf 1103478675124649996) (lf 5704491029) (lf 5704491029)) (node (lf 117111478853827) (lf 8560172043696106668064) (lf 117111478853827) (lf 117111478853827)) (lf 9076870068535266394310) (lf 3383707)) (node (node (lf 6510092321) (lf 1103490771363348516) (lf 6510092321) (lf 6510092321)) (lf 44535388872717) (lf 2056371) (lf 105564659515436)) (node (node (lf 6936768500368374268044) (lf 1103509465208782916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1728711) (lf 17249067201) (lf 1785946))) (node (node (node (lf 139273) (lf 125359358771296) (lf 139273) (lf 139273)) (node (lf 1581121) (lf 828753600296828940) (lf 1581121) (lf 1581121)) (lf 827491) (lf 3375445)) (node (node (lf 1269787) (lf 1130500273425743892) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 8560081975002093977638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121032777) (lf 109961632350236)) (node (node (lf 8338730055520019054755) (lf 1103496269055787046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8707854109071898132620) (lf 16712130791) (lf 105565330604086)) (node (node (lf 1071961176731369638) (lf 1130531064717836382) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 2040033) (lf 3244301) (lf 8412670166292385923136))) (node (node (node (lf 253969) (lf 134701180551176) (lf 253969) (lf 253969)) (node (lf 106115288670369) (lf 8560009907512451268628) (lf 106115288670369) (lf 106115288670369)) (lf 128108474425509) (lf 3391845)) (node (node (lf 10478164982626875818004) (lf 1130512368188047382) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120453641) (lf 936853188446388286) (lf 44535120453641) (lf 44535120453641)) (lf 893029) (lf 9371846795140289593372)) (node (node (lf 15503515811) (lf 1130507971886301232) (lf 15503515811) (lf 15503515811)) (lf 12396576851988690042896) (lf 16712016057) (lf 8412697182392592056374)) (node (node (lf 169328146415636) (lf 747687700647411720) (lf 169328146415636) (lf 169328146415636)) (lf 6241869909) (lf 3277083) (lf 9150539933640156676168))) (node (node (node (lf 5570256915) (lf 134704133701640) (lf 5570256915) (lf 5570256915)) (node (lf 13356277955) (lf 936849887629803542) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3408249)) (node (node (lf 2214846491) (lf 1130534358689366042) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 8560226106682844512324) (lf 1663051) (lf 1663051)) (lf 974947) (lf 9150566931048665137180)) (node (node (lf 11611234467) (lf 134704134553680) (lf 11611234467) (lf 11611234467)) (lf 1728707) (lf 2007229) (lf 139650862661696)) (node (node (lf 105015642841255) (lf 107764488110088) (lf 105015642841255) (lf 105015642841255)) (lf 14832804045) (lf 3391797) (lf 9150539935839179931724)))) (node (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (node (lf 12684992669) (lf 7231790286609372577804) (lf 12684992669) (lf 12684992669)) (lf 123710025212065) (lf 3227975)) (node (node (lf 116558702747794) (lf 1130507969470382092) (lf 116558702747794) (lf 116558702747794)) (node (lf 125908377182403) (lf 8560036937906308562980) (lf 125908377182403) (lf 125908377182403)) (lf 9076870068535266164902) (lf 8264916049926136627228)) (node (node (lf 15033704604) (lf 1130496976098770982) (lf 15033704604) (lf 15033704604)) (lf 130306155323595) (lf 9224480056518695862450) (lf 8412634126500250615852)) (node (node (lf 8707709974640019669132) (lf 1103496271203270726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1826967) (lf 1157564758855778496) (lf 1835104))) (node (node (node (lf 42334217805837) (lf 136354475212896) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115691421881) (lf 909828289194442764) (lf 106115691421881) (lf 106115691421881)) (lf 15369789603) (lf 3539285)) (node (node (lf 1270064574955216914) (lf 1130514567077117972) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1468216364308684866) (lf 909828290939273254) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1117020816129425608) (lf 123155772080156)) (node (node (lf 827429) (lf 1103509463195516966) (lf 827429) (lf 827429)) (lf 5436465223) (lf 2089207) (lf 125356540198966)) (node (node (lf 4362477585) (lf 738667307118723080) (lf 4362477585) (lf 4362477585)) (lf 52233044189211) (lf 3244303) (lf 9150566950839874437184))) (node (node (node (lf 5435957261) (lf 134701583253512) (lf 5435957261) (lf 5435957261)) (node (lf 7121298999747529801888) (lf 828753600833699860) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 128108474179749) (lf 3539301)) (node (node (lf 88521223397517) (lf 1103509462121775126) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259970569) (lf 1044942878038360132) (lf 57729259970569) (lf 57729259970569)) (lf 7315693613) (lf 8412634117704157593628)) (node (node (lf 3288653861) (lf 1130512369932877872) (lf 3288653861) (lf 3288653861)) (lf 123159329734856) (lf 893021) (lf 8486529194683838267446)) (node (node (lf 34638307581975) (lf 1044925280483049480) (lf 34638307581975) (lf 34638307581975)) (lf 6510321741) (lf 3473693) (lf 123158724870216))) (node (node (node (lf 14161191059) (lf 138004279394312) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 828750302701420570) (lf 13624729795) (lf 13624729795)) (lf 135805726957799) (lf 3506553)) (node (node (lf 2080595991) (lf 1130500274231050272) (lf 2080595991) (lf 2080595991)) (lf 12175256455500821782594) (lf 811059) (lf 9150593952646429409308)) (node (node (lf 26941055131661) (lf 1130512370872401982) (lf 26941055131661) (lf 26941055131661)) (lf 51132995625029) (lf 9445858999802391134396) (lf 136352864600136)) (node (node (lf 135802505322647) (lf 891820483057057800) (lf 135802505322647) (lf 135802505322647)) (lf 69825498701915) (lf 3522869) (lf 119860458373196))))))
set_option maxRecDepth 524288 in
private def p20239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f9a114c3c512b626b459d81030b0a0efc0d2896300c601642e086690c0a191c114823704722414090841108090efe4ad83c5135a2f7c4a68b3b02060efc01b8058877f0f1449a8585099a13241df83c302061704334860517a208aa5efc95b078a26b459d8103035a06ac0d18981126a258c2c2806300b216f42e086850cd21754302822b0452076c0ef823704722f7c482811d0152033403580b897f316143d74bf78b0a156c3d7495b92b606a40d9896902ca24f25f9c33d04e62fb616b82c092b72fb40d981a9078a040c2ae8bf3163a0c1c5b5831d061609ac44c855b09ea11b45f585a5869616944ad489980c6016c44c495b8c3e0b04169892f02ca256a5fac94502ca247a5f9c1b303522f9a5f6c1b303520f142ae8be7163a0c2c1358bec97e318b41ab4bed97da2fbe49c816512cd2fb65a88beb92662fa60b2895e97cf258c5f2c16512692d4603282d716a12f8e0d7894c97a710b41b148a5914a2dac4d748a991522dac4da489f930e261444f83c517a52f864a88895129e0f145b5894c9207269c4818b770686034445045c58b8a01625efc8dd078a236259cc55d167125fe2ae897f130e2c741e2898097bb2e641e28950880f16142034bdb861a0c1a478c8f111ed2f6606886b685fb000c17e80be97af0afc169899a975f09ac13c8baf057d2dde5bb89a7068a26b25eac5bb00b12f4e5b5898092db25b4240895e96cb2d944d54bcb88ea2f2a5e8c1e103ba1a1a338c68b0ce2140a5e7c02f01392f361cd897e97970b4c1604b3b869e2cea2f8c6490be12ef60948bbc978704045e146198ce618625e4c14d178f04a40ce4bc580f22d02311c6090c452f0e11380b90c0e19242ec4b7996f201625e0c02b031204a40a34b4d80b22d3405c4bbf976208f25dec18502f12eee599807b01e92ee60dd823c976f00240654bb583422d760d1819e915f2d7410248ad82a2157445780b1015e2ecc45648af82a2157446380ad115e2ece03d80ca96ff06345bf4bb18cf218325d7c2d311d915362a68bad8ac219dc34586889757156c1228234975314a42a64b878aba032c06385690ace003c004807b028e063407a4923970e248a321c68b0c8519ee17483608cf319ec33c45c38b860162469c8eb02a2234a31cc68b0c712e9e23684f4974b05e434ac00f1665162e34b86950b1523c647384cf11e12e8e0d8890d124e05944344b119622214a5d0c07b166524360da8b8e911f24344478894973f10842074b8f966e2e1c0b281b1035a21845c7855d0a26142c17b8b1d171a2e762508b9b88ea1ea25ccc55d129a2c744a54b97899e21825cac12508ea05522f3c6730bcd2e4e031805d10992e460af816510b124360c1817f12192e3e2678874971b157443a8b1d10e52e1e59b81b1170e07c40d6891f015215740088b8e970f06c45c68b370aba23345c380ff11ca2ccc0d68011123e2e3e18584cf12692e36031885c970f06c44668b87166e2e342ad8b8f11f6091c11a81db0b912e3e057885c971b15741a4834d126a2c744994b8780d601cc5c34b8b80d201625c4c42d02412e1e59988e49143157458e830711420c844d04b8580ce018c42a488f82fa223a5c1c93508ea26725c0c6850b69224e49c8b6b11252d1e2ae88e511e211d458e88ee8d0f140c2b086870cdd19562268503168e19525bfc02b00992df634285ec96f7046c1344b798b761a0c2d94b7786920d344ce45ad8c4601642d685c48b4b16945bac5bf00b12dce1368b7180b20b042df8b6f8ce6187a5b6c47516d12dae2ae8b4496d309cc1624b6796b623fa5b2cb1d134517d62fa834310f1172602c85bf0b4a172405245f596c601642e181c10b5716ac2fa4b6380d2018c43c4b6181c62cf22e3c6830b8d2d7e33485d696bb06c41034b5b81be2d225abc1a716ad2d6634285d496af15a42b28b55835a0672218c30d0aba156c58e83230642269c4cd89b5067e09b41678b511372103c208843096a71a0c30d4b51867e040c02c85bf169f169430f82be969b175434285bc8b4702ec2ea85a3169716f402c4b498aba031a2f4c0790151172e2e586690bd12d1e34b866e968b0c841834b438b5617aa331c68b0cc52d060f880a882a3157459f41498292002c0a84b3f8102032a59ec02900992cee2ae834b068e2ce64d38b1d13592cde0d881a7128225c40b28882966b0034009814696671574065463b87ae18ea097c12f0262147a598c3e1022610622c5c5290b152cbe33b85f78d1617da596c12d00292cae08b823a8c031a5c30045f98c721a2c32545af8bf208ec2d7860c9653075458ac561162a17e231dc3670705174633d863a8b6316c42e84b278cf617e2592c21d0afd2c8e1fb84e305520cc220bc4170c9b19e433d864c9643002400882b2874f0eac1d3808a963f01f404e4b1d84fe0c2a58dc09d001e053258cc55b0b2e2c5e10d857e890b0b2c23dc47b090a147a32cc5610cb22c5633d868c825b04ac096851e96270fcc19d4425884a0d8a218c2bf06aa186c341862c885710c4215857e962321d41e2887a883f047408f859d083e15fa585c27916152c3e13b82ca961b10942074b0b863a0c0a584c3fb043e15fa320c3c70ac21904343c6970d0d2c1e2a6844d160b19dc32bc68b0cad2c0e03f808901dd2c0633a8aff8d2e1a5257ec52d0a9d0dce1b883730029) (ReplayFast.packedGroup 6 0x10140d38900880b15742ad8b0d034e26121adc34d057a15742ad840f06b609ac13983bf1706101416143bf8aba0c2a1adc34d0aba156c20782c508ea246217dc0030352262417d8475034e24aa17dc0050aba156c2078411000606a44c482d702e70d34161861b0d0618b41ac4003800a000c030805b00ca0d6c031827502e615742ad840f05f62dac211890686b715742ad88a3161a223217dc55d0ab606a417d8b0d120a133c48442fb9352133c4da42758aba156c47f8b0d12cd05ce2ae855b02e62c340d188fc82e7068c4a740038ad215742ad8565077e05cc00182f7163a09d417d835b034a257c21888a1036600f40bf8b3909de067438a4431868606cc59c435b8aba001458e893306b606a45f4435b8aba2c7417b80b70ad2159c2ad8b39068622844d0803d161a240c07886c485f709d40028003069a0cfc17d81b30aba156c20781a908422fba17dc55d000a0c2c13c855b081e0c1c05b85690ace266c21888a9136a0b4c586835b121203c45ec42758aba00142ad8003081e1044185827904d60c1c1868b1d077e040402c85bb0b7e1a0c33985b30c5a187c13a898d003e0bec49181a512be1694450817f0089169616e835485f7000c2ae8005061609e458e855b081e09ac08080590b7e19cc30f827509920e7c46b4275913e0afc16984211325000e002800304ea1b2c17d800284eb15742ad840f068a0cfc13a4003877e001400185a50f57133c365c39b133916960018005036e06cc002855b124613242d281a90c8313d40b2816912d916964d383ab11c1132608085a4836f0e6c4d34003877e040402c85bf0ce6187c2de8685000a0ff42ae855b036e133c207840500060afa202c2d704eb10844d440038baa000c13a80b907b6132432041b7836e10140d989ac880b040402c85bf0ce6187c2de86850baa00142ae855b05fa06cc44941b7880a2f9c1df810100b216fc339861f0b7a1a142ea81730442156c17e81b7174e0b12202c405035226b2202c10100b216fc339861f0b7a1a142ea80050aba156c17e889f081e06a421089b4877f0404002855d077e2c743d586cb035606bc0d18beb069a1012365c55d061609e42ad840f060e0bdc11080b70ad2159c2b18b9912920d3419f82d312a6253c5b58b0d06b6225407881a911fa0994068894504721b2a3d5c55d061609e41358b1d0f5606ac0d781a300b216fc339861f080a2fac15f82c505a611d449747ab8aba0c2c13582f7173216b43d543bf800a223c1df839b16ed0efe080800500b216fc339861f077e06ac4a688a50736252a452c1ab04e61eae2ae855b081e0afc16b87aa913f0b5c15f43bf914a001444f81a3077e001448fc91f12470e6c499491f87362fa21dfc10117ce01642df86730c3e15742ad8273077e103c15f82d71233108449c43bf84e601642df86730c3e0efa44fc10100b216fc339861f129a247c5b6894b0756227a452c005111e26b417d89530356250408080590b7e19cc30f88a5134e0eac2d288e0914b15742ad827311270afc16b8b9f1369223e0d9888f0736224c1a28be2911f040402c85bf0ce6187c447889302020eac0d7891f113f16944674893835e252a447c55d0ab6103c5f18273057e0b5c0d787ab8842253a2d2c0730453077c2e4400592b608a444787ab000a261c44981a70b49001644f81010009227e02d8065114900164dc889f0aba2c744d1834d00b216fc339861f124624f44b480050297156c27687ae800b01642df86730c3e16f434285ed058205c40b5800504da26dc48c8175132a049c22f803302f6052a49ec55d163a227c4dc89a3069a01642df86730c3e0694491c9b913460d3449e847505851eae114895103561eaa44fc55d163a268c16982d7132a2c2c4d7488f8452223c4d54893836224f2447c95b045226e444781ab1125223e4ad82291372223c449c4cf12a1223e11487ab927a068c2d2c16512d10efe23a82c48453256c11483bf0b4a223c3d5805b00ca06c444f47ab877e256c11485a5111e2cec081855d00b216ec2df86830ce616cc316861f124606c44ab897f11261eac44f4923834a1692449c55d05ae0d5c18682bf04d60c22447c103034a2fec0d28bf7167601642df86730c3e16ec341862d0b66157458e855b134e25c4449888f0f5d224e2ae88a90f5705fc5ed83c28b4b08a44ad87ab0b4a018c02d8065113e069c5ef45a592b608a43d589890aba0c2c13c826b163a2cec08180590b7e19cc30f8893034e2fac2d284751245224e4ad898912fe24ac5e5897c8f571574185827904d6142c58e851309422cec081855b17a2016402d8065114222a42c287ab08ea224a5e8c55b17f216fc339861f16762f5c4d349239246249a447c2d70aba0ffc15f835504d60c3418443bf877e223c0d581b1128d223e1df888f035a068c5a8c92b02ca255a4c4cb371311223e1df8947034e2fd21dfc22912b62cec08185690aba1594183830b061a004c006826b04f20efc0d581a517ba25244a28b51003e0b4c0318be100b200f42dd819d0d0616cc30a8045052a223c223814a877f0efc0d18bd097f7018c0328bdf91322dac4b34bd192b62fdc20244cd81520eb2202c94102ca25c21dfc95b077e254a1e1c01900890efe2c2895b0a1615741148b1d0a2612842ad8bdd123e11d43d54229878a08a44c081b1034e)) (q (ReplayFast.packedGroup 6 0x14842ac45eb85ee07822ebc00317191756001887a8b83000c43c45bf800621ca2dec00310dd16ee001885c8b6b000c42c45a1800621522c1c00310a11326001884e880f000c4264405800621fa201c5950afd03b6271857e81d703b42be80ea8757139c0cc42c589ce0cc2115c5c9014a100c2e6825f0455099e1c880a284bf192430342398ade15f4130417384ce15c412f40598c1218a200dc1e10036000c11c887510d62d2406e80cd16b60544001855d0ab621944288b93109a213c0828021058a01042da86850b7a05cc02c8879068e2c3443d42c5800605ec0bf8ba510c108e600d81510006214442a8ba10156213a0eec011057106fe0018868837b04fc583401b803602e60d581b30379019e093814c80370da417e800310ea078405c8067003606fc2118120837f15742ad8b0d020208dc21881bf09a2000c42e85f502f605e40948b90837f10c40018b968037000c43a81e10172000c00d885d086213440df8bc1172106fe1a484d10202000c588887b172601642e086690c8e101a0dec1dd0009019e001887503c202e400184d1037a2154001885d08620404033834900b216fc339861f0006132442883ab16da21ca0dec5630ad2078413280b9000615742ad888310aa2c4443d82390b0a1f0205cc1af0037000c43a81e10172101400284d10aba156c5868101000621741628b1110f604941a3801b0d0a16f43018059037a06fc3b641bd820208dc11381db015201ac05f85d70cd217bc0de817489a3000c4324405817215742ad8b9f0809132e2e08058880b158c2b481e104ca000c2ae886510aa2c4420240b983c202e20b9c33d171502e6080800310ba21e4430886500d20cf409280590b7a170434286690baa17b4302817502f605fc0be884d10b200ac0b98b61109e013403780cd017105ce080800310aa05cc11c822703be0e7c42841738ac6159c21980030aba2c4443d887902e62152218c00311050da6001885285fb000c43541e18346078217dcb79008906de00181b6858b145c285820b0006157442e885110d62c4417d41e1800a06a40eec00310ea06de267888280eb000c43a401b8c4e17541e280030aba156c03a886a800b2184001c0030362006c2ae8369000a077200dc00303620014001801b035a06d417e8b37058a133c5f2401b800606b40da8686800b069c001c003000a234c475855d019601ec05688bc800b0014001801b036e06cc218855d163a000c0f0855d06d2000c47488f700c60d3402c85bf0ce6187c5d783be886310c41cf84d0836f00140db801a86d3032c1adc011061506de00183bf00222ccc0db401b80360d6c0d586870aba032c03d81510996006c1ad81ab0d0e1574065807b02a206ac2c1435b800a07742ae80cb00f605441ad816506d1160e2c185a1099e16ea2d0c0ad1169160e2c188e08997236405688be85fb258c4a284cf12e1006e0d9800500360bf40a8855d019601ec1b4855d000a006c17e8151019601ec0b2800506b7234405688b685fb000c17e88e4803706cc1ad815109a2001426581af00362f9a268c0030aba156c08280fb0862231c211840e899701840318b671131006e13983450aba032c03d815100b216f434285a1058a006c1b4c8cd015a22ca00dc55d019601ec0358125000e006c0b288b6858b1574065807b02a20b121adc1b3000a077600181b791d2000c0b288e4800b000c2ae81a9036e23ac4c480cb00220014267830b1301001600281b7834a000c2ae81dd036e2c740f0c30b11de004406541b783ba06a428b850b09a2054410581a303c206dc3d58369129907860d181510ab607841b4835b126a23642c281df0ecd0da62ae80cb00f6054426782c5916a02b446741e18aba032c03d81510c8107760d480030aba132c17b830706160c34008826b04f22ccc47688f711ca2d1c00f82d3069a0b1430d861d0c421a0c34286490c2a16842f582950526068c00184d7086e239c0928b95000e05a40b081e103ba0da432a44cb8aba156c265840f0352134421188ac89a3000c4728687177a058447144cb8352000c2ae843109a20bdc185801104d609e459988ed11ee2d1c169834d0582187c33985bf00b2016c2658b6b1115134628581a9057a145426881a30d0f000c478464191c216ee05688c48b07133c46744d182a20eb2265c00300c2016c032890711462d6c4794431820a042446e815111e910562d68bf2880b08e43b6435b8aba2d9217ec55b0c8101de08080f7080a01da17dc1df0e75000e001855d0f2d01de0808103130d01d617e879b017a02fc17f84cb09a2160c1f3807700ea1a1a13ac6850c4d05ce20a8792800b068c4a34003800a000c0b9806100c6019420281a704e905ce0b981b105f505ce0b9800505f6069c48f42fb82e600140018bcc82e700142ae855b081e000c0b982fb036210c217dc17305f6000c002855d0ab616ec4c4834d06b6187c33985bf00b203dc13a86cb161a059447d46cb8a160af428984a1173624e2202c55d0ab610122ddc173000a15742ad840f000606d4218c421130910164c28b0d120105ce2ae80050ab6103c2088003067e0b5c0b981b313120d6431886730c3e052c161417385ae0bec2ae80050ab6103c2088003080a26240a58172880b06d45a842fb834a000c00281a913120d3417d835b0c3e19cc2df805901ee) (q (ReplayFast.packedGroup 6 0x186a5a6cbad0aa1268e0808b4c807f138401f441580ca1052462c351118924ce16c89a2918f149449944a5894a231a341c05f0d050bfe19e82fe93130fec4c443c380b60f0a4a5c5971295247e08d891e929708bc4a54b65801e00240a646898a7e1a225adc12702b92d4628d849c968f04940aa4b41881a217259cc3d716712cee26c84d7100d2ce61f283e30db5231616b89e88fc71f9c46287e2965f0dbc1e74b1f8a3e09ec58dc44300290bfe137830f05fd2c5e24082ca96270f2c2074b1181022d02350c13d027e1a82586c543092d2c2e136833f09222d3c2db4b07823e24ac08e4af587ee0e52579caf30aa10e061eb836707012bce33b89f187ae0d9c4f84ad98b0e2c042a74a7184a20862459c8b3083929261e580c4945f05d42f885c293e318e41c049af87f226ba4f4c9e905ba0b7c57c49e995e60b8457a49cf81ce15fa4c5c2df131526e628c8394936f0eec4dac3f7135f0db41ca49a385aa268a12cc43b08c5094612c8250935b17fc0ec49ab8a962cbc0ea49a98b162ea24d3c6770bee23a24d1c2d11401268621b84d70899267621d846492bf257c4f4499b898e131421d8468932b0f2c065449f8bee076224dc49f0a1a126a4c9c2d315b9112e225855091170db41fb888a931b14a42c3498989ce012c19d49878cee17dc0e944538282137c229498592fe27e24c0c3dd083125fe16b82dd15b11f063e0804292fb139458c453b8a76083447e497189ca15fa4b6c095071125a62fd81d292cf02ac4e7496392c602bc0588a4492c729440568a7092bf057c4f848a3843e228a4adc5f703a9255e1f7857e92a700ec4e9495182ca0584552494f887612724a6c323060709e4181494b8a82163a323c0ff0c8d252606f804c928f0ddc142851e928b038444f4941855e00bc234493d90b21542328c68d036a194249cc285060924d604880950dd5112e33b8657089524ce1b6892f8a8e147a495c59d162d248e21b844a91c713e427d88e2923f0fd421948d98a8208bc46c491986ea0f3415d83ac91eb10ec47a489588ca118c01988949213087c273804b0339241e14c82a70029077600481dc920b088c11d4055805a0152481c9e515760b4c55e490188760b1c24e48ff8a6e23f62cd855891f702340eb48f787c2186a47ac4bb08c523ce459841891e30fec19b48ef94a229240688a1a91db07542ff86810a9d17ee30b85fa91d7072404881d491d307240ea48e7886e1132472c3df0b51238e1c188e183aa23762ff863e91b3165c2c8447988f2147a46bc43b0a3d234e1ba83d091a303540678a2e9127224c1c048cf805a014209ac133026a147a172c27705c923360b88ac4918f12c43f448c5895612943f2458b8b1619d245fcb050a9522f65d68afc8ccb091c33248b7878a0bfa45ac02f014101062d98040916718a430148ad810e032a454c03308be05322efc4410a8a147a18dc46909c6139402a40d9869a11bc160403f87ce00fc18d85df01b122960c8805081cb098c072857e91470fec02580f49143166c2bf489f80f6030a04fc0a30012027a15dc27f05950ac6158800d057522660168323112b09e415948938c4e180a447c3ff07aa1062446c36f0729222e15483949107151c1d6487f8a8e08120f3c1c90446079a43dc2a908d121e608d826290eb10fc00a46458c8a17441c148738a52153a302c357052a1814317486f8cee153a432c86503a921ae04d839490d310fc21e801490cb13ec2a7486186de0f3242ec375079d21665d8823a8c372eb42a744d3886e134a2efc61b0bbd2156004814690a70fb41e84851805a013a427c307061609e4589484d805e05323e0cb810c39171e2e385b28f57148c0a6479b87ea03d23b6c37507991cee04080c28e2b139c19c46cb86ea0fa420483cc8d2f01ec06e80c28923017c01283170089122e24584910a3d1a4e222851e8d230fe42bf428385060a0428f468f84f60aca12ac25d04aa15fa172c2e5059518ce319800f01390946128857e8d1b14fc2ca840b0b211a2e1ea85a88d13165c2c7468787ee15fa342c26d057d07fe0ff81f90a3d1a0e18b80428ce704b40a641958aae131a0c9c195032615fa124c249043119be124857e8cdb09dc159466b80260ad2334c62b17e116360da858c8ccb076c107419b84da0b020cbc19b0af6065a330c32b00a1196e2b0827d8c2208ea13dc27d04f6147a32ac02b032a0cbc02846518b2a14fc205858c8c9f01e45e746498aae1312104c5470405080610085110411191e03980a4845704241154415868a1052242c27f0909169603285a48c8300bc58d463d867e2fb231ac003162118ce01781468beb1a2c2fa45dd8d161772315c68317a9189634186648c271a0c31246118c2618422ffc6130bfd178e30985e28ba7184c2e946298ca2193a313c6510c79178632885e08c3f19b4330461b8cda18aa30bc66d0cb5140e34b85028c13182431946078c9219aa1b5c66906d5181634286168ac31a4c2b046038d2215822fac6890ac117be34785608b531a342b045038cde140a1b5c63506d5001e2d480068b4f169c00342278202089a2f6c02f163d119629184648b27156c2c9458f8ab6163a2c6c55b0b1916462ad8590879f15741e743d18aba0f421e6c55d0799118e291846288d7148c23544678a46119a234c52308d10e5629283948ab3) (ReplayFast.packedGroup 6 0x1062662c22f0429330e1108c1691eb0a8c27288f488370f745ec41198d02184433f86290232106c034823c9983025c4744af785a62bda65fc3f91649275605680ab13a932b628d850d040d31ee27289b908d1306e0258c7a923f167448f46e998361ba25cfc4e7173d248e26b892290f7138c43d496787d2259a63bc3ef18ed0cd62728cac81cb08740724333866a15e4199453d87b216a2279c53d09e6163a2c9c1a90b2532f604888ec997704541f08418997313644064cb78386068265ac0a7040d323e6468c8e9967143c288808a996310f414f8462995f11ac232843d0565081628d850d04091e6e10e811b0f35224e33b88930e3532b621f814308c932ae07a80f100f622d2654c1cf0195329e649801498bf151c62f4967881221724b1c96313a6259c4e54ba397461342652c29f06e20e523c1c7830f260f643c2478387aa0f7c3c14bbd8a862ef264fc55d193d328e2688ba30035328610c8202993f32344974c77818231da497c375125d32765dd857e8d0700943414c9b810202a242ac00f10a92eee5dd80f0993309e400a4c97861210f413c8468992b0efc00d41e78a62079a649c3ef06fa030418283d099231514646851e98fb31f43ba4c0f822e2ee24f7c3df181d25464f789dd12a22a724fcc2d505c227e2647c54717791d963b2861a991b07346464661805a1982644c1ed0a3d31e61ba8c7893df32244f74c8d839e005256cc52915b1322e10c81be991305ac0af89e4990f27f45678165158932162a38379039e147a641c04b11e127be55a895113dd32060e8827a98ff00c40504c7d84461d0a03ec07d00fe147a63acc75156a05a44f74c7b87f61c5263cc3ef07990a1e1bb828698b3072439e4c5798b20f7462b4c7786fa0f3a63ac16702e22792639c1a90b1d129e253884698e3151424c4c6f902a0f643fa462f852231ba13ac2750c5d31be14787d0978701bc5e1496992d2113258dc5430a3e11062208b1a98db0a6c1ca458b8a52162a635c37708822fda586c06906ad2c1628d8b0c8c27184c2d9486f8a5a21ba473c54b160a239a3e7c291051e1f3a5f2c1c917c931a604a8bd58b522ca42e88bd498cf136c26b872e98cb0f542fa436586ca19c2329c5d30ca511de0a9847698c703bc0788c618052028262fc3770a3d31761a987d498b700b40794c0f86a6303a62cc81707c6200a62bc3df0fe9315604a863a98a706cc5864c5183922ca2627c43b08cd305e1fe85908fe3305c3f84417882e153a38dc4d909b61c6a4f8c05101e52046005801305651fc63f883df07aa1fba3f8c7f107b22042449c9f1187513e627c889291af148c46b4c4d987a2d32625c4db0e511f7e25b87de83cb072429681e48ecb14a4296852b0ec9312609080ee8e930f7c1ea8748988f0c2c19c4c45850e0052621c2790609310629488ec8e47136426d8722987f136c39a4c3d89b2136c3904c3b89b21ffa61bc4db0e1d0d961b28501186d30e626d872c97bb138c5ee4c3797d20e523aac75507b21d2a61ac12d028d30ce1798362986304f4602496989f625a224fc49f0aa12e2e1f08b8a984f04f46134c2f812204442d7452f87fe14ba616c5450886147a415cc2d10560f6c37f4c2d87aa0f8437b4c2b807602d2614c5190a1e30a23acc0e107291d5e3ac83d50ead30a60ac84a0984f14a45f94c2580620ad2593c61b0b5213ec5934c238a9e04e424f4c2183922f4237dc6fb07be0f8436f46fb90020f9c37d4805984220141f3870098430f7c1f086e4920b04544824c1f87d60dbc60ec033005e0e52374cc1d07aa0f6c3744c1d90220f8437348bf89ae22fc4914c098372302260dc3e51835196632c8922983317fc60c4c1b87ae0f74378452f89da14bc2c3486f839219c44374c1989f6074a60bc3d707c60f743fd4c15812a2f62609c3e5180530462828507092d2386470838890eb11ac23282ad10e9303e08b88b291af151c46b4987930e2bf2606c03d01b5302e31f85d301693026085823c980f0504602c1c903a526b64d685608e3f135c26d84d90e3d300e04b8bd89803300460186d907be1ba2601c3e107ce1fc2600c3e307ba0f9436e4bff8056013a32dc1150cb5197632e865f0bfe189c5ff81d697b3238c5ec45af844616ba5ffc501070d0a16142844497fb02dc42e4bfb84fe0c124c3c1c9130d2fe621d8bf78a86147a5f8c55b17e12fd60ea81c90e7d2fce24f854e97e314fc28f486b87ee0aac4354bef8436228242cc22310b12fb64cd846a97d7004400680a097d302340ea4be78392075a5f2c09503a9166629085990afd2efe5df854e89a7135c26945898a62088c2c44be38a8612825f0c6270cb92f7e142827908c52f7615088f497b702040624bd98a9e2f5e33b8b6d8bee18e45b64bd58a020e0a5e8c9870aa116be2d788e8979f12e421d8bce84b312e412c4bcf8a6e125a5e6c4ed0fd12f2e276881e893f127c33b4bbd86f2147a5d8c0a706f2022a334c0690cd106f625981bc975f00340a648a18a422282326c64d0aa1162e2c5854e84fb09f431f4bad8bfe07524d3c9a715f92e9e31f85ff11d1216642c8afc973f0ab45ccc14508d1208e385809710452c9e59381d4972f17d433b8ba8972b025c5c9c389171b23740ec4b8b822a035a5c1c1150f992de621d891896ef135c40d4b6d870614040ea4b678a52)))) (q (q (ReplayFast.packedGroup 6 0x283c000834b068a289c51183cb0615000605f8a150c4a288401b8a0d00ae08a451584750002333a02bc0bf142a18945108037141a01ac02b815514322f4c0d481a3014a28ac50b85cd08ea3422114c0bf142a00dc506806b036a28740828228817f26f412f846d006e28340d28a1902aa06c450e810516ea2dbc0428a0f0112021c3128a21110e2214161854305b202fa1a7c4cf1445097e0d28a1902aa00dc50681b1143a04141a740bf8a3e11f45144085810a097c24340859432055412f8a2b017e285401b8a0d01fe1894510806b002206d40d78a1d142e077c0428d110b89097e05f8a15006e283423f8a1902aa343c12f447f8c4a288405f8a1508ea00dc50681a31a02285a12fc6250c46288205fc665017e11fc007825f0b8911fe3128a21069a11fa332c155034a286205fc46d0cca28a424180be8c470d342e2c037141a03fc03585c8817f18945108a2b069a00dc50680ff00d600440d28a1902aa2d2c2e28b590c4602fc1de830b16d2288a332c0b70c4a00dc25181b319662c1424b85190115189601b8a0d0c4a199450a8d0f83be333e50e89bd034e059450c4665937a199424481a5145205c450c4bd3806e28340d38a1d034a077c50a4665937a18940ed8037141a02bc50d8a1117a628540ef866514392f4e007815c8c4b26f43128a25199e00dc50680af17a518963128d07006e2834035810706821722667c9bd199e28540d28a1905d6089a667c9bd02d22c4e1758a288bb3069450a4487835228aa23fc1b314550d3e035800f0b92097e0ed815c844f05c451440858bb2097c2f8812503be05d40dd8226806f00dc5158081836628540d48b13143100de040847f069e2d2c01b89bc8103020450780851432068c50b847f00d600445ac80bf099e343a042cb13142a26f40078083010a221c44281711452286c0fa815d090e333a688c0bf068a343e1de830b14450e9e185830507da0f3a1a7c08301020d3c1a68a27074e288224ac48f092a147a614c1cd185230b2686c34316e9342e50e8109144e28740828a0d0202283c04080fb1422095c090840901952dce1678b729a132d0c5a34d0780ca26f2682c2cf0d092f4e5e98a109a070c741b0415580c626f2000c10503be2dd42e485e700020552680c1a5034e285450e812503be172e0aa85cb0c8d33fe0548a0c8ccf286c0fa8a0c8b872c4c50a812700d2199c5b78607069a33fc23681b10b8628740828a0d02ba07d450d4cff85ae0d341614b1382ca26f24cac31d188518961cd8a268b0302044ca41fd867e07f4333862516de18b41608b0d04d60c3418241fd80d20cfc278858119fe0b045b78631161a0d641868411060a2c4c0088a0f020203fc50e8a0d03fa02a267fc26b06160f2c507810103622872477c17113791dc65b782c288ff02045078103073e289a23cc47f08f1035606a88ee8e7f1dc4111873e872f0e841cb851e99fb31f43d84cd98122025434d40d984da0362033c52300cd1f0601685230a4a09e43e04c878a42086443349dd93ba2ab4562816113f92776643816902c62772643ca9d02de27924f1cc75190d276e0b1816913c119161b38645078d275e111873c9383021c06145558aaa278c4e089d70aaa278c4e089da93c715540b6816f02c6278a4ebc16713ad2fde16b82cf14052d461b68bf696130f8c30d4383812e3362049c36701260e0a54dc091164d2936117868c93db139c584465b87c2196a4f4c4a305b227a24e1c111012229324e0c16902e205bc54d49bf938227b44df817d138527b60bf818113b527662888b50938327044ec818313d921d6271887499f7004c00881d099f3138c23149b987ee0aa44dc887a975b13641f385f48cbf248c45f865f09f62eb267bccf70d7e0f7435d4cf787c20f943c5485380220dec061885299eb157c647c4b3191d20b641683db07ae1aea416c6bd07ca1e22201c55b08051e4e416879307c21af2416c3db07aa1afa37cc6f907c220b2679c3df07ce1afa5ccc4e5055e2e62678c04f033d33be21f814310f5023e0e5808f03a933b61f085f4936321f44d882d7134933ae032806312c91cae09f813d0e5533a627f81d299cf148c29084c696a70c841b0461596a618523e0c323057109ce02f827306221f0232cc4d70cb1339616385230a4212a2671c545041514ce0d4894a88ef14cc23b4cd987ca2ca2348c525043e1a42335c00b0cd5323e09f84f6956f139459a4a9f89ca11924afcc8f002915562aa895f13bd15562aa816502c22a9a2aaca9f02d62ada124c555049128b6093884c81ab035466c8a2c99c3138c235407f80f601fc1e74cdf87f20e5206ac0d5145933762cb82310b21336e1f285f4945b28c40678a2c99b3034c53f44a999b212a2386c13f027a1c3266cc4ad09662102254c8430952211a66bc4b5108533561ec86f480fb01f404e40bb80e602ea669c21d01e133462a484c6999f11f428f4ccd96920da2640c0091901053e0198015053e053a640c011056927260098011190125a621d84b908c91f1e0b789c88dab25a43e381130da925a608b81110e01239e1f58b4089ef239c27b8968829f00cc0a74ccb87c223ca664c51912720f42663c3db0be931e60198c989493103463c49cf81d2273a15fc4e7038909ce1a28273057d093e0408a488487093c121857e965f0fac5974c17982e) (ReplayFast.packedGroup 6 0x15a40d381b11382030c454800f001214c43b48485029a15523b4c2c7050914c62bb857d10ba087c4e088a90e76151c10d81b1040e0dd41e6888304fe10ec01b82ca83c715c4253807f043e086c2be87a703c61ddc39b85310ed61ad404b81c9013e32f447487750bfa0ee41db87690ede048c0898a210f0329442ab8a5683c7157c0f18235013e048c17489d704260ee42ab8a230e8a1e8c3c086d511d2295c51085fc94470ba450f8a5304461d02510c55f0b6218a405a82e10839287e08b81110d7d275e091823514a2299436a811713ad078e11a83b70426078c39c8743143b0ba45ec41e3813e07241748a4514ca078c11188ed0f61286e1fe8bfc94331254103407f80fe17b626b87a4894f103429f84a683170ecc263407f80fe15f410f83b3075e1e9c1c9821b043e048c10c896280ff0dd410f857d072a062c286839d00fd062e2be83b1043e0ecc1ba83950f4e062c2f6821f0aee15a45cc807c8bdb10ec262418b843e086c2bd846b08c6062c2f6850d087608644578b5b13c5285e1828474942b151c64688ae942720fc5c1870a80ff2e6403f809c9423300c3624a0f875a0bac1718462941b030c4b349eb8e06206c60188428f4f0e7c39d885c8e7f1cfc3d349db86ea1034473853f10c21cec5fd83ac937b030c1e8409387ae024a322c3d70c8926de16a8bf6935314945a848538602214a4c2c343161923360b288cc874b0fcc1d24981867e34124b8c3f718d921861f58860929f038c22740c581ba031249ec55b0a16144c27a849d0aba2c740da801a925f069c64a48ff859e2c2a477c21b196d22de2b48bba915315744974887839a30b2140c27705020e52442c02f16590c8e016827906460ad2120c241049a15fa43cc98515c1211e3268b308fc7111c26045378a6e2f3c0d9894e897b12f447f47cf8876253c0d984968ee3045c4c0467b82b204da333c43b10f5199629189708c9313b4423463d87da138c180829d06710ade1c982b68c4b33ec14140a180620e4c59080a08c2f2a2c53a80af13c917be296854c882726a4209893c86af0cfc1ab444d8bde158430b85ff19d21132311c3dd18d117963e787d5051a1fd22ecc09b072631122e6c2e903b1170e2918b9f193d16661508ce08b1b165c6398260856f00c45f582b68b0b0f945ca433386760fb41858332894f16342c844a5868e22da243c0f1005203ba23fc02f005603ca23ac89f11a5031603d80c4889f00a40274085810a12dc2538842874b1414285847e868b04fc1a281d881b303641a685ac873321a4233434f869e2b2c558816114150d3e4ed89eb02de2a82155c2ab15e90d162fd844e863f09e418542ef8022003404e42e9812a024437642c3812a0244373417d85d6122415d40a5814a28ec51a817d14710b06048870a857f15b42bd826084bf29dc53580ad13f508a62ce821d10f1089e0da8b368407072465e41fd89ca11a20efcb151861066e2738c828307146c286820282af0d04084862a82ab027c4b140bf843a0992052c0a5159a060455340a5830605fc55140858fc612943f5408185d62c5a01bc3b9043100060008a15137a059401b4001806e05544de81b3035606c45158a17143a02045128343010a288416b88ef02d628a450981270b86000423684f10b0a133c5138a23115207f45b98a1e800300dc4778a290002192450d4085800206ac50b81b31456029401b8227137900064de803702e228a41758a21010a287c4de8037143605c451481b314560b340b58a13010228941a1826d00022d6c0fa8a0d169e02fa000c9bd0002221c442846d08fa18f402b8b6f017e2832040c037137a02040b882f31451020601b89bd044e06ac50b81b31456020451080a589120b0a040c081014a265451140a58356285c0d984cf145502164de816b1426049c4544081937a020401b808516b605ac5094085937a02945088a1b0aae10b44db835e810306cc51581ab0362287401b847d02ae021451182ef143e09b4040408588ea28aa040c46d069a05544de8001110e22140b58a13143622a450f82d305822dbc02b8b75020a283201bca190bb200dc5128a1901020d0c24340819432097c0cd8a17006e2894683808116ea179c5a381db0002069c50e81df19fd020650d83a5143100de50c8229145202140d28a150102068c50b812505d20d8c01b867b04be071415f817b063e17945be8174863f07144de888702c22d1c50981db0316286c2cc8210810308a4514808505d2020451581a3142e00dc18f867a810b08a45148399010228ac04282f306c200dc0d18a17063f0d1418f834e8b8b0d8401b836308ff139c49540858bb208a45148399144226f423f8a2305de287c1698a21045228a41cc847f14460bbc50f826d010228ac1a6825f137a0b045b781a70b8a2874508806101090bbe1778d028b8b08a41cc8a29137a221c4428161038a284c0c7818b085630ca23fc0811456068c23ac4cf142d0e960d38d0a87332884512833f137a0b5c683825f1436069c685877116e90d16443888504a2286a12fc1a5142a11b40d48a2b034611d450b8a2104be0b0e15d834e84bf2c4c114c9bd02d217620cdc1a3143103ee19f82cf033502fe68381b10366287451581051a1902960578666810b03ec5ba405781520e641d28c88806f0d841f98362800300443128a21010a)) (q (ReplayFast.packedGroup 6 0xecc37640d781ae055432540d781ae055631c8c5481af0f543b883ff044a1b22022c52d1355008e01c80230f3d007608980b50166035c06d841d00ca007432383190089008e10d877300fe087c01c82130ae2008c35e8793143e055411082fb11da075429385290bfa088c36442fb89f607242a786a90cfe151c3148419111e0ff42c886c8804701fc10f80390f26084c08a8023047a2efc30584fb12b5008e08a8155044215c4011816d17e6076429385290bfa18a465d83fd0b221eba011c11502aa2c9c0bd8551093e19dc33f85dd0c52035c06d8cbb083a0404011805d06820c6417d427d8976267211dc4d90fe90896325860b022e2cac6618418844718a460b4213843e024436241cb81221b4205ec1ab034a065a045c4d90f0d00e603f821f076e0ebc01c86c7105a287435d4039817a022c1db83af076a01fc10f81110122084c617882d044a00e43c787890a52153c6208bbf0cee19d433f8501039617743218aff0b62036c059805d045617244c68349078d00e61128c2f012204445ec88e30efe1e6431d86370c7e2bfc2e985ff016a02cc0478039045617242c383490c89084e04881110426055411d87990c1618e431d40bd81160ebc1db8571017a088c1f2809717b21ec429f840b0b22088404b83e517b201fc3cc8111012e09f431d422384260884346879084270444048878f02ab08ec305860d0bee19e443240bd876e087c1d7807f017a194437740bd8d7a0f5c50e86c681170ebc1db807f043e086c04586cf0d9a1b4c1eb8c1481170ebc0458c130ed5022e1db877480ff087c10d807f0666022c05e86b5075e0ce40aa821307ca1daa109cb670ee905563dd87b107ca2a6a05ec08b075e087c174821f0672022c4b3815500fe1cec2be83af076a02f420485770d9221cc62086770a02071c0e486bb0d6e18e41c286a9051e151c4548b790d8102f6088857d075e10241ba8b2707ca209443985af18821a0439c81c70c22151c441823b123208843b4408b8436087c199807f0116149c2a18547017a084c1c183cf089623dc35486c3044622f420984ab07621ada225c3cf0436087c03f83330116151c10987370d6a0f8445e43cf8706086c10f808b0a8e1f0c35f8c2f0e790e0e10f83390d92022c2a3821b043e0ce403f83330a4e084c101874484270ce43d882130dfe1f14617875c842731f43ba865b0d8d02f604585470a860ccc10d821f00fe02f419c82130d8e1aec1ee876484270ce41f085f50c161d9424240bd8116151c10f807f18b21afc1c1878a811702f42be837501160f3c1fe821b043e0ce403f86c90daa332c3d140bd817a055619987ac817b02f408cc21b0ee502f62be837501160f3c1fe83330436087c1de81550f3e0f844398ad90b160464277822509962d7c09180bd022e086453f415580fe2d9a045c155011601fc10f889f16ce087c2be844b07c20f9c294837519ee1e141d8839511161dec14482130f39112e35f83df0a520dd467b86b907620e5444586b705121b04109c4b1117d055604585770ad20dd410f89c10a3e10d444f833900fe15f40aa880504261c041ee86ef07620e5444586d705121c14258844a842720141ba83e107ca20641d8839511161f84144883b012212c432f41558116087c19c807f15361b22045c21f02aa0ff4199821b00fe1e843ba808b0d8d055610f873b04260ec410d8123066608640aa45318f0a0f8435c42138afa087c39d891904260dd41d683330436170c10c85308b87087c4e040458b8e0112298c5770ad22862242c7430f621dd448286c68427086c10f81230666084c44f873b12c50ce62b884a686670edc10f807f07661214199821f0afa0ecc67b807f0c0618a42b085e304361dac3c582e906710cce1d98332890b1afc31186ba867332ec50d8b8a866733dc1748bd4863b295c4e28171149d081652b89d514e5078e28d88ae81170454665407f81160ee40f1807f09b2087c29841e3843e15f404581e30a8e086c2bd8339040a1304150831d08d2146c3d385c2863b022c15085690aee15f410f88530ae215ec0c982f30665081610d821f03c615f42bd8485040a234c18e85ed08c61e9c28d876f8a8e170e10c88ae840b151c10c8204890b022c2f6857d0aee15a42b8857b054216640c9833a86732f742f642058e762704457417d80ba0bea045c5ed02fa102403f83bb0afa087c3d3817d081201fc1ba821b0af6027c091808b002210f442989bd040a2252045c21f00fe027c0be84090afa1e9c0f1854709b20dd42bb85690ae215ec2428c8d193e21a4457808b0aae0f2c2e1819308b60ce43c345c3843e086c1748123013e1b143b981111386295c0b789c4890b15f410f87a703c6151c1ba8009028a26f4242851b115e0c142ab82ad19c1121610d817d0812087c091807f013e15f43d3857b08ca08162ab896282fb078c2a383750afa087c2b4857b10ba0f3439d888304fe17b40be83b91232235c3b7896882fb17b424283750afa0f340f1821f10ba1cec441827f0a8e08140be820b0a36170c5fd420586ea15f41e6821f10ba1cec441827f0ad215ec10288d7133a1dbe0a28c8c840b0dd42be83cd043e217439d888304fe151c10d857b0596283c10c82048ed315dc2b48495041514c62af82e90fea2f64406448583c60dd410f857d10ba1cec44183cd0aee) (q (ReplayFast.packedGroup 6 0x1c663a883db0d591b361be8b4c8cb708c4344459582360fd43cd807b19a515c63e48595103512ce2b68571033112b61eb86cc86fb0df41d884ac811f13b404744ad895a12cc0f38768895b0df425184f1095917760c68050895b196c0f384ac81af135406b8b3a8a9f153c5df86770372177460681a0896712cc40d46f38de60f9c38c476d89b2200a3b5c3db0fdd1bd61ea86dc8ddf1bd437745938b260992256c14f09591da60a784b30ec11d8e0e487648ebf304c35944ad895a1d8a278c2c70876314c278474b83921d02377c7f507ce1bb2372c52d0a561d7a35dc2e307591ac635886bb0dd513361ba8c7709991aae35583e107ce1d2a36fc6df0dde0f8c37246df87ca0f9c3fc46b187ca0f8c36f46ab8d560f7c35844f18a8624021bec37d09e11d7610f84e50eb91b0e36181988ecb0f9404b88e08ebb112c0d08047195d1d1e27380d68e8b1d1466a86e08e8b0f9c1ed87fe840714b41014743987a1e1c1ef88bc8e7b27a449989ff05b6281239bc9f913f60b6457046f38de60f6436f471987b61ff21bec37d0e32128c25b814f08762a7c09c87368e3312dc38c814f0e8e04f44c34739805a1e6a39bc9870e8d1c161f187868deb0f941f186e08dd30dd458d4595839214b457e8c13130e23b43408703027202343088595100e2cec5844339812a0ce20f3c52d0392025447640ab91d2079c05588588717148c22d838a8dcf087c33246d7853a33e2337c1ab0cdd196e256881e8c8f00ac01780f4829f053c1d8814f076a191a324c4d910150e6604c809b073108ae49c86d4829f13c40a785410ab61924291843b190a08ac1b688870cb61a1e14f86868cb710ec2518c4f08c62adc32d441b855233e2115c14f0dae025420d822b0fbd1b5e25b87d48dab10343b646d38a4622a421f8ca68d9f0fd42ce8b24844f089c1e6446189ca24aa0a7c14f075e1182366c3e30ffd118623084ad0f51118632486cd09ca12dc32484610faa1fb438c8095184d1b3632484a3087612dc23087d50fda02542948c2308c9053e0a784f10762191e0a786468cdf06940cc4647895a207c323883c89e312dc25687e8829f19240a784618a8a128c16387ce829f053c32486c90a46128c21d8a9f028a1394658836d1922327c23182a90612006c2a281b5036212620a7c6490876151429184a30d9a215459a86c906da196c2308033029e324406784f08cb7148c25184630aca15e432d423f847e19ba366c6490876128c2328c4f0aca1b2414f89a9039a1a1a364c54907751a1e21d82af0d0d1aa6354801a8d8f029c105438b8716147a361cbff03391b0664688c68d7f04d40cc46bd87d215fa35dc3e70fe51ae61b683ac8d6f121c0288cd288eb0fac23a46b58a4a15741b7851e8d5307845d146878a4a0dcc64846698a3a07ec1d6465f803a067a29ec199041e0672247cbad0a7a1b9a20bc519091e0eb21ffc52907aa0ffc20b465b910a0e52278c93d09e11926259854906f60ed4324464b87ca0f5c3794649906e15241bd86470762206a323c3dd182919162a489ea8c870ddc58d4637808e0ad2317c21f0c47012c1fd80f08c1b167408d80be8c1704d40bc45ed8a4a32fa2f1c597049631ca188c5e30bda0c441878a3c8bdb2b6c18b8a3e8bc72904573831315b9174e06580f28b9b02fc66282688b8f032c66945c3980a23a409c808d0b2916be4e482b4845708cc115459591463024225457d843e15f22c6cc9b1891162e2738b188b13139c5f74587835e06b42c7457d89ce012c0cf4531855e25041ca45278fae18bc3f344fb81ba0472278c15918e113be46e8be6852709b414944cb8b3a08745bd44b182be216a0b9c21502e512ae1f5888c893f1394348448588122462022c1c90089112e10f804b09ce0682210c39318fd104e0188c5a879f08c42c643c7878e282457b8af8878f23144db8a06877f1df41a98786870b18ec09c8b8c819f10fc09384648003000406980d114a9000600080cf14650e0e54c80ab14dd0dee1bd837d896612dc3f2437b99ae1faa1acc34309e10d260dd873286730be4322433386e60e5218cc26d05850bee62f895e85870d345b8422b8b2a13ca113c37d06f60052112c4d90dc1088e1a183588427089c00d420f805605320eac393013d0556210835c823333cc29840d78a4a1a1a047cafd1602162203fc3430cd1017607580f507de032a01cc6491091008e5998011077d007601187ad0436087c03f803902320ecc06b805d011e05ec37481150122048c04f8a51041e076c3c6862318aa18fc31c85d30bc617fc325801d0b99023e10f83b30dda087c08c80d700ba023c08b803b18aa0254605408f87721ada02ec07f043e1bd41d9807f102a035c08c807f0072087c02e821b012e04541d98123013e0ee43bc808f0f29035e01c879e8167237431d408f895e1e0202ec0230f5a035c0aa8039043e086c3b9805d07660ba202ec79f07661e3408a83db0c7618fc31c86110ba6178c2ff864b165608f405980db011e23a465d805d0455055603f821b0f7a035c01c807f043e086c0918829022202441dc83e102aa04fc0ec85fd0b6230ac3ed415582aa0ee42bd87d912d209641d9813905122e4c3e941558076055206bc07f043e035c37a41558766027c16189c481af00e410f86fd043e008c385821f0ae2086c368854301ae) (ReplayFast.packedGroup 6 0x1da6296837d0ed2152c33b85f7198208923b4c3c10dde22f2355c72919821a921e0c3af06fa1da435583c08ed314b43b4811982322d323b5c4e5034111d617784748ed31bd426c81c9197a1b8238ec13d18411c6e42888ee8d7b30f4366419b8336136c38d838109b21c72233c4c508cd122e2ce86bc88f3156c23c848b0eab0f1c1c5c2f50ef90dce1c584aa826f147c09b83728e9b319c5a64749818633221a4c3490f991c963da82f90f7d1c2614e808e8d2704b434944cd88fe27c2206c53f1492103426645dd80561772383c597046213ca335c08d01550cce26e874e815702ac19944d789ae210a293cae30e0e2b7a146c28d0a4d13365fd84cc8cb31964398427b8cd609ec222469d87021fd234dc83709ba200a2e8cb3d188d066e2a6854b167219dc33c819a8b5330045a64093972e16a42a685d10a5620cc41080930e110f6e34d83e507b61c9234dc69b07ae1a721eec79f07ba1e32368c7d105f21f72102c2050da227323a1cbcb10491cf62ae89568e6f210c26e880c851b0a3440e828b051e2022146c28d051e1fda35ec55d0d790f861f087fa8be317c44e9472b8bd2103c1d64717882e190a12ec56f04ba334a388c9fd152a02bc53c46fd8a22147417583ac8dd7131c37546f1897e194a325c4f50c962bc2238c4c708e1054630680f9921a134207bc0f701f20da40a885828dd70dec20246dd87362fec4304205840a02c40578a468c872ef432180148db30cc415d83c68dab2a5c50180af14f51b464ea89d08b2708c42c9469986ba0b6a340c68113c911ce01982b488e30b6c3be446f88de11c42398ae488df2af42378ac68d032af416b8ac08cc70d741e3460580b6018451845f18c0a2a4a0c0ca9d146e060455943c78e7a0f1a170c5c10b7a0b3c2df42db8be2198c17082db13ed198e4fe82dd15bd194e39b86528c2321e4308899313f5194e4fe8aed05ae2b8a325cbcd0fd9186e1a9880c8c2325fc16789f68c0b0b7454645f195da27ec16f8adc8b87194c05a45a784d213f60d3826289e315741f78664895b12b463744d390d21b02247c2af013612aa199c33313710f9e1ef83d907ce1bc2199c2a907ee138c6528c4700560ccc677804c8337066c3b586d888ef11dc1f383d90d3911de34c83db0e3910e6325881307b61baa201c3db07b21b72060c6d516820c04060801487a71acc609875287831bd45a643658e921d5211ec4d709b21d32101c4fd070d06e621c84ed08ed066e26c848e8277152426240ab855212aa047c4e313363382013c13f1809007e3a080ab06fa14b42a586770bee06e41d7819b003e02ac013837d0a92085c0918203152a04ec1dd84bb011d072e21d89a8827714b42a586770bee04ea0cdc0ab06fa066a00fc0ab004e0df4296854b0cee17dc00f83af03730ba4474401f8a92085c296854b0cee17dc0e58203003e0eec09dc4d30371007e0918a950a5a152c33b85f70396111c3408611059a04ec17882f305d613645468a9313a62a3c11e801f04da01a419f86048407044436841b98a5a152c33b85f70a5a23ac30d86fd07be0f0209dc52d0a9619dc2fb88e905d223d41518203087214b430d83d306c902ae09d837d0a5a152c33b85f701562f94618872881571dcc0dc813b004e148c1fa821f09ca100c1be852d0a9619d430086770bee2f94055437f8896068c2be41e7897613c20dcc13b06fa14b42a586810c2219dc2fb877317ca0dfc2e1823b18ae186a09dc3af0276009c1be852d0a96152410b86810c2219dc2fb8c0511d204e404689b903721d0c3cf41b987f2087c272858d12c6042c0dc823c82770ebc09d41b9837225440dec1ab033104ee1fc802706fa14b42a586770bee30c438b81bd027623a460282a9011a04e463d41bd8f86009c1be852d0a9619dc2fb88bd11d230141ef808d027226e43d94027804e06f40f3881a804f0ebc01340078a5a152c33b86630cae248c4d084d70bee001a2b8c4d7191d066e296854b0cee17dc0e540278a92085c1be85f10b4e0df4296854b0cee195c1d8857118ce066c2f789a1004e0f74395457183ce15c45bb8c8e8b4f0df42a482170b4e17c63be84c7007627f22d3c3b1037a079c3db443781360264434419b86fa14b42a586810c221c44607879c80e3262464c819a800f186c6038071000d0d962fb81c906c906f6296843709ae06f2138c13f1341023e1be852d0a9619dc2fb85a704e217bc047865119ed169e1be85a70a5a152c33b85f7075e23a4046888b0231169e296854b0cee17dc2a684d389b20f06474808d1116024437041cb839623a21bfc52d06fa1e7c3c6853706d7136c38940ab81562092047cbe5104a023c40f427197ca312a0bac4db0e2d04ee26c87b280e3135c57e86750a5a07241bf861a804f0df42f7852d0a9619dc33185f70cae248c4d08c07000f009c21b88e9027621bc1388071000e169c2f8836b078205d4269470785a627f237ac4d90e9d1b6e37a86da8da31b4408b86fc8407080c38344178a1a105a334c5110cd1088e03482228ea3176443a47198022324a36bc567116d176621e86d686e30dc44b8438d871a176229bc3dd0a9912e625c85368e0300340248031188d11d618284748a070df43f88b4c86ff10dc45f837f0a051ba62ae86e88df31be41ea83db0e010c7e18f801a8d5f1c641f283d70d5d))))) (q (q (q (ReplayFast.packedGroup 6 0xdf42a4811909ca2fb427280a1043e0fd45908c7f090a174a050c21f09ca0fd436584f1085e2fb4050889901e904663c68c3d0e0a2d3208ac78707b21e5a02ec37d00ba04541d78118822b157c26a805d075e00d461e864909b20074295822510061ecc08a80910a9d078e053821903c5024e2fa867709f2152a02ec37d00ba024a04bc54707d21e9c1e0405d8abe025a01ac035076201720f9c519086e337a02ec1b9045a08ec0e1805c82ef315c0458b4c80bb00d402e823b09ca08740cc81a1008e06ac0dc852304ba07f414c81f30606323400d817705f509762a3851b0d8e1dd211dc03506fa0ed40fb41ff86fa07de61e845c83e70a9c14c83a880bb00d41d881f306fa01746008c15047507ce1da8034812f08ec1e9809704490156157829f09a500d601a81c30a9207dc15f803500aa06e2072c3f90012026c2e9405580aa0c1c07288cf00a2026c4d740e583fe039459f8ca90a8e22ba072c3f9043a148c12e8cd301e6092c0f0809b013203940d28869035208040f983a317c6119a0ffc3f9043a095c66980f500af02640654055891e121c14f8bed114a121c1b7829f0e32123c43483f90dba0a1c233854517da15b4652855d03460874291805700aa1a5c1e5826303fe0eb202accd310ba092c0d28054890f123c1d4cc8d0da5015e38c848f10d20dbc2ae83f90a46095c1288cd303e6119c2a283a91922015c36e819b07960a1a15fc549057e07dc2728bed1642121c1dd43d387a608ea243c4e5043a148c1fa811b0d9e2ccc63142bf987a0df422e803503ee0d8415f843b123e0e6c0d2847783522f8a23ac11b07ea087435b42bf987a0df415f845d98ae2d3215fc0350a9207dc2628361043a16741fa811b123e16542048381114a0024065848683ef00d40e181f706fa171a0fbc3af006a070c61e809386fa01763778b4c806b06e4049843b006a087402e84e5033206840fe804703d20a7c0d58c8d118e13442da815f0b7507a62a282b304ee06ac0d784a080bb00d40dc809300ba152421d837d0aa219dc2fb813317da15941b689a903ee337a099c2af053e151421d8523191a1ad41818ca30d0e04cc1d4405d806a15240dc809300ba2fb41dd85790aca087421d85230996046c30681e911ae2c0c63188a90195017601a85230372024c2a286c9164208741fa84cb0236183463181e918fe2ccc02e802d0d1d00d6049843b006a139410d81a110a207f20fbc1c717d100d61be80350b8d04de23a84aa806b0ebc0dc809308ba00d4117894b11b20afc4ce848300ab0e7c1004035987a0df42d480930a4606e421d845d026e159415f81330752027c02a8053006a25440fb82fa88bb06e42a4845d149a0eea22ecc3d08ba3004366445d8372167409b857b08ba08b4132445d8372024c21d8523026e159409983a900aa027c2a28053006a3214211805703350ea60e6867a8337190c00a851d05920eb2099c545035a06ac0bc81af0c1604cc61483a919c5015604f837d1022015422e8179014a336452e8a6302d6273209bc093087630f41be846905122c84506819b0dbe1b32049c1b90a92024c23b821d026e13940cc81a1008e0d9c14f8c8d0356131454f850d0eea06b4363413788ee15240dc8093026e30f41be8551098a19dc2fa8399055e07cc23288690e321e0a0f9c565053e0abc22c86c0826f08741fc859d099618340f481f303de06b42628595026e0e6623385190732337a09bc5650a460abc22c813688ef152423b85368bdb06cc2aa453786fa14dc2e3cc3d0231165629184650a2615fa29bc3af012514b664b801a890b13145f6802d195d11de272871b17d9024e3648549012613140dc84cb0c1a07bc2aa438182360fd42ca85c686cb029c1e040938a9206e41b2838108ee119c28685230aca139428c860b098a1354526805306fa029404944778a920d94233850d070215e4664873b0781024e23b809287830fa4242438186ca04ec23543658372148c5908365043a0fd4265811b0c1a318c0f481f318fe2ccc39c868e86cb0d94272871a86cb0154590881106fa0d9422e8a0d02f2029423b8c4c86cb06e45268b210a921314232836500aa2044144837d02f2066c052873486cb0fa43a4419b8a522ea433b8639033506e60dc86f506fa1da41c0836516990e061c0840d07810e061be81b90dea1da41c0443586ca17d21ffc5970bd90e063a7875b0ece0f7c5cb436787f207f421b8c7a837306e43cf878707be1dca0f2cc3d0e5a239439041b9875e0f0400f853709ca148c3b88c9706fa14b42a586750c02079436786770c72087c0dc859706ce0a240fe850d0b0e070c0cc43678442140a0dcc37d0a5a152c33b84e503920d9c14481fd086a10ec0dc867086cf0df4296854b0cee18e41ff869c83730df4296854b0cfa187c0dc8367104a0e043fa41b9906a06e4418469d8d3a1ffa1ffc37d0a5a152c33b86390eee1fc44b6838186fa14b42a5867d0c3e205c40a81b907fe207c13e8c5c844308ec1c08c3a83cb006c11081e5037e2e445d584d08eef20d41c088248eeb1394434804711dd1dc629b877118ae1dce04588bc8ee30f041f7855d09ca148c495801e8a6f0df438e8769187a14b41be87290a6e1cb23b4c3c1003e152410a8229034e132a2f7c09707a7238c5eb854a87830f041e983c10dde0df43b4823b0bdd) (ReplayFast.packedGroup 6 0x1394201829d0b6a057c49781a082bf06ac2dd818702be13420a5c513173e15a42ae801309ca052c0cf831b075625340f0414b8ad2159c2ae85130a16139422f814b033a1c540d48b1d086216fc0d28b9d0b75052e0fe801316fe13942b3845f02f60cc40a5821f05ee333400284d10b82175c5b185bb08620cfc09281b505fa0404517414b8aba159c22f84e506622c7417b801316fe0a840d885bd199a134417e82e10bae2d8c080814a854315742b3845f09ca0cc458e82f709d6142c28984a10bae2e6c2dd421f836610c20a5c14b063103de07b85a083fb2dac0dbc01b000a01d40da81b68027148c10f804b00260ffc00988a3043e188c03d804b071a07f42b180131146087c311807b0096148c1508143053a18f460d88ad128d0a860d1844a83fb158c00988a3043e188c03d85230a1e14442868b9f084e1d440fe855305422c6c26244278026164a1c6c5610af9004e1c6842700260044006842d00e1109e1c6804b043e1394291842708562d5c64a442780961394478838d043e1394291884f0e7a109c63b814317690e3609084670a3e117c4c4859502360e341b145958a3e164e025821f1146188c03d8561828618f4065451f843e012c23a44678096139447785d9043e119c28f88a300f6188a28fc51f0386242228fc5d90a46087c0c281ad03563254076825b13c512960eb865d0bfa1144101c6270405100e29184690aca147a199cb650c8e0ccc201814c86670ccc0a44043926a15c441140198032016c021431384de0c4c021c4a50c26010a2a7c5710ec114de0a4852b1235051e32381468a5704fc09e87308a3b152438480348a330874291855b0b2e03b2281c13917a113e62b08c190a9913c61f285ee8377273c20f414583761f220a1c14502860052274caab13f6058456044cd862e12b616785b70c322dbc13680fb052a11b43f1448f827a1c9a19ec033005a2ed2187c1ab0a7909d6187827505fd0c3e19e830f0b490d5e1678356890f064c2664485824203d222ec4bf010a2a521a5c2a919c101764dc805c854f2af41a58ac2837706ec3974299854e0a6422e890680030004540800111a2292a23ac4e51769098e08f826285f7323400a82fb169210da233c335002a05143a8423b8a8e323411d801488bb029c50a42af89ca05141578bec87070e0c53e445389ca10fc0a18468889f223c2fc863a87d3151c1f44437839e2ec2209c36f0aba149460f8c34881711540f944038d2a318a1ffc3fb09c63272076c3fb01d90fa60e78cb485df0bbc1b843e7928e0c22134c56d0af609a21f0c3f90136104c66f43df907e0f7c40643d9907e186c3f54271826a33c2115c3e704e208ac1f042938c2a0a4a1e9c8b50ba50f061d88362875b0ca419586d70d9d08962a4821d04490ea61fd832f0eb108962cb822487330d9c442438d85e20bcc4c443878816046c2ce821d0b250d9e0098bae8667064c6554303978a2c4407742a38292001a0ffc30305460ebc0ff80350df61b32181c1ff006a1ac432242bf889e2ed2159c291070d0a8e01a8b3a83ff00d40ff427d829e2d32138c3e70db509762ad83fe84570f5420141e981320e3206cc2d101b1001e0f480070a6607a438381e9006a001c4a58549098217b2113c215079d088611080f0800f07a4118800684432ecc07a4007844207a41be80070b2e15240e18178844300d40f4837d000e156c38f822709d20ffc28182210701089e0f4837d081a001a112c21504c508860288bb708e9001e01a800703ff2cec647400783d2001c01a8a4d0df62d3434d88d907fa211c381400783fe088409f8cf5000e0ccc226400783fe001c110c0350df62cec5a641ff8ca207a20fbc13d0e5d07a61be81f703d2323c26e880e83ef07a401a884483d32ea433b8657006a09c43d241e5848a065a0dcc5fb08a505e610e821504c105de0da82648233087439e40358a9206e401a805d023205dc21d8b9903fa0a7c6468c8b039505de02e843b023207f4272827d037200742a28bb5005a07a4159819904ee06a40ad84a08267087c278411982320df461e81770266017408c837d0aa219dc2fb81b90876151411086b48267017408c8035037207140994177875e089208cc05d023212ec01a854906fa071410c8aad159e152410c84bb02d627f208cc0350a9201741be843b0372148c0e28219189a12b40bb8c4f18ae22a4204811912a105de1be8c4d095a1b2462186ca82331224334409387c60a2c04940a19932089a02ec05d023205e405082a306cd0286050837d02ed05e608c83b102f1078e09e8aa482f302840ff411980ba00d40dc8549023205e40f28367055e15042628a9f03c621a20f2c05d02f2152410f84e5098a12145ae875c82f3152426281790142017461e81b9023215041be8399055e0a7c64682250e3221a435a417982f2028461e854902322fb423385790456140a0bcc035038a152426280a100ba20440bc828902320df42a881f70cf207940528899149108ee05388ae844b1e0c5a641f78aa2224c28141198142017401a85490b3e04640fb80a106fa31343c1837d00ba06e408c8719091e21a42ae85510cee17dc46380550443071c5f484aa83ef0fe4272821f098a165208cc549014200d41be805d0b3e07dc10f84f10fe2154433b863909ca2d34110828917d902861d783b500ba)) (q (ReplayFast.packedGroup 6 0x9ce2a8867f0c5210643cf426d982a312a134c14f0aa1009604a802484cf071c0e941bb91b2165c2ad85230436070c272819d0376099212cc8b9117615fa127c4cd0921083e093820e82c7058c3e341b98372301a125c091012a1ab2026c04d009e00741d5421f87c604fc26e82910949080e5b288b483fb0ca41ae41e7860a26f20f1c2ef0ba107161b784ab06460f420cfc13f03b20d1410185fc833700ec4ef419387ea1b9a0c8c139011a26e401a41858696199c1d884c4816702cc4744025859e009207fc3e3056502ee07f80ba8303150c0cd415182a2132a0bfc2cd0db1055e2ae837281830fb4060414b85161df20a2c52312f9047637e84c480a7014c09141038aae29aa080c09509de25b207ec87d134a0b4c4cb403f8e66203438582c1007d03a60e1860c81cf21ec01a40dd8dee0be437140d9805e18ca069c3db0e3a1aba067c52317f1028e20d82a903e50206291846080f3054c010407384b225a425c80330cd901be12c82e30971018e0a480630e5e0864037406380e6018c09f8c6709ed01ce1be806280df07140a281e280c707141a481490a560864552405b83ce018c2cc8035077201bc275803900b607140d3868880b70ee42cc803500de00e429f84eb0aaa016c0d8858e80b70ee42cc8035007215b42cb846b019e086402d406f80de01ae2aa81b300d501be0d481a5069d01ae035806f141605ac558406f82e205b44f0406b95a227cc0b78aa880c70ee42cc8035003a2a7c272843b0cde27740c284eb0072196c10c4061803a2ed202fc57b0ada13f4134405b85320572020c01d0ed500964c08025062e0a4a010c02115820184545842d023e01845458021158210b41b1802115820bb455d82e7157a09b41798ac5059a01845458041146e279402d88cd156a069c02f8ab9150606a406e8ac714be03640568109033d017e55e8041146e279402d81a7157206a40808ac708de0b0a029c9af077501064f280211582014c1908abf065a0184545804101be2a0c0718a5f00de03a40668925124e02b453a8b8900e60e7c12a8ac3156a0d1c1e280630b45014e029802115820d740108ac105e6017c2ee89dc80bf008456082f313c5014e0308a8b004210b4560404180422b040308a8b085a047a010c021008201845458429023d008602080611516047403584110082017c55e833f00420d444f2868100ca01e4029804d061a00b41aa8abb063618c203cc927124a01845458021008201ac2ce8193160e06444a8406b80c22a2c08f804180be2af419f802106a2018454580cd01c6037c0748a5f150601bc4f2868100ca02b453a806b024201cc020833080e7040c1cf8ac2808327940328925124e01cc121804080d700840308a8b01ce03a44928927085e15fc0358abb00e700b432a832f114a2542035c02100c22a2c06f8a8313ca108c561842f082201ac55f83c504e901ae493806115160084074892501ce15fc4f2806501c6297c06f8a8300de033402f8abd067e0c9c243807912a1017e010835100c22a2c492892713ca017c0358a5f129e038c5b084e700e60c94583407396c200a4071894f04ce0b12035c06b13c9017e01080611516017c52f806b815a0bf202fc0e303a900860ab802114ea28dc02f8061151627940568a5f034e2ae4035811d024213ec066842315062b0c03980d280d7020455d8157004229d44f280ad14be069c1c9803100d608a4051406b82ae0184545802114ea27940568a5f034e2ae451b805f023e033406e8a8300e601ac56180d38682268a035c05f07362af419f89a2804328dc010815701fa017c2f48a5f19362a0c06980a900d601e60d3804193462ae2010ca3701022aec0ab807902fe033452f802100be0d441d1839f157a1a0456182a704e62afc13c81a3034e2ae40a58109006618ac0c0804082ff297c1f481db00c22a2c08e823704962ae40618a8301a62f0a03cc081157601e4210415781022aec63a8ac505e22794083c03b0ef902061508a370102069c55c80fd00be041c06686830b66068c0d4862b02ae2acc563810502022b0c2678a751506160455f410780c22a2c0d38ab901fa279418b805f020e18b40d181a90c56055c5598ac7020a040456184cf14ea2a0c1278abe820f1694208811e8103279451b8ab5020e18644f28ab5146e0204083c3170b6e18c41e1898502fe0a745634081956a279418b802516de23344a8821f14be0d0c4c08abd074624944938a75020e01fc563808104d60ddc1d08295088e0e62083c10703f90d0e52f801100f201ec53a8a8301fe01fc563808113022af210fc0ad14ea26041d18abc8413173c05a40fd868606a4563406193ca042c30b83a3021608241538ac301fa02c452f861700c22af403c8421043e0cc655d8b7506372dbc34242fd874629d2150c2dd13c90a760d78ab2843f0e8c03c8421120508261cf861683fb0e6c561419f95860e7c53a4187918623042bf40ed8a4603b20afc01306960ba40af4185869e06a42aa417d94ba27340b08a6082bf13944ce80130696027c0af877d095e1ea20afca5d139a05ac0b08a63034a29820a5cc8d041101de03b85d90aba0c2c35440778ace004c18684e502f6052c0af818508be06240d681af0e2a0cec17b83510bae16f466684d1080e10c41a6802500ee05f20afc14b0ad2145c289850b0a2a) (q (ReplayFast.packedGroup 6 0x1d601c802d009200041d9854706da14942b188c7163e029c03a809d0736069424d409d8002158c4638417013901d62468074815f068c32f409d8a8e126c1d180af1959018631b8cde807300141d984c300b600141d980010a8e00741b6852500720fdc273837100c2231c3a38445026a04c40cc807504a209340c1407584322772030c005076602142024039875e00141d9808506ba10143be805b000a00042a3801d06da1494463827b19be0e541e38579050600e202dc07500c2139c2b2800500020db4292809d0bbe30941d7835d0092016a04ec00500c20ecc2738075097e1df41d782b70cc501d6292836d0a8e000400280610aca231c05283b309aa139c1d783a30dba027403a88a5017a11ec2aa40bd897e1552052c283025e1254222407586da151c00083b3000a018426a856509ce231c1d7852505060e8c36e809d195a082c03a8443059501d603a8015013207fc11583d9024220fa04ec5250506002c04d8029088a07fc115849507b220fc656820b024201d60d681e480c3000403a88c700c2007429283910afe027465685470002007405e409d803a19ba03ac00507661baa030c39300c2029c00e82bf07ee1e9c02a809c80db0d74052406180920ebc1d1839f00da018460d807186ba1d52030c3a30002151c292806100962d141f382e10ef901b604d83f9014e0014000854706da14942ae86b50dd20f345978285128a04d432f405587ee1c02024c18b000b00141d8806d09ca0124053805500e1012600e84e50002001403680490a8e01d41c78665017b19bc057c249041501d61d8806d09ca01c61d98bec80db000400288c708b610f4038806d09560a2c0a1407188b607ca036c04907620ecc10c8001000a231c22d845706da033c2728547003a1494327839114e208fc10581ab0b8a1b0c0bf877c80930ec40008005118e10fc21e83b3055e08ea002c6a9000a0ec403b855d09ca0ecc18484c517bd00161d780770aba0ecc2368307037e076c00d81f103de160c2dd804917420da40d685cb024a0012024c1bf003601d42f584d103e2160c2ae855b03b613240368219048e03dc5c285c9068e103c2ea4039888a1a4c005827080030ecc01c80bd0a3613942348463094604e402483af038e0db40008cdf011a01c465c83df165101c62a886770bee075a000c039017a146c27284690762118c5cc84a3027201241d78071039e071c09b809d0192013c5e8835d000100e61d983b1009202f41d781cf0a2e151c1b6852501c6337c1cc8039015e001c08e40af807201241d78071015d00e602480e300e207340e7836d017a337c04d80150a4a145c2a38399075e0e8c1cd82c90986021407a8711043223641ae83d9007213d457d40f5800e08643884049817a073c0e6804901e9038e071815b0c8202f41d780710efa053c0f684c706f60d741ec838281a3034406e415b817a0ebc3be814f03d60864263815786f600fa0a7c4c70d31012602489b5002a027413f8c1a8243284c45940f5817a01c40e781cd0a3601244da8015013a0a1c3178301195102f603881cf039a145c05e801500aa0a6c13b8297075e04841d98367000e02be1ae84c701ea0f641bd81ed14122a640578a7c82430ecc05e81cd039e005428b8055075e0a5c13b829b023b086407ac35d098e0132072c77d0f9620e44f7880881c7071c0a740bd80e2073c00e83af009200c401982a5005a0cf42bc83b303fa03d40ff80c300030f64000870a80e301c402480bd005a038a05ec071009203941d9851b17320ec425f8085075e0db408e8579183a02f401f8120823b01c4024801d067a038a024c01d06da139c02482ab005e2ed2072c3b100e20ecc28d8b99003a038c016811d01ca1b74263815b13b104761d7811e81c701c41d7851b17322cec00681c706da038c1ca808d0136285c1158b2881c70fe408f40b7898e0b6a038c3af00e1028604284bf0c9501c6090851700e202dc07180a10766145c00e80710e8e0ec41ae811d031e001c26380a586f6029208ec01d00e2038c116826081c70ecc05081cd039e00540f5825706ce0ec42638554816f1a4408f40a18a3613940e78517003a01c424f81cd002a32c41d98525083e02dc0c0811c80e30ebc646811f0a2e15bc2b685250242090c12a83b3039a055c00e836d076201c41ca8371194a02841878200814315bc2b681cf039a00740fd839f0142174c29e835d0312001c1ec84e880e3055c292856f0ada145c0908255039a0ec412181cf0a3600740718697033a06ac100836300e20e8c1cf885d060e07a20abc25b076608620a7c14f0a0607fa05bc1f903da098a052c3d915d9016e1e3877c807f001c1ec835d155e28240b08ac8806f0ecc13a400f881e073c05385470416069401b800903aa10dc0d58b49039e231c1d980b7014e151c0078413007e0aa43be837b0356081401d819b129226fc09f872e807f0a2400383d9007d003e004801d001e0aa40ab845919e1003e0078c8109ce14f2026c6530ef900de00880a70012285401b82f104f2016c2a38379014e1aec1d882f105da09e40ea828903ba0a4c21b83cb07920ed41ee83b9014e073c0048547045a082c0d5815b034a013419b80bd0952135436680a50cb10a4e0ea828b818e10da13cc009001e05340ea80110012003c291845b05f509d605381cf0edd) (ReplayFast.packedGroup 6 0xfe400e8015076200642a180f300960db466f83af001600040308c81038a0a04054840f0d7100461d9801080330ecc0008215003200341fc801d002a0ec407783b30002149401484e5098a06fc19a825502ba278a014c3f9002a0db41d8800d003a03cc025806105020ebc1d9800b06ba1bc40504019802a00341fc801d075e312200ac393076200541d9800b0002149400c823500521714272802c80330e4c1d783b10766000400c802909ce13941ae802d8efa085405b4029802a00341fc8393075e00741d8836d07c202641d980010a4a00a41ae802d088226a401581d104a2114c238402d87620ebc1c9802906ba0ecc00084c50efa085416d402b800200741b685250a8626a40e8812b0d7d00a61b1898880330e4c1d783b1001a0db400a83b3001600042928217003e33f456989f50efa0b741698ad715aa0d7c1d0839b0c4a0e9c60d4015801a002c1d8800106da0ebc1c9855d0a161cac2de83690aba033415e83a307362c742eb85830c6a306c05d835f0bb6170402c82fe801b0ecc00680e10132026c1d8800106da149400880150a8611040df89a903a204ac09a837f0cbe13943be85af003202da00ac019076200543be4019875e0f0200ac3b1002a131400882da802b0e4c006401180020852006c36d19be006414f8371001a00441d880010a4a00542a18b330b5d005601483b1003200741b68cdf053e00541d98001193612fc042820501be070c01581a080530db466f8019053e0d9a00cc3b1002a0db466f83b3075e000464d8525003200a401682b506ba00c40a1845f08b6021c10a81bf072e0132018c4e5003a01040cc80df035a05ca016c0011936005400c802906da337c1fc83b3003a011c60e833d0057065c2b681ad02f100a61b68cdf07f20ecc1d783b10002149401482b5098e0dec60e81a5007d00a610a81bf09ca09544b14019802a0fe41d983b10a4a139c00988a300321bac12a401986da21ac025801309ce00745e4844a802b000400e83f90766085c1d78c9b090a037c4b1400b8766000429f801d0016089c00f400b8a7e156c000836d0a4a002c00a840d10d60dfc09680c0802b002c06683af0762000400e836d002a085c014836300560f641838ae70da200b466f8add018a253c1378a8514820c444fd861100320e6c575402d87260fe42c6825e8057139c02588f113120a6c1854029801600a41d783b106ba228c02b862e8053002c00a83af0762000401583d9060e085c0148a928057228c1c9898880532b9c3928117107d005600583f9075e0ec40008525028a162c1ae83d906f6131c10a8aec80170ebc2ad83b1003a00542cb874706ba00041b6855b003a00542cb87470762276c183802b001600240e88525075e00a410a83d915ce29ac04880dc80532fc4006800b003a00c4017802908ea111423c865a8057000410a855b003a00542cb8747075e0ec44ed80c7060e047c1ec835d009e2a14573802b01a2290200ac001005a030c1d78a130246085c03d8014805b0ebc50981230002085c473802d006e0ebc1d8802b09ce0152016c53f0ab61494016851b00fa00de1d78001005a048c10b8963010602a2016c8e7075e284c0918001042e0ec4016803705de11741d783b106160d8c59140379426048c10b83071522254c368402d8762156c0e5877d075e000410b81231426135c01584e7005a0d4400a82b70be100b62ad852518d6072c1d788e71056085c0918a13152600b419582b701aa22cc37f402d87ee20ac30185e1188e26d401e808d1166036c37f402b86ba0f64549401585822942007cbc7034100061d8852506da151c0008005001e00541d9802b010a130c202402b86ce1a4a00ac00f000a0ecc0008547003a0db42928015118e00b401c8017075e00cc0178c1f183a00ac1558cdf07ce15e401b835d098e1df416d83c70746082c1228b54806f08640918cad073e2f6c06a84c706f600dc56f403986da149400a80050a8e19cc007402d86da000429280150bbe003c002802d07ee11cc1b68547000a00540008525118e11f401683f707e20294038403793fa290c5778ae9150e1814189402d802a14942a3800f06da04b40028c1d02990056007801507660014016855d0a26151c0df803703de0c7a01bc4c7093900b62b385130a8e0db41ca81bf145a065424e40158aba2c74354400f876200141d9800106da016c1d78039009200b40078cdf136a0e542b388c703fe01b40ff815703ea0dec1ec8014801f00b4024803900b60ebc00283b30002014c00780070dd6231c1bd83d9002a0d740fa8aec802b105c0aa8a6f141202b453e400f8072014c0ac8049005a0074000805b075e00141d9836d0a4a0fdc27382ab06e2162c00a80a700ea00dc0f783230096006c007871680eb139c1fb8001003a14940df887f0e8e09040d684b280a700e4024802d000a0ecc000805b075e151c1b6852502ae0fdc1558053037e0fa458f405389ce151c375823f0d8e2c7a01bc1a10dd60942016c049000a0ecc02d83af06da00b42bc839503fa08641bd8a6d13fa02b453c83a3009900b602480050766016c1d7836d005a337c4da805303fe1cdc50980e504322a3454a8449151100b61c7801d007200041d9854706da149403a81a1005a02742b18037163d0276645857e80eb00740028525015e0c8c03a81e10afd)))) (q (q (ReplayFast.packedGroup 6 0xf402e8059004a120c4d8877d05ea01b4030402582f600f423680590a46141c2828521092e131c166806500ce00944cc80fb0c3a2e04248816b114e083c48e402580ae0164675803d08da15d429185770ad615cc0b5805b122225d4107802f1136009412c405b82f6148410a852303de07d402d88c911aa083c0178889004a22aa02dc52300e2244c4bd820f00b501c6082807f05860c6420a830d04d60c144c7406780ae33ac29089b313220c644bb821503de07d44c1810511b5019602b85770ae601b40de403d80ba016402b85770ae625ac4b2848912ba019c0de805700b211b402e886312d612244ae848312de259401e889700ce243c291852100c614ac003830d00ca25643e089610356133c4a1406580ca03ec5b7863106ad00f602b896b12ca019c48782d70efa15d429185770a4215cc01e81a100c614ac00382f10675019e02b85230a4201b4033820f0292256400b889702f6093a02ec0570a4615dc2b9807b00ae0174431816f121d01b6019806680bb05c402b85230aee15cc0b6807b10ad016602e85230a420dec173805d0946148c28385050a42016424b84a880b30b9c0d9805d0946148c28385050a42016202ec05d00ae01b4179807080db017402b85230a4201d4263806c80eb148c29084c710f901c643e806d92d601860b5891a80bb018402e406b80ae05a40b3886280bb01ac02e84a30a46148403a84a880bb01ac672805c80d7015c035806d12d601c403ec0570a4615dc2b9807b824e06ac03cc53d029101de038896a80eb141c2828c1103661272036c2f300b901ae02e82f310f901763be8ce700ba339c02b852300d621f44b5836705960e8c46f806d092601c60b2893e80db15d428385050aee15ac2b98499005e02b40c3406b8a4614841bd40618066015c29185770a4a15cc0a483670f560ae4195800e80bb03f402e898b10e1017616882d910d900be017806680b312742544057834a141c02c8057074611da02dc8ff1139015e0d2805700b601642828509040e0914671405780ba069402b405d8386016e0d380590ad613cc290805b042225cc2918cfd0ae21cfa02dc5050a1214840d381a51941016629185210982148c29084a900b601640e185230a4214da02dc5230a4212a410c897880b31494026837d09ea26ec02c85230ae2210202cc525009a148c27685711089015e290852302920854433891102c2008202ac15300f2155c530404598420644022404f898a028a018c0490b3a04cc0c9860d0bba00c2026c01d009a0f74134867700321e32026c01d04661a3200ec01f000308c40268001003a05142a4804f042a08e2027c1c3003901362cb8001003a15042c3822f03750076000804d003a14640278a4d00860f741be805384da2d32027c04d0002007428c804f008702ac06c8042809f0df4069837d0aa219dc2fb804f1699010e271866707ee017415481e280531ca427886a4803b08c4346804d003a08ac35e401d809a000401a855b043a2cd442a802911b20ff4065801d07f211fc269401d800200d42a488b5003a042c02a85dd01d500a60268001006a04e461e837d0aa219dc2fb81d3039210d200ec37d07ba09ca000c043054614fc0008597003a00a42f18549046205e2014c04d000200a402183fb043a088402b80ef0196022402983a904b9015e0268001043a0fec1108057011a00742b88029000201341be821d0b2e156c63080d7169a269c3ab4057800200a4021809900a70f7402b4043805215c4000804d0b2e08c41be804302161a2429f859107fa06bc00683dd00b2014c639890880b3193420c4053904e200419c8816808708c400e8225000100a61c38000803b000410e85971296007408d805a803b0074134867f0c5223641fe8001129608742cb879f00b60f740858418803b09a433f862911b20ff4000804d001a0a8c3cf801d021610641ea8028803b252c1178597035202fa000c00106fa1c1c00e85710dca0ec4021401d84d219dc4a581a90b2e08bc00e804d0f2e047c132821b0f3e319c63240438ae21524021854b0cee17dc5fa401d876a000602c80010ab6165c10d87470ae21c1c2a480850e0613c440d4001809a00044a585710ab6165c02c821b003a1c1c2a4808503fe04e402940018e0e334400081ff06c20d9c16584730ea9000602c8061000210941b183a519b9000602c80610a9201ac46c8423000101ae02c87070ab601ac15d82cb161e14fc16285750c4901ae668877d0a920854329406180b2086c2cb805b835205da02cc0590efa12dc2a780590ae21c1c61081c90dca32f4350405999a2252c2758533029201aa00ec01d0de5015e1be874c80a7014c5a64055843a165c2e64053930e08f2027c4db0d5630da026c597094d00561f5836f002900b61ee8141005901261f980770101011e08d821d0d9e03bc34a81468083307c269403f877e1e7a000c001077500e6148813f09ba087c27f850108a22f8407f403796b619ba018c4e500ee14b2016c4df089900ae1db83dc805314642b8882e803b1d1c21c4019812a2db200acb3510aa079a008c04b0f35003600e83f9001a00541d78c49003200341fc801d002a03cc02583b106da337c07783af07661494008802909ca10ec1ae81bf04aa26a40158083005a0f6412f402d806a117c1be89fd14da02b453c4029801a) (ReplayFast.packedGroup 6 0x19dc1be84130f3e1e5c1ea80150051002e01a801d0f2e00ec01780350016003c2a4801f0762013a00fc2690f3e19e4045868a801700ec01a802f000a00d400f802f001600d42ae803b005e215459a8040803f007c000800f0df200fc01d803d0e4609f201ec03f006a010c017401f803e00ec13486770bee00d4007802f06fa002c09c879f007a022c33581d8803f1e5c01d82690cea2bfc0078001007e007c134867909b61a2c3cf403f807600d4002802e807700ec01ac78d001e0f7460a4029987e17d200fc6a70d3e14bc351400f801e00043d7400f803e0df4007801586d62e5a007c00f003e0df45d486770bee00bc00a80290f2e01141f28713027a0764335878c8053157c1be8ba90cee331c36240158abe0df401780350dde005401a81390e8a13e200fc00f003e157c50883af0f19007e017800f003e00fc3c6401f86fa2ea433b8cdb0d89003e00783b50efa0df4294808b0f0e024c2a6878d003a0452007c3b5005e033400980450f2e0ebc271837d175219dc2fb801f06d6003c3c6401f87ea007c014801702721d2c47d4045805e15741be8ba90cee17dc2718045003e01b43528c310d6501161da802f0a92011428e808f055a012c22a8064809700bc2718465133a14341b28750808b00bc271855d0a92012c036821910aa04e401784e30aba0df45d486770bee0dd42a386cb00b231e4022845704ce019a025c375005e04e42ae837d175219dc2fb809704ce235a00ec02f007e00ec2a38413003a002a01fc005007500f65d48ced0ced002e2a4818503fd0006000800a803b00f401a400b809a0ebc3cf4001809a002c000854900c6012c00e82690cf21504026805d006a30f4209803e80bb01341fc855b0a920ec4051818509c6102c2628b3506da14c4035404b803a09a433c8541009a012c3cb868b18ce010c61e404b809a00042a4841303fe0614031403f8d161e5a018c0710f2d00461e68796801f0f5c13e400d801a159410e81c30332112c2b184d1037e003c13281af171d003e2ae8247060e006a006c1bf0aba0874006801100362c74018877d001e2d1419182e0801f00fc10e801b0ace15742b2800f06b621342e9403f8ace087412b818d170e03c2018c55d060e159c2ae83b100960d6c1e94011848a03e2006c55b00260034008801b048a06c42688b8f09ea12ec49e40118aba0c1a006c00706ba00fc2e0400787ea001c040859d02660e0401881bf048a0542003c3b5001a0edc008821d07ea046c2ce8075000e0ac41bd84c7051a1b5456f830301d1011e27383f300b9005e00b804680eb005c1994071802e0462036c0170d9d01ae00b8c9080d3005c4f64067802e22a2032c017193d018600b825080bb005c4954059802e04b202bc0170afd014e4d68c510e19012609f848e808b1df42318527087a10ec165403b8e820df4022802e805300bc01a8029007600f6073840b069500ee01780350052004c1be803b07ba014a01dc017003e087400e803509c60df4367811b0916145428585130a2e1e5c20182890dae0eb4579894d123e006c109839b036a1d0c05c84a0805300bc01a80290cce04ec1a540298f1a1d7c01780350f1a15242718bed05120df42a886770c7200a41ee82e9071100a601a837d0aa219dc2fb801f009230c4014403387da1e5a017c5710f49004600b83f50236167410d84e7002227b4025862f09161c0434a814d17690096147877c80431df401d89ca802f005c017802500b200f4019802110ee216c433885f00d2148c0a4817b08da14846438215046e076c5a385e70be60702010c0570a4611b4290852519d605c40b28937127e00842638203043222c405880ad11f2232c17882eb048e0e7c4968931125224ec19f80fb021216b2019c01700ae148c012802f00b214844b2894312422554035896b098e00cc1788958806711b402b8521058e257407d8621168608540ed8b46802f009402c80570a46148402e814902522f040bd87ab002e00cc030896510c6248444b895900d6124418b82dd12d612b43be82eb12b9018602e81290f5600cc00b8523029205ec5e0802500b21484030817102ca24dc448892d127e124418b84c7095a0bac498406180b201745e081290f5600cc00b8523029205ec01780250a4221dc42d884b10da01ac248831710fa16e425684c70c1221c416689850902220202ec025007b00f402e885702ca242a02ec16b096100f602b8863121e0584490402f804a015c2918521098212a403b887c804b015c2918521004a130425481ab10fa25ac03080570a4615dc2b9812700f10096291802f004a052401e885700b704fc0fb403d80ba00bc0338025007a019402d406780b2148c29082cd098e26c2032c52302920194241806080cb1df4283850505e2125a02dc5210a4600bc0128063046e052401e805d08da01640328483098e016c1668067133d01964d8838a80b7015c02c8ceb08da148c28385050a42125c26382cd00b605ac48e405b82d6245c48a80fb063218845b785ab0c0e18c40e08359130a088c270831508020434479402f807a0174244887d02d601f448d402582f600f402e846d00b2148c290802510fa120c263888105e221dc166887100d221b407d83190c422dbc2d586070c6207041ac89850446136418a8401021e23ca012c03d004a05ac03e8916804b)) (q (ReplayFast.packedGroup 5 0x24003809f0aae29740008935005a3362005c005000605240048007013e08342ab800b001a2974125893503723362006c00d0012001c04f82e9001e05c40d28a5a801b0024003809f05d2271a005c005000e000c106870d00721d8c3504007800a0edc004878d000a000c2ab8015000e166c006821d01da319c106800907ba02540294007800a000c1068741000e18fc2ff800900162f9440b400b800a001c31f85ff1862007410e8003041a00240058be50e52139401080370061002e002801d0012009c1dc835d020e052c00582b11401009e003863f0bfe0024013881a8063207c0a983b906ba041c00589e6800f007400280090f1a02541dc8006803b001400483dd043a000c2ab8015041a166c3fa874f012a00fc31d896d003a00c426a83b90bca201c33281df0e4100fe0028003041a1d3c00487f5012a2e9a00fc033003d00e60048048803f00140018557003d00d600280030aae16640af4021800a0024039806f0009000e002859b0a7215641dc80390006002404f8021006a040a010c0050006002404f80211396166c29c8559007e01041728a668043001425e8003001200e404f8020808b00940cf40398012000c1744035806a0012001c005000614d410e83ce80231d3c01c876080070024022811b07ba042c00887af00061e32008c04502361e7a001c0050b36025400c844f17aa000c0084045800a166c10e85a6806300142cd803080870edc002400d800a166c00680688083272c0208a68806b0edc1b1402982fa003e0b1800e804700140668009013e155c0898411023e295a00fc00905d2001400a80611142094c004809f063a006e3cf81130d89005600283b9080a006c00a85bf006a16f44ca86a88037001429d850b11fa0af42eb82f700362eac6514015802a1012008c4d50021006604a80190411005e1dc80048023087400e805680130ecc002400787c6052c1c44001875e001c1db8000800f023400f80070b3a046c1fa821d01de1e6c2198661076a0edc5a9801700da0cb402880090021005e00383f50aca1bac00b8bec803f023408d83f5043a03bc00f83b7000e087408d83f50b3a008c021822d0429008e5d28023036d007e1db811b0b3a0874132808d07ea03bc0d28229073e08541ce801f0416073c014401180520042021c05f00ad00562df80430b81004600a801080870b543be404185ae1df201fc2dd0ef900f6257877c807712d43be403585a21df2017c2df0ef900a61de80ca803f10243cb401d87de1e5a00ac3750f2d003e4e3816914b1002e1a9877c8003000441140058f5a0006000800f006a00bc005843b01ce00ec002854504d2) (q (ReplayFast.packedGroup 4 0xdfa00ec043002300740088c38803b002440b83dd17a900460048043102e0f7400b81070032006c0088837002b00ec02240118086004c3b6400f801a2ee43944001800205d2006c0010f71002e00087b2800f00043e4400380061bb2002c5c30839000e00080050f720ee404f82e90222041c02181231389000600283b900160014000821b000e000c2ab80150012166c174800f0cca003401a8385006500360028003001e155c00084e5001a002400382e90436027c1068021006e00a409c858502961d3c405803d00a9003e006800f002207243b2814b004a201a008c0050012001c00182e9041a0042007c005001a0024003800305d200042ab8015041a011c2c4803301661d6c3b0803b0045003600386c4800300140038003041a0024000800b001a1a94359813d00560402006c005000608343b28585039204f4387400b800a0024003800305d20834376875311d6041c2fe85b100190006002800700120ba400581d90bfa16c400086ed020e003605a8113076e205a000c107000a0024003800105d2002c0ec85fd0c4e18ec0a585b1076e002400382e9001a200c05a81130dc1003600384e3003d002e00282890002000c2ab8009027204f4670872902961c82000c05b001605240048007013e0004174802f138d000600280030292) (ReplayFast.packedGroup 2 0x12000404a878c8003010c0048005001a0f740008007002e0052000c009000a003400883dd17aa000426c800b0026006c00b800280030024002800d07ba00045ea4005802e007408b8043000700241ee8107003202d400280030b9e16c462e85f70c1e003c3fa81d90272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20239 : (runProg 6 (evenMask 217) (s20239,get4 s20239 0) p20239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h117 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4409 u29 29) u56 56) u93 93) u120 120)
  have u5 := (R (R (R (R Z4411 u29 29) u56 56) u93 93) u120 120)
  have u12 := (R (R (R (R (R Z4823 u29 29) u56 56) u76 76) u93 93) u120 120)
  have u20 := (R (R (R (R (R Z5112 u29 29) u56 56) u84 84) u93 93) u120 120)
  have u53 := (R (R (R (R (R Z5581 u29 29) u56 56) u93 93) u117 117) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s20239 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z5732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1388,(R Z6858 u68 68),Z1388,Z1388⟩,Z2411,Z3572⟩,⟨⟨(R u65 Z424 65),(R Z6026 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z7302,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2645,Z3864⟩,⟨⟨(R u7 Z719 7),Z6316,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1902,(R u57 Z2947 57),Z5041⟩,⟨⟨Z1082,Z6580,Z1082,Z1082⟩,(R (R Z2157 u44 44) u58 58),Z3211,(R (R Z5531 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1553,Z6894,Z1553,Z1553⟩,(R u108 Z2485 108),Z3649⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6076,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1750,Z7500,Z1750,Z1750⟩,Z2665,Z4931⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z6406,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,Z1954,(R u126 (R u121 Z2992 121) 126),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z1128,Z6636,Z1128,Z1128⟩,(R u108 (R u107 Z2223 107) 108),Z3319,(R (R Z5570 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5854 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1634,(R Z6996 u28 28),Z1634,Z1634⟩,(R u121 Z2547 121),Z3733⟩,⟨⟨Z632,Z6162,Z632,Z632⟩,⟨(R Z1788 u3 3),(R Z7592 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4973 u29 29) u93 93)⟩,⟨⟨(R u26 Z882 26),Z6448,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1986 7),(R u121 Z3057 121),(R (R (R (R Z5428 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨(R (R Z1206 u23 23) u56 56),(R Z6719 u68 68),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,Z2300,Z3386,Z5631⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5984 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1654,Z7105,Z1654,Z1654⟩,Z2605,Z3789⟩,⟨⟨Z683,Z6232,Z683,Z683⟩,⟨Z1837,(R Z7749 u28 28),Z1837,Z1837⟩,(R u62 Z2792 62),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),Z6510,(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5496 u56 56) u120 120)⟩,⟨⟨Z1359,(R Z6805 u68 68),Z1359,Z1359⟩,(R u62 Z2364 62),Z3456,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1392,(R Z6876 u68 68),Z1392,Z1392⟩,(R u107 Z2428 107),Z3613⟩,⟨⟨(R u65 Z431 65),Z6034,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,(R Z7401 u28 28),Z1712,Z1712⟩,Z2649,Z3874⟩,⟨⟨(R u7 Z725 7),Z6348,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1922 u69 69) u117 117),(R u121 Z2953 121),Z5050⟩,⟨⟨Z1108,Z6600,Z1108,Z1108⟩,(R (R Z2162 u44 44) u58 58),(R (R Z3233 u61 61) u64 64),(R (R Z5543 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5820 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1577 u23 23) u29 29),Z6899,(R (R Z1577 u23 23) u29 29),(R (R Z1577 u23 23) u29 29)⟩,(R u108 Z2493 108),Z3670⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z6100,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1755,Z7521,Z1755,Z1755⟩,(R u20 Z2670 20),(R (R Z4952 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),Z6414,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1962,(R u57 Z3019 57),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z6656,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R u107 Z2230 107),Z3325,(R (R (R (R Z5578 u29 29) u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z5872 u56 56) u120 120),Z292,Z292⟩,⟨Z1639,(R Z7058 u28 28),Z1639,Z1639⟩,Z2576,Z3756⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6178,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u107 Z1805 107),Z7625,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u53 Z2723 53),(R (R Z4978 u29 29) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6464,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1993 7),Z3071,Z5456⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R Z6735 u68 68),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2325,Z3425,(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5992 u28 28) u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1658,(R Z7130 u28 28),Z1658,Z1658⟩,Z2611,Z3823⟩,⟨⟨Z693,Z6252,Z693,Z693⟩,⟨Z1850,(R Z7757 u28 28),Z1850,Z1850⟩,(R (R Z2821 u117 117) u120 120),Z5014⟩,⟨⟨(R u20 Z980 20),Z6524,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u57 Z2093 57),(R u126 Z3199 126),(R (R Z5509 u29 29) u93 93)⟩,⟨⟨Z1368,(R Z6816 u68 68),Z1368,Z1368⟩,(R u126 Z2377 126),Z3503,(R (R Z5699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6886,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2454,Z3619⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z6050,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1729,(R Z7447 u28 28),Z1729,Z1729⟩,Z2656,Z3878⟩,⟨⟨(R u12 Z770 12),(R Z6362 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,Z1928,(R u121 Z2957 121),(R (R Z5229 u29 29) u93 93)⟩,⟨⟨Z1118,Z6610,Z1118,Z1118⟩,(R u108 Z2175 108),Z3260,(R (R Z5550 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5829 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1588 87),(R Z6936 u28 28),(R u87 Z1588 87),(R u87 Z1588 87)⟩,Z2500,Z3691⟩,⟨⟨(R u12 Z557 12),Z6118,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1759,Z7566,Z1759,Z1759⟩,Z2680,Z4959⟩,⟨⟨(R u65 Z853 65),Z6422,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1971,(R u57 Z3031 57),Z5301⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z6682,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R u108 (R u107 Z2270 107) 108),Z3337,(R (R Z5586 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5964 u68 68),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1643,(R Z7072 u28 28),Z1643,Z1643⟩,(R Z2585 u58 58),Z3763⟩,⟨⟨Z654,Z6192,Z654,Z654⟩,⟨Z1821,Z7732,Z1821,Z1821⟩,(R u53 Z2738 53),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6484,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2030,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z5465⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z6762 u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2346,Z3437,Z5661⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z6002 u68 68),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1668 1),(R Z7192 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2620,Z3835⟩,⟨⟨Z702,Z6272,Z702,Z702⟩,⟨(R u108 Z1858 108),(R Z7768 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R Z2850 u23 23) u56 56),Z5029⟩,⟨⟨(R u20 Z989 20),Z6532,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u121 Z2117 121),(R u126 Z3203 126),(R (R Z5515 u29 29) u93 93)⟩,⟨⟨Z1373,(R Z6837 u68 68),Z1373,Z1373⟩,(R u126 Z2386 126),Z3524,Z5710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6890,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R Z2477 u44 44) u64 64),Z3635⟩,⟨⟨Z473,Z6060,Z473,Z473⟩,⟨Z1741,Z7481,Z1741,Z1741⟩,Z2661,Z4926⟩,⟨⟨Z778,Z6392,Z778,Z778⟩,Z1940,(R u121 Z2961 121),(R (R Z5255 u56 56) u120 120)⟩,⟨⟨Z1124,Z6626,Z1124,Z1124⟩,(R u108 (R u107 Z2219 107) 108),(R u126 Z3302 126),(R (R Z5564 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5841,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1614,Z6980,Z1614,Z1614⟩,(R u57 (R u53 Z2518 53) 57),Z3708⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R Z6130 u28 28),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨Z1763,(R Z7588 u28 28),Z1763,Z1763⟩,Z2694,(R (R Z4968 u29 29) u93 93)⟩,⟨⟨Z864,Z6432,Z864,Z864⟩,Z1975,(R u121 (R u107 Z3047 107) 121),(R (R Z5421 u29 29) u93 93)⟩,⟨⟨Z1182,Z6708,Z1182,Z1182⟩,(R u108 (R u107 Z2276 107) 108),Z3380,(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R Z5976 u68 68),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨Z1650,Z7082,Z1650,Z1650⟩,Z2592,Z3778⟩,⟨⟨(R Z677 u30 30),Z6212,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1828,(R Z7741 u28 28),Z1828,Z1828⟩,(R u62 (R u53 Z2780 53) 62),Z5002⟩,⟨⟨Z958,Z6502,Z958,Z958⟩,(R Z2055 u56 56),Z3119,Z5488⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6794 u68 68),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2356 62),Z3447,Z5681⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z6012 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z7255 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2640,Z3860⟩,⟨⟨(R u7 Z710 7),Z6298,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u53 Z1879 53),Z7825,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2940 57),Z5035⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6562 u28 28),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3207 126),(R (R Z5524 u29 29) u93 93)⟩,⟨⟨Z1379,(R (R Z6841 u28 28) u68 68),Z1379,Z1379⟩,(R u126 Z2393 126),Z3566,Z5716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5735 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1389,(R Z6861 u68 68),Z1389,Z1389⟩,Z2415,Z3608⟩,⟨⟨(R u65 Z427 65),(R Z6028 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),(R Z7322 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2646,Z3866⟩,⟨⟨(R u7 Z720 7),Z6324,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1919 u69 69) u103 103),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z1088,Z6582,Z1088,Z1088⟩,(R (R Z2159 u44 44) u58 58),Z3230,(R (R Z5534 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5786 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1560,Z6895,Z1560,Z1560⟩,(R u108 Z2487 108),Z3651⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6084,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1752,Z7510,Z1752,Z1752⟩,Z2666,Z4932⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z6408,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,Z1957,(R u126 (R u121 Z2996 121) 126),Z5267⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6644,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u108 (R u107 Z2224 107) 108),Z3320,(R (R Z5571 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5860 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1635,(R Z6999 u28 28),Z1635,Z1635⟩,(R u121 Z2548 121),Z3735⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z6164,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7594 u28 28),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R Z2716 u84 84),(R (R Z4974 u29 29) u93 93)⟩,⟨⟨Z897,Z6450,Z897,Z897⟩,(R u7 Z1987 7),(R u121 (R u107 Z3058 107) 121),(R (R Z5429 u29 29) u93 93)⟩,⟨⟨(R u87 Z1210 87),(R Z6720 u68 68),(R u87 Z1210 87),(R u87 Z1210 87)⟩,Z2308,Z3388,(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5986 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1655,Z7126,Z1655,Z1655⟩,Z2607,Z3803⟩,⟨⟨Z689,Z6240,Z689,Z689⟩,⟨(R u108 Z1846 108),(R Z7752 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u126 Z2815 126),Z5010⟩,⟨⟨(R u20 Z974 20),Z6512,(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),(R u126 Z3195 126),(R (R Z5500 u56 56) u120 120)⟩,⟨⟨Z1360,(R Z6807 u68 68),Z1360,Z1360⟩,(R u62 Z2365 62),Z3458,Z5693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5744 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1393,(R Z6883 u68 68),Z1393,Z1393⟩,(R u107 Z2433 107),Z3615⟩,⟨⟨Z436,Z6040,Z436,Z436⟩,⟨Z1723,(R Z7413 u28 28),Z1723,Z1723⟩,Z2651,Z3875⟩,⟨⟨Z758,Z6350,Z758,Z758⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R u121 Z2954 121),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨Z1113,Z6602,Z1113,Z1113⟩,(R u108 Z2164 108),(R (R Z3234 u61 61) u64 64),(R (R Z5544 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1579 u23 23) u29 29),Z6900,(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,Z2495,Z3675⟩,⟨⟨(R u12 Z547 12),Z6102,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1756,(R Z7526 u28 28),Z1756,Z1756⟩,Z2674,Z4955⟩,⟨⟨(R u65 Z845 65),Z6416,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1963,(R u57 Z3020 57),Z5292⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z6664,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R u107 Z2233 107),Z3326,(R (R Z5580 u29 29) u93 93)⟩⟩,⟨⟨⟨Z293,(R Z5954 u68 68),Z293,Z293⟩,⟨Z1640,Z7063,Z1640,Z1640⟩,(R Z2581 u58 58),Z3759⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z6182,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1814 u67 67) u103 103),Z7632,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u53 Z2729 53),Z4979⟩,⟨⟨(R Z913 u84 84),Z6468,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1995 7),(R (R (R Z3092 u44 44) u58 58) u64 64),Z5457⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R (R Z6738 u28 28) u68 68),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2336,Z3427,Z5641⟩⟩,⟨⟨⟨Z387,(R Z5996 u68 68),Z387,Z387⟩,⟨Z1659,(R Z7132 u28 28),Z1659,Z1659⟩,Z2612,Z3824⟩,⟨⟨Z699,Z6260,Z699,Z699⟩,⟨(R u108 Z1852 108),(R Z7760 u28 28),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2825,Z5015⟩,⟨⟨(R u20 Z982 20),Z6526,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2105 u43 43),(R u126 Z3200 126),(R (R Z5511 u29 29) u93 93)⟩,⟨⟨Z1369,(R Z6817 u68 68),Z1369,Z1369⟩,(R u126 Z2380 126),Z3505,(R (R Z5705 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6887,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2458,Z3620⟩,⟨⟨(R u12 Z453 12),Z6052,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1734,(R Z7448 u28 28),Z1734,Z1734⟩,Z2658,Z3879⟩,⟨⟨(R u12 Z771 12),Z6366,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1931,(R u121 Z2958 121),(R (R (R (R Z5232 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1119,Z6612,Z1119,Z1119⟩,(R u108 Z2177 108),Z3261,(R (R Z5559 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1597 87),Z6941,(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2504,Z3696⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z6120,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1760,(R Z7568 u28 28),Z1760,Z1760⟩,(R u20 Z2681 20),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),Z6424,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1972,(R u57 Z3033 57),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6686,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R u108 (R u107 Z2271 107) 108),Z3372,(R (R Z5605 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5968 u68 68),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1644,Z7073,Z1644,Z1644⟩,(R Z2586 u58 58),Z3764⟩,⟨⟨Z657,Z6200,Z657,Z657⟩,⟨Z1822,(R Z7733 u28 28),Z1822,Z1822⟩,(R (R u53 Z2744 53) u61 61),Z4989⟩,⟨⟨(R u20 Z926 20),Z6492,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2041,Z3102,(R (R Z5470 u56 56) u120 120)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z6783 u28 28) u68 68),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2348,Z3439,Z5664⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6004 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),Z7200,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3854⟩,⟨⟨Z703,Z6276,Z703,Z703⟩,⟨(R u108 Z1861 108),Z7798,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u87 Z2869 87),Z5030⟩,⟨⟨Z1023,(R Z6534 u28 28),Z1023,Z1023⟩,(R u121 Z2119 121),(R u126 Z3204 126),(R (R (R (R Z5518 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1374,(R Z6838 u68 68),Z1374,Z1374⟩,(R u126 Z2388 126),Z3547,Z5711⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5776 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 Z1541 126),(R Z6891 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2479 u44 44) u64 64),Z3642⟩,⟨⟨Z484,(R Z6062 u28 28),Z484,Z484⟩,⟨Z1743,Z7490,Z1743,Z1743⟩,Z2662,Z4927⟩,⟨⟨Z800,Z6394,Z800,Z800⟩,Z1950,(R u121 Z2962 121),Z5258⟩,⟨⟨Z1125,Z6628,Z1125,Z1125⟩,(R u108 (R u107 Z2220 107) 108),(R u126 Z3303 126),(R (R Z5565 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5842,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6990,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2535 121),Z3710⟩,⟨⟨(R Z621 u5 5),(R Z6132 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1764,(R Z7589 u28 28),Z1764,Z1764⟩,Z2695,(R (R Z4969 u29 29) u93 93)⟩,⟨⟨(R u26 Z873 26),Z6438,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1976,(R u121 Z3048 121),(R (R Z5423 u29 29) u93 93)⟩,⟨⟨(R u20 Z1193 20),Z6710,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u108 (R Z2294 u76 76) 108),Z3382,Z5616⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5978 u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1651,Z7084,Z1651,Z1651⟩,Z2596,Z3780⟩,⟨⟨(R Z678 u30 30),Z6214,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1830,(R Z7742 u28 28),Z1830,Z1830⟩,(R u62 (R u53 Z2781 53) 62),Z5004⟩,⟨⟨(R u87 Z961 87),Z6504,(R u87 Z961 87),(R u87 Z961 87)⟩,Z2067,(R u126 (R u121 Z3151 121) 126),(R (R Z5491 u56 56) u120 120)⟩,⟨⟨Z1341,(R Z6795 u68 68),Z1341,Z1341⟩,(R u62 Z2358 62),Z3449,(R (R Z5684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6020 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),Z7270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2642,Z3861⟩,⟨⟨(R u7 Z713 7),Z6300,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u53 Z1885 53),Z7848,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2941 57),Z5036⟩,⟨⟨Z1076,Z6570,Z1076,Z1076⟩,(R u121 Z2126 121),(R u126 Z3208 126),(R (R Z5525 u29 29) u93 93)⟩,⟨⟨Z1381,(R (R Z6843 u28 28) u68 68),Z1381,Z1381⟩,(R u126 Z2394 126),Z3568,Z5725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1390,(R Z6864 u68 68),Z1390,Z1390⟩,(R Z2426 u43 43),Z3610⟩,⟨⟨(R u65 Z428 65),Z6030,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),(R Z7357 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2647,Z3868⟩,⟨⟨(R u7 Z722 7),Z6328,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),(R u121 Z2949 121),Z5046⟩,⟨⟨Z1103,Z6584,Z1103,Z1103⟩,(R (R Z2160 u44 44) u58 58),Z3231,(R (R Z5535 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5787 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1563,Z6896,Z1563,Z1563⟩,Z2489,Z3661⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z6092,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1753,(R Z7512 u28 28),Z1753,Z1753⟩,Z2668,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z6410 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1959,(R u126 (R u121 Z2997 121) 126),Z5269⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6646,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R u108 (R u107 Z2225 107) 108),Z3322,(R (R (R (R Z5574 u29 29) u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5861 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1637,(R Z7043 u28 28),Z1637,Z1637⟩,(R Z2556 u117 117),Z3737⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6168,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7595 u28 28),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z4976 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z909,Z6452,Z909,Z909⟩,(R u7 Z1990 7),(R u121 Z3059 121),(R (R Z5430 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z6733 u68 68),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2310,Z3390,Z5636⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5988 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1656,(R Z7128 u28 28),Z1656,Z1656⟩,Z2608,Z3818⟩,⟨⟨Z691,Z6244,Z691,Z691⟩,⟨Z1847,(R Z7753 u28 28),Z1847,Z1847⟩,(R u126 Z2816 126),Z5011⟩,⟨⟨(R u20 Z976 20),Z6514,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2083,(R u126 Z3197 126),Z5502⟩,⟨⟨(R Z1363 u28 28),(R (R Z6808 u28 28) u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2367 62),Z3500,(R (R Z5695 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5750 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1427,Z6884,Z1427,Z1427⟩,(R u107 Z2439 107),Z3616⟩,⟨⟨Z440,Z6044,Z440,Z440⟩,⟨Z1724,(R Z7445 u28 28),Z1724,Z1724⟩,Z2652,Z3876⟩,⟨⟨(R u12 Z765 12),Z6356,(R u12 Z765 12),(R u12 Z765 12)⟩,Z1924,(R u121 Z2955 121),Z5216⟩,⟨⟨Z1114,Z6604,Z1114,Z1114⟩,(R u108 Z2166 108),Z3258,(R (R (R (R Z5548 u29 29) u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5822,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1584 87),(R Z6922 u28 28),(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u108 Z2498 108),Z3689⟩,⟨⟨(R u12 Z548 12),Z6104,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1757,(R Z7529 u28 28),Z1757,Z1757⟩,(R u20 Z2675 20),Z4956⟩,⟨⟨(R u65 Z847 65),Z6418,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1966,(R u57 Z3022 57),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6672,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R u107 Z2241 107),Z3328,(R (R (R (R Z5584 u29 29) u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5956 u68 68),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1641,Z7068,Z1641,Z1641⟩,(R Z2582 u58 58),Z3760⟩,⟨⟨Z652,Z6184,Z652,Z652⟩,⟨Z1818,Z7641,Z1818,Z1818⟩,(R u53 Z2732 53),Z4981⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6472,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1996 7),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5458⟩,⟨⟨(R u121 Z1276 121),(R Z6746 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2342,Z3428,(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5998 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R Z7135 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z3830⟩,⟨⟨Z700,Z6264,Z700,Z700⟩,⟨(R u108 Z1855 108),(R Z7761 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u53 Z2836 53),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u20 Z983 20),Z6528,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3201 126),(R (R Z5513 u29 29) u93 93)⟩,⟨⟨Z1370,(R Z6818 u68 68),Z1370,Z1370⟩,(R u126 Z2382 126),Z3519,(R (R Z5706 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5765 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6888,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2463,Z3632⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6056,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1735,(R Z7451 u28 28),Z1735,Z1735⟩,Z2659,Z3880⟩,⟨⟨Z774,Z6370,Z774,Z774⟩,Z1935,(R u121 Z2959 121),(R (R Z5234 u29 29) u93 93)⟩,⟨⟨Z1121,Z6620,Z1121,Z1121⟩,Z2187,(R u126 Z3293 126),(R (R Z5561 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5836 u56 56) u120 120),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1602 u79 79) u93 93),Z6957,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,Z2507,Z3703⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z6124,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1761,(R Z7578 u28 28),Z1761,Z1761⟩,(R u20 Z2682 20),(R (R Z4966 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),Z6428,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1973,(R u121 Z3045 121),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z6688,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R u108 (R u107 Z2273 107) 108),Z3373,Z5606⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5972 u68 68),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1646,Z7077,Z1646,Z1646⟩,Z2589,Z3775⟩,⟨⟨Z663,Z6202,Z663,Z663⟩,⟨Z1824,(R Z7734 u28 28),Z1824,Z1824⟩,Z2772,Z4990⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z6494 u28 28),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,Z2052,(R u108 Z3116 108),Z5481⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6791 u68 68),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2351 62),Z3443,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z6008 u68 68),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1674 1),(R Z7217 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2632,Z3858⟩,⟨⟨Z704,Z6284,Z704,Z704⟩,⟨(R Z1867 u68 68),Z7801,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1044 u5 5) u23 23) u29 29),(R Z6538 u28 28),(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3205 126),(R (R Z5519 u29 29) u93 93)⟩,⟨⟨Z1375,(R (R Z6839 u28 28) u68 68),Z1375,Z1375⟩,(R u126 Z2390 126),Z3550,(R (R Z5714 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5777,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1542 126),Z6892,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2480 u44 44) u64 64),Z3644⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6066,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1744,(R Z7491 u28 28),Z1744,Z1744⟩,Z2663,Z4929⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z6398,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,Z1951,(R u121 Z2963 121),Z5260⟩,⟨⟨Z1126,Z6632,Z1126,Z1126⟩,(R u108 (R u107 Z2221 107) 108),(R u126 Z3306 126),(R (R Z5566 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z5844 u56 56) u120 120),Z247,Z247⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6993 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2541 121),Z3713⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z6136,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨Z1765,(R Z7590 u28 28),Z1765,Z1765⟩,Z2700,(R (R Z4971 u29 29) u93 93)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6440,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u7 Z1981 7),(R u121 Z3055 121),(R (R Z5424 u29 29) u93 93)⟩,⟨⟨(R u20 Z1194 20),(R Z6713 u68 68),(R u20 Z1194 20),(R u20 Z1194 20)⟩,Z2295,Z3384,(R (R Z5629 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5980 u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1652,Z7093,Z1652,Z1652⟩,Z2598,Z3782⟩,⟨⟨Z679,Z6224,Z679,Z679⟩,⟨Z1831,(R Z7743 u28 28),Z1831,Z1831⟩,(R u62 Z2789 62),Z5005⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6506,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R (R Z2077 u103 103) u120 120),(R u126 (R u121 Z3156 121) 126),Z5492⟩,⟨⟨Z1352,(R (R Z6796 u28 28) u68 68),Z1352,Z1352⟩,(R u62 Z2360 62),Z3452,Z5685⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z6022 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),Z7285,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2643,Z3862⟩,⟨⟨(R u7 Z714 7),Z6304,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u53 Z1888 53),(R u57 Z2945 57),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z1077,Z6572,Z1077,Z1077⟩,(R u121 Z2128 121),(R u126 Z3209 126),(R (R (R (R Z5529 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1384,(R (R Z6846 u28 28) u68 68),Z1384,Z1384⟩,Z2401,Z3569,Z5726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5740 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1391,(R Z6867 u68 68),Z1391,Z1391⟩,(R Z2427 u43 43),Z3611⟩,⟨⟨(R u65 Z430 65),Z6032,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,(R Z7360 u28 28),Z1706,Z1706⟩,Z2648,Z3873⟩,⟨⟨(R u7 Z723 7),Z6332,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),(R u121 Z2951 121),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z1105,Z6592,Z1105,Z1105⟩,(R Z2161 u58 58),(R (R Z3232 u61 61) u64 64),(R (R (R (R Z5539 u29 29) u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1574 u23 23) u29 29),Z6898,(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,Z2490,Z3663⟩,⟨⟨(R u107 Z535 107),Z6098,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1754,Z7520,Z1754,Z1754⟩,Z2669,Z4936⟩,⟨⟨(R u65 Z840 65),(R Z6412 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1960,Z3018,Z5271⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6652,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u107 Z2226 107),Z3323,(R (R Z5576 u29 29) u93 93)⟩⟩,⟨⟨⟨Z290,(R (R Z5866 u56 56) u120 120),Z290,Z290⟩,⟨Z1638,Z7051,Z1638,Z1638⟩,Z2560,Z3754⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z6176,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u107 Z1799 107),(R Z7596 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6460,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1992 7),(R u121 (R u107 Z3060 107) 121),(R (R Z5451 u56 56) u120 120)⟩,⟨⟨Z1235,(R Z6734 u68 68),Z1235,Z1235⟩,(R Z2316 u61 61),Z3422,Z5637⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5990 u28 28) u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1657,(R Z7129 u28 28),Z1657,Z1657⟩,Z2610,Z3821⟩,⟨⟨Z692,Z6248,Z692,Z692⟩,⟨(R u108 Z1849 108),(R Z7754 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z2818 126),Z5013⟩,⟨⟨(R u20 Z977 20),Z6516,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u57 Z2089 57),(R u126 Z3198 126),(R (R Z5507 u56 56) u120 120)⟩,⟨⟨(R Z1364 u28 28),(R Z6813 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2368 62),Z3501,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5751 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6885,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2451 u79 79) u103 103),Z3618⟩,⟨⟨(R u26 Z446 26),Z6048,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1726,(R Z7446 u28 28),Z1726,Z1726⟩,Z2655,Z3877⟩,⟨⟨Z768,Z6358,Z768,Z768⟩,Z1925,(R u121 Z2956 121),(R (R Z5219 u56 56) u120 120)⟩,⟨⟨Z1115,Z6606,Z1115,Z1115⟩,(R u108 Z2173 108),Z3259,(R (R Z5549 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5825 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1586,Z6927,Z1586,Z1586⟩,(R u108 Z2499 108),Z3690⟩,⟨⟨(R u12 Z551 12),Z6112,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1758,Z7559,Z1758,Z1758⟩,(R u20 Z2676 20),Z4958⟩,⟨⟨(R u65 Z851 65),Z6420,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1969,(R u57 Z3029 57),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6680,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R u108 (R u107 Z2269 107) 108),Z3333,(R (R (R (R Z5585 u29 29) u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5960 u68 68),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1642,Z7071,Z1642,Z1642⟩,(R Z2584 u58 58),Z3762⟩,⟨⟨Z653,Z6188,Z653,Z653⟩,⟨Z1819,(R Z7695 u28 28),Z1819,Z1819⟩,(R u53 Z2735 53),Z4983⟩,⟨⟨(R Z915 u90 90),Z6476,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u7 Z1997 7),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5461 u56 56) u120 120)⟩,⟨⟨(R u121 Z1277 121),(R (R Z6754 u28 28) u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2344,Z3433,(R (R Z5660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6000 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z7165,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2619,Z3833⟩,⟨⟨Z701,Z6268,Z701,Z701⟩,⟨Z1856,(R Z7766 u28 28),Z1856,Z1856⟩,(R u53 Z2839 53),Z5020⟩,⟨⟨(R u20 Z986 20),Z6530,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u121 Z2115 121),(R u126 Z3202 126),(R (R Z5514 u29 29) u93 93)⟩,⟨⟨Z1372,(R (R Z6829 u28 28) u68 68),Z1372,Z1372⟩,(R u126 Z2384 126),Z3522,Z5709⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5771 u56 56) u120 120),Z35,Z35⟩,⟨(R (R Z1445 u76 76) u84 84),Z6889,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2475 u44 44) u64 64),Z3633⟩,⟨⟨(R u26 Z459 26),Z6058,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1740,Z7466,Z1740,Z1740⟩,Z2660,Z3881⟩,⟨⟨(R u12 Z777 12),Z6374,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1937,(R u121 Z2960 121),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨Z1123,Z6622,Z1123,Z1123⟩,(R u108 (R u107 Z2217 107) 108),(R u126 Z3294 126),(R (R (R (R Z5563 u29 29) u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5840 u56 56) u120 120),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1606,(R Z6961 u28 28),Z1606,Z1606⟩,(R u57 (R u53 Z2512 53) 57),Z3707⟩,⟨⟨Z599,Z6128,Z599,Z599⟩,⟨Z1762,Z7586,Z1762,Z1762⟩,(R u20 Z2686 20),(R (R Z4967 u29 29) u93 93)⟩,⟨⟨Z859,Z6430,Z859,Z859⟩,Z1974,(R u121 Z3046 121),(R (R Z5418 u29 29) u93 93)⟩,⟨⟨(R u87 Z1177 87),Z6704,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u108 (R u107 Z2274 107) 108),Z3375,Z5611⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5974 u68 68),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1649,Z7080,Z1649,Z1649⟩,Z2590,Z3776⟩,⟨⟨(R Z675 u30 30),Z6208,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1825,(R Z7736 u28 28),Z1825,Z1825⟩,(R u62 (R u53 Z2777 53) 62),Z5001⟩,⟨⟨(R u87 Z956 87),Z6500,(R u87 Z956 87),(R u87 Z956 87)⟩,(R Z2053 u56 56),(R u108 Z3117 108),Z5482⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6793 u68 68),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u62 Z2354 62),Z3446,Z5670⟩⟩,⟨⟨⟨(R u1 Z405 1),(R Z6010 u68 68),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1689 65),(R Z7252 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3859⟩,⟨⟨(R u7 Z707 7),Z6292,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,Z7810,Z1871,Z1871⟩,(R u57 Z2939 57),Z5034⟩,⟨⟨(R u87 Z1050 87),(R Z6550 u28 28),(R u87 Z1050 87),(R u87 Z1050 87)⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3206 126),(R (R Z5520 u29 29) u93 93)⟩,⟨⟨Z1378,(R (R Z6840 u28 28) u68 68),Z1378,Z1378⟩,(R u126 Z2391 126),Z3564,Z5715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5780 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1546 126),Z6893,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2484,Z3645⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6068,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1746,Z7499,Z1746,Z1746⟩,Z2664,Z4930⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z6404,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,Z1953,(R u121 Z2964 121),Z5262⟩,⟨⟨Z1127,Z6634,Z1127,Z1127⟩,(R u108 (R u107 Z2222 107) 108),(R Z3315 u120 120),(R (R (R (R Z5569 u29 29) u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5850 u56 56) u120 120),Z267,Z267⟩,⟨Z1633,(R Z6995 u28 28),Z1633,Z1633⟩,(R u121 Z2542 121),Z3715⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z6148,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7591 u28 28),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R Z2713 u120 120),(R (R Z4972 u29 29) u93 93)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6442,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u7 Z1984 7),(R u121 (R u107 Z3056 107) 121),(R (R Z5425 u29 29) u93 93)⟩,⟨⟨(R u20 Z1199 20),(R Z6717 u68 68),(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z2299,Z3385,Z5630⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5982 u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1653,(R Z7097 u28 28),Z1653,Z1653⟩,Z2602,Z3783⟩,⟨⟨Z680,Z6226,Z680,Z680⟩,⟨Z1834,(R Z7746 u28 28),Z1834,Z1834⟩,(R u62 Z2790 62),Z5006⟩,⟨⟨(R u20 Z971 20),Z6508,(R u20 Z971 20),(R u20 Z971 20)⟩,(R (R Z2078 u72 72) u103 103),(R u62 Z3191 62),Z5494⟩,⟨⟨Z1358,(R Z6804 u68 68),Z1358,Z1358⟩,(R u62 Z2362 62),Z3455,(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6024 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),(R Z7297 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2644,Z3863⟩,⟨⟨(R u7 Z716 7),Z6308,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1893 u5 5),(R u57 Z2946 57),Z5040⟩,⟨⟨Z1079,Z6576,Z1079,Z1079⟩,Z2141,(R u126 Z3210 126),(R (R Z5530 u29 29) u93 93)⟩,⟨⟨Z1386,(R Z6856 u68 68),Z1386,Z1386⟩,Z2404,Z3570,(R (R Z5729 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20239 ok20239)
